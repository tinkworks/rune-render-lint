//! `live-only-queues-work`: a handler that calls `Tx::live_only` and changes state that `poll` reads, without asking for
//! a poll. Rune runs `poll` again after an ordinary handler, but not after a live-only one: `Tx::request_poll` "Ask[s]
//! for `poll` to run again for work queued in state", from "a handler—including a `Tx::live_only` handler"
//! (anomalyco/rune `crates/rune-el/src/el/tx.rs`). Without it the work waits for the next event, as in simee#41.
//!
//! A handler asks with `request_poll`, `wake_after` or `wake_at`, on any receiver. State is the handler's first
//! parameter (`self` for a method); a change is an assignment to one of its fields, a `push`, `insert`, `extend` or
//! `append` on one, or a `std::mem::swap` or `replace` of one. What `poll` reads is every field of its first parameter it
//! names other than to set it. The tree's own functions the state or the `Tx` are handed to are followed, in the handler
//! and in `poll`.
//!
//! A field is known by its whole path: `scene.hovering` isn't `scene.follow`. Where `poll` reads `scene` and the handler
//! changes `scene.hovering`, the site is named as not read. A handler is compared with the hooks whose state has its
//! state's type; where a type isn't written, or can't be found, and there are several, that is said too.
//!
//! A finding needs one way through the handler that does both and doesn't ask: a change in one arm and `live_only` in
//! another, or after a `return`, is none. Which conditions hold together can't be seen, so where the two stand under
//! separate ones, or the handler asks under one, the site is named as not read.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, ExprClosure, Pat, Stmt};

use super::{Callee, Context, INLINE, List, NotRead, Report, Stands};
use crate::cfg::{Cfg, attrs_of, first_attrs};
use crate::places::Kind;
use crate::scope::{Same, TypeId};
use crate::syntax::{Body, Scopes, Site, names, pat_names, type_name, unguarded};

pub(crate) const RULE: &str = "live-only-queues-work";

/// The methods that add to a collection.
const ADDS: &[&str] = &["append", "extend", "insert", "push", "push_back", "push_front", "push_str"];

/// Methods of the standard library that only read what they are called on.
const READS: &[&str] = &[
    "as_deref",
    "as_ref",
    "as_slice",
    "as_str",
    "clone",
    "cloned",
    "contains",
    "contains_key",
    "copied",
    "ends_with",
    "first",
    "get",
    "is_empty",
    "is_none",
    "is_some",
    "iter",
    "keys",
    "last",
    "len",
    "starts_with",
    "to_owned",
    "to_string",
    "values",
];

/// The methods of `Tx` that make `poll` run again.
const ASKS: &[&str] = &["request_poll", "wake_after", "wake_at"];

/// The functions of `std::mem` that put another value where a field was.
const SWAPS: &[&str] = &["replace", "swap"];

/// The macros that never come back.
const ENDS: &[&str] = &["panic", "todo", "unimplemented", "unreachable"];

/// In how many ways one function is read, by which parameters stand for what, before the next is said to be not read.
const WAYS: usize = 64;

/// How many functions are read one inside the other before one waits for its turn: each takes some of the stack.
const DEPTH: usize = 32;

/// How many ways through a body are told apart by which `live_only` they call.
const PATHS: usize = 256;

/// How many names a path to a field has at most: a state may hold itself.
const NAMES: usize = 8;

/// A field of the state, by its path: `scene.hovering`. An item of a collection counts as the collection.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Field {
    names: Vec<String>,
    /// Whether it is somewhere in what the names lead to, and where can't be told.
    cut: bool,
}

/// How a change of one field bears on what is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Touch {
    /// What is read is the field changed, or in it.
    Is,
    /// The field changed is in what is read, or may be.
    MayBe,
    No,
}

impl Field {
    fn within(&self, name: String) -> Field {
        let mut field = self.clone();
        if field.cut || field.names.len() >= NAMES {
            field.cut = true;
        } else {
            field.names.push(name);
        }
        field
    }

    fn cut(&self) -> Field {
        Field { cut: true, ..self.clone() }
    }

    /// What a change of this one does to `read`.
    fn touches(&self, read: &Field) -> Touch {
        if self.names.iter().zip(&read.names).any(|(a, b)| a != b) {
            Touch::No
        } else if self.names.len() <= read.names.len() && !self.cut {
            Touch::Is
        } else {
            Touch::MayBe
        }
    }
}

impl std::fmt::Display for Field {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.names.join("."))
    }
}

/// A name in a body that stands for the state, or for one of its fields.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Root {
    State,
    Field(Field),
}

impl Root {
    fn within(&self, name: String) -> Root {
        Root::Field(match self {
            Root::State => Field { names: vec![name], cut: false },
            Root::Field(field) => field.within(name),
        })
    }

    /// Somewhere in it. In the state itself, that could be anywhere: not followed.
    fn cut(&self) -> Option<Root> {
        match self {
            Root::State => None,
            Root::Field(field) => Some(Root::Field(field.cut())),
        }
    }
}

/// How sure it is that something happens on a way through a piece of code, given that the code runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum When {
    /// On every way that comes out of it.
    Always,
    /// On some: it stands under a condition.
    Sometimes,
    /// On some, and a way out (`return`, `?`, `break`) was passed since: whether what follows still runs may hang on it.
    Before,
}

/// What a handler may do to the state that isn't a plain change of what `poll` reads, the one to name first first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Maybe {
    /// It changes a field that a function `poll` may call reads.
    MayBeRead,
    /// It changes a field in one that `poll` reads as a whole.
    Within,
    /// It changes a field that a `poll` reads, and whether of the same state can't be told.
    OtherState,
    /// Code that isn't followed may change a field `poll` reads.
    MayChange,
    /// It changes a field, and what `poll` reads can't be seen.
    PollUnseen,
    /// It hands the state to code out of sight.
    HandsOn,
}

/// What happens on one way through a body, up to asking for a poll: from there on nothing is wrong with it.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Path {
    /// Where it first calls `live_only`.
    live: Option<(When, Site)>,
    /// Whether it changes a field `poll` reads.
    change: Option<When>,
    /// Whether one call can do both. Two conditions that nothing ties together may rule each other out.
    together: bool,
    /// Whether a function it may call, one of several of a name, calls `live_only`.
    maybe_live: bool,
    /// Whether it hands its `Tx` to code out of sight.
    tx_out: bool,
    maybe: Option<Maybe>,
}

/// Where something happens, the state's field it is about, and why it can't be followed; empty where there is none.
#[derive(Clone, Debug)]
struct Fact {
    field: String,
    at: Site,
    why: String,
}

/// An example of each thing a [`Path`] says.
#[derive(Clone, Debug, Default)]
struct Facts {
    change: Option<Rc<Fact>>,
    maybe_live: Option<Rc<Fact>>,
    tx_out: Option<Rc<Fact>>,
    maybe: Option<Rc<Fact>>,
}

/// The builds that have a [`Path`], by the `#[cfg(..)]` on it and the functions written once for each build, and its examples.
#[derive(Clone, Debug, Default)]
struct Built {
    under: Cfg,
    facts: Facts,
}

/// The ways through a piece of code, told apart only by what matters here: there are few, however many branches it has
/// and however many builds.
#[derive(Clone, Debug, Default)]
struct Paths(BTreeMap<Path, Built>);

impl Paths {
    /// Code that does nothing.
    fn start() -> Paths {
        Paths::one(Path::default(), Facts::default())
    }

    fn one(path: Path, facts: Facts) -> Paths {
        Paths(BTreeMap::from([(path, Built { under: Cfg::ALWAYS, facts })]))
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Adds one way; says whether it is new, or new in some build.
    fn put(&mut self, path: Path, way: Built) -> bool {
        match self.0.entry(path) {
            Entry::Vacant(e) => {
                e.insert(way);
                true
            }
            Entry::Occupied(mut e) => {
                let known = &mut e.get_mut().under;
                let new = !way.under.implies(known);
                if new {
                    *known = known.or(&way.under);
                }
                new
            }
        }
    }

    /// Says whether that is more than there was.
    fn add(&mut self, other: Paths) -> bool {
        let before = self.0.len();
        let mut more = false;
        for (path, way) in other.0 {
            more |= self.put(path, way);
        }
        if self.0.len() <= PATHS {
            return more;
        }
        // One `live_only` stands for them all.
        let first = self.0.keys().find_map(|p| p.live.as_ref()).map(|(_, site)| site.clone());
        for (mut path, way) in std::mem::take(&mut self.0) {
            if let (Some((_, site)), Some(first)) = (&mut path.live, &first) {
                *site = first.clone();
            }
            self.put(path, way);
        }
        self.0.len() > before
    }

    /// Those of the builds that have `under`.
    fn in_builds(&self, under: &Cfg) -> Paths {
        let mut out = self.clone();
        out.0.retain(|_, way| {
            way.under = way.under.and(under);
            way.under.can_hold()
        });
        out
    }

    /// These, and then `next`.
    fn then(&self, next: &Paths) -> Paths {
        let mut out = Paths::default();
        for (a, first) in &self.0 {
            let mut row = Paths::default();
            for (b, Built { under, facts: second }) in &next.0 {
                let under = first.under.and(under);
                if !under.can_hold() {
                    continue;
                }
                let first = &first.facts;
                // Both can happen when neither hangs on a condition that the other doesn't share.
                let tied = |a: Option<When>, b: Option<When>| {
                    matches!((a, b), (Some(When::Always), Some(_)) | (Some(When::Sometimes), Some(When::Always)))
                };
                let when = |p: &Path| p.live.as_ref().map(|(when, _)| *when);
                let path = Path {
                    live: match (&a.live, &b.live) {
                        (Some(a), Some(b)) => Some(if b.0 < a.0 { b.clone() } else { a.clone() }),
                        (a, b) => a.clone().or_else(|| b.clone()),
                    },
                    change: a.change.into_iter().chain(b.change).min(),
                    together: a.together || b.together || tied(when(a), b.change) || tied(a.change, when(b)),
                    maybe_live: a.maybe_live || b.maybe_live,
                    tx_out: a.tx_out || b.tx_out,
                    maybe: a.maybe.into_iter().chain(b.maybe).min(),
                };
                let from_b = |a: Option<bool>| a.unwrap_or(false);
                let facts = Facts {
                    change: if from_b(b.change.map(|b| a.change.is_none_or(|a| b < a))) { &second.change } else { &first.change }.clone(),
                    maybe_live: first.maybe_live.clone().or_else(|| second.maybe_live.clone()),
                    tx_out: first.tx_out.clone().or_else(|| second.tx_out.clone()),
                    maybe: if from_b(b.maybe.map(|b| a.maybe.is_none_or(|a| b < a))) { &second.maybe } else { &first.maybe }.clone(),
                };
                row.put(path, Built { under, facts });
            }
            out.add(row);
        }
        out
    }

    /// These, any number of times over, none included.
    fn repeated(&self) -> Paths {
        let mut out = Paths::start();
        loop {
            let before = out.0.len();
            let more = out.then(self);
            if !out.add(more) || out.0.len() < before {
                return out;
            }
        }
    }

    /// These as seen from outside: what only some of them do hangs on a condition. `beside` are the other ways out. A way
    /// that only other builds have is no condition.
    fn seen_from_outside(self, beside: &[&Paths]) -> Paths {
        let without = |lacks: fn(&Path) -> bool| -> Vec<Cfg> {
            let all = self.0.iter().chain(beside.iter().flat_map(|p| p.0.iter()));
            all.filter(|(p, _)| lacks(p)).map(|(_, way)| way.under.clone()).collect()
        };
        let (live, change) = (without(|p| p.live.is_none()), without(|p| p.change.is_none()));
        let some = |without: &[Cfg], under: &Cfg| without.iter().any(|w| w.and(under).can_hold());
        self.map(|path, way| {
            if let Some((when, _)) = &mut path.live
                && some(&live, &way.under)
            {
                *when = (*when).max(When::Sometimes);
            }
            if path.change.is_some() && some(&change, &way.under) {
                path.change = path.change.map(|when| when.max(When::Sometimes));
            }
        })
    }

    /// These, once a way out was passed.
    fn past_a_way_out(self) -> Paths {
        let after = |when: When| if when == When::Always { when } else { When::Before };
        self.map(|path, _| {
            path.live = path.live.take().map(|(when, site)| (after(when), site));
            path.change = path.change.map(after);
        })
    }

    /// These, done by a call at `site`.
    fn called_at(self, site: &Site) -> Paths {
        let here = |fact: &Option<Rc<Fact>>| fact.as_ref().map(|f| Rc::new(Fact { at: site.clone(), ..(**f).clone() }));
        self.map(|path, Built { facts, .. }| {
            path.live = path.live.take().map(|(when, _)| (when, site.clone()));
            *facts = Facts {
                change: here(&facts.change),
                maybe_live: here(&facts.maybe_live),
                tx_out: here(&facts.tx_out),
                maybe: here(&facts.maybe),
            };
        })
    }

    fn map(self, mut f: impl FnMut(&mut Path, &mut Built)) -> Paths {
        let mut out = Paths::default();
        for (mut path, mut way) in self.0 {
            f(&mut path, &mut way);
            out.put(path, way);
        }
        out
    }
}

/// What a body does with the state and the `Tx` it is given, and what the functions it calls do. Each call copies it: what
/// grows with the code below, as the fields read there do, is in [`Own`].
#[derive(Clone, Debug, Default)]
struct Uses {
    /// Where it first hands the state to code out of sight, and why that can't be followed.
    state_out: Option<(Site, String)>,
    /// The builds in which it asks for a poll, on any way through it. `None` when none does.
    asks: Option<Cfg>,
    /// The ways through it that don't ask for one.
    paths: Paths,
}

impl Uses {
    /// Adds what a later reading found; says whether that is more than was known.
    fn grow(&mut self, more: Uses) -> bool {
        let mut grew = self.state_out.is_none() && more.state_out.is_some();
        self.state_out = self.state_out.take().or(more.state_out);
        grew |= more.asks.is_some_and(|under| self.asks_under(&under));
        for (path, way) in more.paths.0 {
            grew |= self.paths.put(path, way);
        }
        grew
    }

    /// It asks for a poll in the builds of `under`, too; says whether that wasn't known.
    fn asks_under(&mut self, under: &Cfg) -> bool {
        if !under.can_hold() || self.asks.as_ref().is_some_and(|known| under.implies(known)) {
            return false;
        }
        self.asks = Some(self.asks.as_ref().map_or_else(|| under.clone(), |known| known.or(under)));
        true
    }
}

/// The state's fields that code reads.
#[derive(Clone, Debug, Default)]
struct Reads {
    sure: BTreeSet<Field>,
    /// Those that a function it may call reads: one of several of a name.
    maybe: BTreeSet<Field>,
}

/// What a body reads itself, and the readings it calls: what those read is found by [`Reader::reads_from`]. A
/// [`Code::OneOf`] reads nothing itself, and calls its functions.
#[derive(Clone, Debug, Default)]
struct Own {
    reads: Reads,
    /// Each with whether it is only one of several that may be called.
    calls: HashSet<(Reading, bool)>,
    /// The readings of each function it calls that is written once for each build, two or more.
    by_build: HashSet<Vec<Reading>>,
}

/// What the poll hooks of one state read, and why that may not be all of it.
#[derive(Clone, Debug, Default)]
struct Polls {
    reads: BTreeSet<Field>,
    maybe_reads: BTreeSet<Field>,
    /// What hooks read whose state may be this one.
    of_another: BTreeSet<Field>,
    unread: Vec<String>,
}

impl Polls {
    /// What a change of `field` is to the hooks. `Some(None)` when one reads it, and the field that says so.
    fn see(&self, field: &Field) -> Option<(Option<Maybe>, Field)> {
        let mut within = None;
        for read in &self.reads {
            match field.touches(read) {
                Touch::Is => return Some((None, read.clone())),
                Touch::MayBe => within = within.or(Some((Some(Maybe::Within), read.clone()))),
                Touch::No => {}
            }
        }
        let one_of =
            |reads: &BTreeSet<Field>, maybe| reads.iter().find(|r| field.touches(r) != Touch::No).map(|r| (Some(maybe), r.clone()));
        one_of(&self.maybe_reads, Maybe::MayBeRead).or(within).or_else(|| one_of(&self.of_another, Maybe::OtherState))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Code {
    /// An index into [`crate::places::Places::found`].
    Place(usize),
    /// An index into [`rune_a11y_lint::Tree::functions`].
    Function(usize),
    /// Any one of these functions, which one can't be told.
    OneOf(List),
}

/// What any of the functions a call may be is known to do so far.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct OneOf {
    /// Whether one hands the state to code out of sight.
    state_out: bool,
    /// Whether one asks for a poll, or hands its `Tx` to code out of sight.
    tx_out: bool,
    live: bool,
    /// What to name first, the function that does it, the first of those that do, and the field it is about.
    maybe: Option<(Maybe, usize, String)>,
}

impl OneOf {
    /// Adds what its function `f` is known to do; says whether that is more than was known.
    fn learn(&mut self, f: usize, uses: &Uses) -> bool {
        let before = (self.state_out, self.tx_out, self.live, self.maybe.clone());
        self.state_out |= uses.state_out.is_some();
        self.tx_out |= uses.asks.is_some();
        let mut first: Option<(Maybe, &str)> = None;
        for (p, Built { facts: of, .. }) in &uses.paths.0 {
            self.tx_out |= p.tx_out;
            self.live |= p.live.is_some() || p.maybe_live;
            let changed = of.change.as_ref().map(|c| (Maybe::MayChange, c));
            for (maybe, of) in changed.into_iter().chain(p.maybe.zip(of.maybe.as_ref())) {
                if first.is_none_or(|(m, _)| maybe < m) {
                    first = Some((maybe, &of.field));
                }
            }
        }
        if let Some((maybe, field)) = first
            && self.maybe.as_ref().is_none_or(|(m, by, _)| (maybe, f) <= (*m, *by))
        {
            self.maybe = Some((maybe, f, field.to_string()));
        }
        before != (self.state_out, self.tx_out, self.live, self.maybe.clone())
    }
}

/// How far the functions of a list were asked, and what they do.
#[derive(Debug, Default)]
struct Asked {
    /// How many of them were asked, from the first on.
    count: usize,
    all: Rc<OneOf>,
}

/// A body, and what its parameters stand for, by position; `self` is a method's first.
type Reading = (Code, Vec<(usize, Root)>);

/// Reads each body once for each thing its parameters stand for, and again only when a function it calls turns out to do
/// more: how many ways lead to a function doesn't matter, nor does a cycle.
struct Reader<'c, 'a> {
    cx: &'c Context<'a>,
    /// `None` while the poll hooks themselves are read.
    polls: Option<&'c Polls>,
    done: HashMap<Reading, Uses>,
    own: HashMap<Reading, Own>,
    /// What the functions of a list do, for each reading of a [`Code::OneOf`].
    one_of: HashMap<Reading, Asked>,
    callers: HashMap<Reading, BTreeSet<Reading>>,
    /// In how many ways each function is read.
    ways: HashMap<usize, usize>,
    /// To read, or to read again: something they call does more than was known.
    todo: VecDeque<Reading>,
    waiting: HashSet<Reading>,
    /// How many readings stand inside each other.
    depth: usize,
}

impl<'c, 'a> Reader<'c, 'a> {
    fn new(cx: &'c Context<'a>, polls: Option<&'c Polls>) -> Reader<'c, 'a> {
        Reader {
            cx,
            polls,
            done: HashMap::new(),
            own: HashMap::new(),
            one_of: HashMap::new(),
            callers: HashMap::new(),
            ways: HashMap::new(),
            todo: VecDeque::new(),
            waiting: HashSet::new(),
            depth: 0,
        }
    }

    /// What the place `i` does with its state. `None` when its code wasn't found.
    fn place(&mut self, i: usize) -> Option<Uses> {
        self.cx.places.found.get(i).and_then(|p| self.cx.place_code(&p.place))?;
        let start: Reading = (Code::Place(i), vec![(0, Root::State)]);
        self.later(start.clone());
        loop {
            while let Some(reading) = self.todo.pop_front() {
                self.waiting.remove(&reading);
                self.now(&reading);
            }
            if !self.let_return() {
                break;
            }
        }
        self.done.get(&start).cloned()
    }

    /// What the place `i`, read by [`Reader::place`], and all that it calls read. Each reading is looked at once, or twice
    /// when it is both called and may be called.
    fn reads_from(&self, i: usize) -> Reads {
        let mut out = Reads::default();
        let mut todo = vec![((Code::Place(i), vec![(0, Root::State)]), false)];
        let mut seen: HashSet<(Reading, bool)> = todo.iter().cloned().collect();
        while let Some((reading, maybe)) = todo.pop() {
            let Some(own) = self.own.get(&reading) else { continue };
            let sure = if maybe { &mut out.maybe } else { &mut out.sure };
            sure.extend(own.reads.sure.iter().cloned());
            out.maybe.extend(own.reads.maybe.iter().cloned());
            for builds in own.by_build.iter().filter(|_| !maybe) {
                // Every build reads what each of them reads itself. What is below them is only looked at as what may be read.
                let mut each = builds.iter().map(|b| self.own.get(b).map(|own| &own.reads.sure));
                let first = each.next().flatten().into_iter().flatten();
                let rest: Vec<_> = each.collect();
                out.sure.extend(first.filter(|field| rest.iter().all(|r| r.is_some_and(|r| r.contains(*field)))).cloned());
            }
            let by_build = own.by_build.iter().flatten().map(|called| (called, true));
            for (called, one_of) in own.calls.iter().map(|(called, one_of)| (called, *one_of)).chain(by_build) {
                let next = (called.clone(), maybe || one_of);
                if seen.insert(next.clone()) {
                    todo.push(next);
                }
            }
        }
        out
    }

    /// A function that seems never to return, though its type doesn't say so, hides whatever follows its call. It calls
    /// itself on every way, or a name was taken for its own: let it return, having done nothing. Says whether any did.
    fn let_return(&mut self) -> bool {
        let stuck: Vec<Reading> = (self.done.iter())
            .filter(|(_, uses)| uses.paths.is_empty() && uses.asks.is_none())
            .filter(|((code, _), _)| match code {
                Code::Function(f) => !matches!(self.cx.code(*f), Some((Body::Fn(sig, _), _)) if never_returns(sig)),
                Code::Place(_) | Code::OneOf(_) => false,
            })
            .map(|(reading, _)| reading.clone())
            .collect();
        for reading in &stuck {
            self.done.entry(reading.clone()).or_default().paths = Paths::start();
            self.tell_callers(reading);
        }
        !stuck.is_empty()
    }

    fn later(&mut self, reading: Reading) {
        if self.waiting.insert(reading.clone()) {
            self.todo.push_back(reading);
        }
    }

    /// Reads `reading`, and has its callers read again when it does more than was known.
    fn now(&mut self, reading: &Reading) {
        let (uses, own) = self.read(reading);
        // It reads and calls the same each time: what its callees do changes only the paths.
        self.own.entry(reading.clone()).or_insert(own);
        if self.done.entry(reading.clone()).or_default().grow(uses) {
            self.tell_callers(reading);
        }
    }

    /// Has the callers of `reading`, which does more than was known, read again. A list it is in learns that at once, so
    /// that no call is answered with less than is known of the list's functions.
    fn tell_callers(&mut self, reading: &Reading) {
        for caller in self.callers.get(reading).cloned().unwrap_or_default() {
            match (caller.0, reading.0) {
                (Code::OneOf(_), Code::Function(f)) => self.learn(&caller, f, reading),
                _ => self.later(caller),
            }
        }
    }

    /// Adds what `f`, read as `reading`, is known to do to the list `one_of`.
    fn learn(&mut self, one_of: &Reading, f: usize, reading: &Reading) {
        self.cx.budget.tick();
        let (Some(asked), Some(uses)) = (self.one_of.get_mut(one_of), self.done.get(reading)) else { return };
        if Rc::make_mut(&mut asked.all).learn(f, uses) {
            self.tell_callers(one_of);
        }
    }

    /// What `f`, given `roots`, is known to do so far, and the reading that says so. `Err` says why it isn't followed.
    fn function(&mut self, f: usize, roots: Vec<(usize, Root)>, caller: &Reading) -> Result<(Uses, Reading), &'static str> {
        if self.cx.code(f).is_none() {
            return Err("its code wasn't found");
        }
        let reading = (Code::Function(f), roots);
        if !self.done.contains_key(&reading) {
            let ways = self.ways.entry(f).or_default();
            if *ways >= WAYS {
                return Err("it is called in more ways than are followed");
            }
            *ways += 1;
            self.done.insert(reading.clone(), Uses::default());
            if self.depth < DEPTH {
                // What it does is known before its caller goes on, unless they call each other.
                self.depth += 1;
                self.now(&reading);
                self.depth -= 1;
            } else {
                self.later(reading.clone());
            }
        }
        self.callers.entry(reading.clone()).or_default().insert(caller.clone());
        Ok((self.done.get(&reading).cloned().unwrap_or_default(), reading))
    }

    /// What a call of any function of `list`, given `roots`, is known to do so far. The functions are asked once, not once
    /// for each call. One of them may come to such a call itself while they are asked: that goes on with those not asked
    /// yet. Said to do nothing, the list would leave its caller a way through that is never taken back.
    fn any_of(&mut self, list: List, roots: Vec<(usize, Root)>, caller: &Reading) -> (Rc<OneOf>, Reading) {
        let reading = (Code::OneOf(list), roots);
        let candidates = self.cx.candidates(list);
        let all = loop {
            let asked = self.one_of.entry(reading.clone()).or_default();
            let Some(&f) = candidates.get(asked.count) else { break asked.all.clone() };
            asked.count += 1;
            if self.function(f, reading.1.clone(), &reading).is_ok() {
                let function = (Code::Function(f), reading.1.clone());
                self.learn(&reading, f, &function);
                self.own.entry(reading.clone()).or_default().calls.insert((function, false));
            }
        };
        self.callers.entry(reading.clone()).or_default().insert(caller.clone());
        (all, reading)
    }

    fn read(&mut self, reading: &Reading) -> (Uses, Own) {
        let cx = self.cx;
        let code = match reading.0 {
            Code::Function(f) => cx.code(f),
            Code::Place(i) => cx.places.found.get(i).and_then(|p| cx.place_code(&p.place)),
            Code::OneOf(_) => None,
        };
        let Some((body, at)) = code else { return Default::default() };
        let mut w = Walker {
            reader: self,
            reading,
            at,
            generics: body.generics(),
            names: Scopes::new(),
            uses: Uses { paths: Paths::start(), ..Uses::default() },
            own: Own::default(),
            jumps: BTreeMap::new(),
            loops: Vec::new(),
            under: Cfg::ALWAYS,
        };
        w.parameters(body, &reading.1);
        match body {
            Body::Fn(_, block) => w.visit_block(block),
            Body::Closure(c) => w.visit_expr(&c.body),
        }
        let returned = w.jumps.remove(&Jump::Return).unwrap_or_default();
        w.uses.paths.add(returned);
        let paths = std::mem::take(&mut w.uses.paths);
        (Uses { paths: paths.seen_from_outside(&[]), ..w.uses }, w.own)
    }
}

fn never_returns(sig: &syn::Signature) -> bool {
    matches!(&sig.output, syn::ReturnType::Type(_, ty) if matches!(**ty, syn::Type::Never(_)))
}

/// The type of the state a poll hook or a handler is given, if it is written.
fn state_of(cx: &Context<'_>, i: usize) -> Option<TypeId> {
    let (body, at) = cx.place_code(&cx.places.found.get(i)?.place)?;
    match body.params().into_iter().next()? {
        (Some(name), None) if name == "self" => cx.owner(at),
        (_, ty) => cx.written_type(at, &body.generics(), ty?),
    }
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    let mut unseen = Vec::new();
    for o in cx.places.out_of_sight.iter().filter(|o| o.kind == Kind::Poll) {
        let at = Site::from_place(&o.place).show(cx.tree);
        unseen.push(format!("the poll hook `{}` at {at} is out of sight", o.written));
    }
    let places = |kind| cx.places.found.iter().enumerate().filter(move |(_, p)| p.kind == kind);
    let mut hooks: Vec<(Option<TypeId>, Uses, Reads)> = Vec::new();
    let mut reader = Reader::new(cx, None);
    for (i, p) in places(Kind::Poll) {
        match reader.place(i) {
            Some(uses) => hooks.push((state_of(cx, i), uses, reader.reads_from(i))),
            None => unseen.push(format!("the code of the poll hook at {} wasn't found", Site::from_place(&p.place).show(cx.tree))),
        }
    }
    if hooks.is_empty() && unseen.is_empty() {
        // No poll hook: no work waits for one.
        return;
    }
    // The handlers of each state.
    let mut states: BTreeMap<Option<TypeId>, Vec<usize>> = BTreeMap::new();
    for (i, _) in places(Kind::Handler) {
        states.entry(state_of(cx, i)).or_default().push(i);
    }
    let written: BTreeSet<&TypeId> = states.keys().chain(hooks.iter().map(|(of, ..)| of)).flatten().collect();
    for (state, handlers) in &states {
        let mut polls = Polls { unread: unseen.clone(), ..Polls::default() };
        for (of, uses, read) in &hooks {
            let same = match (state, of) {
                (Some(a), Some(b)) => a.same(b),
                // Not written: it is the one there is.
                _ if written.len() <= 1 => Same::Yes,
                _ => Same::Unknown,
            };
            let reads = || read.sure.iter().cloned();
            let maybe_reads = || read.maybe.iter().cloned();
            match same {
                Same::No => continue,
                Same::Yes => {
                    polls.reads.extend(reads());
                    polls.maybe_reads.extend(maybe_reads());
                }
                Same::Unknown => polls.of_another.extend(reads().chain(maybe_reads())),
            }
            polls
                .unread
                .extend(uses.state_out.iter().map(|(site, why)| format!("`poll` hands its state on at {}: {why}", site.show(cx.tree))));
        }
        cx.budget.tick();
        if polls.reads.is_empty() && polls.maybe_reads.is_empty() && polls.of_another.is_empty() && polls.unread.is_empty() {
            continue;
        }
        check_handlers(cx, &polls, handlers, out);
    }
}

/// Reads `handlers`, whose state the hooks of `polls` are given too.
fn check_handlers(cx: &Context<'_>, polls: &Polls, handlers: &[usize], out: &mut Report) {
    let mut reader = Reader::new(cx, Some(polls));
    for &i in handlers {
        let Some(uses) = reader.place(i) else { continue };
        // For each `live_only`, what is wrong with it: a finding before a site that isn't read.
        let mut said: BTreeMap<Site, (u8, String, Cfg)> = BTreeMap::new();
        // The builds that have the handler: what only others do is none of its ways, nor a mistake in it.
        let own = cx.places.found.get(i).map_or_default(|p| cx.index.cfgs.at(&Site::from_place(&p.place)));
        for (path, way) in &uses.paths.0 {
            // Where the handler asks for a poll on another way only in some builds, that covers nothing in the others.
            let quiet = uses.asks.as_ref().map_or_else(|| way.under.clone(), |asks| way.under.and(&asks.negated()));
            let (asks, under) = if own.and(&quiet).can_hold() {
                (false, quiet)
            } else if own.and(&way.under).can_hold() {
                (true, way.under.clone())
            } else {
                continue;
            };
            let Some((site, rank, why)) = judge(cx, polls, asks, path, &way.facts) else { continue };
            match said.get_mut(&site) {
                Some((before, ..)) if *before < rank => {}
                // Wrong in the builds of either way.
                Some((before, _, known)) if *before == rank => *known = known.or(&under),
                _ => {
                    said.insert(site, (rank, why, under));
                }
            }
        }
        for (site, (rank, why, under)) in said {
            if rank == 0 {
                // `site` is in the handler, and stands under what that does.
                let under = cx.index.cfgs.at(&site).and(&under);
                cx.report(out, RULE, site, under, why);
            } else {
                out.not_read.push(NotRead { rule: RULE, site, why });
            }
        }
    }
}

/// What is wrong on one way through a handler, at which `live_only`: 0 for a finding, and more for what can't be told.
/// `asks` says that the handler asks for a poll on another way, in every build that has this one.
fn judge(cx: &Context<'_>, polls: &Polls, asks: bool, path: &Path, facts: &Facts) -> Option<(Site, u8, String)> {
    let show = |fact: &Fact| fact.at.show(cx.tree);
    let Some((_, live)) = &path.live else {
        let (maybe, change) = (facts.maybe_live.as_ref()?, facts.change.as_ref()?);
        let field = &change.field;
        let why = format!("this handler changes `{field}` ({}), which `poll` reads, and may be live-only: {}", show(change), maybe.why);
        return Some((maybe.at.clone(), 1, why));
    };
    if let (Some(_), Some(change)) = (path.change, &facts.change) {
        let (field, at) = (&change.field, show(change));
        if let Some(tx) = &facts.tx_out {
            let why = format!(
                "this live-only handler changes `{field}`, which `poll` reads, and hands its `Tx` on at {}, which may ask for a poll: {}",
                show(tx),
                tx.why
            );
            return Some((live.clone(), 1, why));
        }
        if !path.together {
            let why = format!(
                "this handler calls `live_only` and changes `{field}` ({at}), which `poll` reads, each under a condition of its own: \
                 whether one call does both can't be told"
            );
            return Some((live.clone(), 2, why));
        }
        if asks {
            let why = format!(
                "this live-only handler changes `{field}` ({at}), which `poll` reads, and asks for a poll only under a condition: \
                 whether that covers this change can't be told"
            );
            return Some((live.clone(), 2, why));
        }
        let message = format!(
            "this handler calls `live_only` and changes `{field}` ({at}), which `poll` reads, but doesn't ask for a poll: \
             the work waits for the next event; call `tx.request_poll()` beside `tx.live_only()`"
        );
        return Some((live.clone(), 0, message));
    }
    let (maybe, fact) = (path.maybe?, facts.maybe.as_ref()?);
    let (field, at, how) = (&fact.field, show(fact), &fact.why);
    let why = match maybe {
        Maybe::MayBeRead => {
            format!("this live-only handler changes `{field}` ({at}), which a function `poll` may call reads; which it calls can't be told")
        }
        Maybe::Within => {
            format!("this live-only handler changes `{field}` ({at}), and whether `poll` looks at that can't be told: it {how}")
        }
        Maybe::OtherState => format!(
            "this live-only handler changes `{field}` ({at}), which a `poll` reads, and whether both have the same state can't be told: \
             a state's type isn't written, or isn't found"
        ),
        Maybe::MayChange => format!("this live-only handler may change `{field}` at {at}, which `poll` reads: {how}"),
        Maybe::PollUnseen => {
            let poll = polls.unread.first().map_or("", String::as_str);
            format!("this live-only handler changes `{field}` ({at}), and whether `poll` reads it can't be seen: {poll}")
        }
        Maybe::HandsOn => format!("this live-only handler hands its state on at {at}, where it may queue work: {how}"),
    };
    Some((live.clone(), 3 + maybe as u8, why))
}

/// Where code goes instead of to what follows it. A loop or a labeled block is named by how many stand around it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Jump {
    Return,
    Break(usize),
    Continue(usize),
}

/// A loop or a labeled block around the code being read.
struct Around {
    label: Option<String>,
    is_loop: bool,
}

/// What a name stands for.
#[derive(Clone, Debug, Default)]
struct Local {
    root: Option<Root>,
    tx: bool,
    /// The type of a value, or of what it points to.
    ty: Option<TypeId>,
}

struct Walker<'r, 'c, 'a> {
    reader: &'r mut Reader<'c, 'a>,
    reading: &'r Reading,
    at: Stands,
    generics: Vec<String>,
    names: Scopes<Local>,
    /// What was found so far. Its paths are those that reach the code being read, from the start of the innermost piece
    /// read by itself ([`Walker::piece`]).
    uses: Uses,
    own: Own,
    /// The paths that left for somewhere else.
    jumps: BTreeMap<Jump, Paths>,
    loops: Vec<Around>,
    /// What the code being read stands under in this body, by the `#[cfg(..)]` around it.
    under: Cfg,
}

/// `e` without parentheses, `&`, `&mut` and `*`.
fn peel(e: &Expr) -> &Expr {
    match e {
        Expr::Paren(p) => peel(&p.expr),
        Expr::Group(g) => peel(&g.expr),
        Expr::Reference(r) => peel(&r.expr),
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => peel(&u.expr),
        e => e,
    }
}

/// Whether `e` is a field given by its value: `s.count`, not `&s.count`. What can be is copied, and not in the state.
fn is_copied(e: &Expr) -> bool {
    match e {
        Expr::Paren(p) => is_copied(&p.expr),
        Expr::Group(g) => is_copied(&g.expr),
        e => matches!(e, Expr::Field(_) | Expr::Index(_)),
    }
}

/// Whether `e` is a name alone: `n = 1` sets that variable, not what it points to.
fn is_variable(e: &Expr) -> bool {
    match e {
        Expr::Paren(p) => is_variable(&p.expr),
        Expr::Group(g) => is_variable(&g.expr),
        e => matches!(e, Expr::Path(_)),
    }
}

fn member(m: &syn::Member) -> String {
    match m {
        syn::Member::Named(n) => n.to_string(),
        syn::Member::Unnamed(i) => i.index.to_string(),
    }
}

/// The paths of a piece of code, and those that left it.
type Piece = (Paths, BTreeMap<Jump, Paths>);

impl Walker<'_, '_, '_> {
    fn parameters(&mut self, body: Body<'_>, roots: &[(usize, Root)]) {
        for (i, (name, ty)) in body.params().into_iter().enumerate() {
            let root = roots.iter().find(|(at, _)| *at == i).map(|(_, root)| root.clone());
            if let Some(name) = name {
                let tx = ty.is_some_and(|t| self.is_tx_type(t));
                let ty = if name == "self" { self.reader.cx.owner(self.at) } else { ty.and_then(|t| self.written(t)) };
                self.names.bind(name, Some(Local { root, tx, ty }));
                continue;
            }
            // `State { actions, .. }: &mut State`, taken apart where it comes in.
            let pat = match body {
                Body::Fn(sig, _) => sig.inputs.iter().nth(i).and_then(|a| if let syn::FnArg::Typed(t) = a { Some(&*t.pat) } else { None }),
                Body::Closure(c) => c.inputs.iter().nth(i),
            };
            if let Some(pat) = pat {
                self.bind(pat, &Local { root, ..Local::default() });
            }
        }
    }

    /// The type `ty`, unless it is a type parameter.
    fn written(&self, ty: &syn::Type) -> Option<TypeId> {
        self.reader.cx.written_type(self.at, &self.generics, ty)
    }

    fn is_tx_type(&self, ty: &syn::Type) -> bool {
        type_name(ty).is_some_and(|t| t == "Tx" && !self.generics.contains(&t))
    }

    fn local(&self, e: &Expr) -> Option<&Local> {
        match peel(e) {
            Expr::Path(p) => p.path.get_ident().and_then(|i| self.names.get(&i.to_string())),
            _ => None,
        }
    }

    /// What `e` stands for: the state, or the field of it that `e` is or is in (`s.queue`, `s.queue[0].len`, `q` after
    /// `let q = &mut s.queue`).
    fn root(&self, e: &Expr) -> Option<Root> {
        match peel(e) {
            Expr::Field(f) => Some(self.root(&f.base)?.within(member(&f.member))),
            Expr::Index(i) => self.root(&i.expr),
            e => self.local(e).and_then(|l| l.root.clone()),
        }
    }

    /// The state, or the field of it, that code given `e` can change. A field given by its value is a copy of it.
    fn handed(&self, e: &Expr) -> Option<Root> {
        if is_copied(e) { None } else { self.root(e) }
    }

    /// Reads `e`, which stands for `root`, for what is in its indices alone: who uses it says what it reads.
    fn look(&mut self, e: &Expr, root: Option<&Root>) {
        if root.is_some() { self.assigned(e) } else { self.visit_expr(e) }
    }

    fn all_read(&mut self, roots: &[Option<Root>]) {
        for root in roots {
            self.reads(root.as_ref());
        }
    }

    fn reads(&mut self, root: Option<&Root>) {
        if let Some(Root::Field(field)) = root {
            self.own.reads.sure.insert(field.clone());
        }
    }

    fn is_tx(&self, e: &Expr) -> bool {
        self.local(e).is_some_and(|l| l.tx)
    }

    /// The type written for `e`: a name, or a field of a struct of the tree's.
    fn type_of(&self, e: &Expr) -> Option<TypeId> {
        match peel(e) {
            Expr::Field(f) => self.reader.cx.field_type(&self.type_of(&f.base)?, &member(&f.member)),
            e => self.local(e).and_then(|l| l.ty.clone()),
        }
    }

    /// Binds the names of `pat` to what they are of `value`; each hides one of its name before it.
    fn bind(&mut self, pat: &Pat, value: &Local) {
        match pat {
            Pat::Ident(i) => {
                self.names.bind(i.ident.to_string(), Some(value.clone()));
                if let Some((_, p)) = &i.subpat {
                    self.bind(p, value);
                }
            }
            Pat::Type(t) => {
                let value = Local { root: value.root.clone(), tx: value.tx || self.is_tx_type(&t.ty), ty: self.written(&t.ty) };
                self.bind(&t.pat, &value);
            }
            Pat::Reference(r) => self.bind(&r.pat, value),
            Pat::Paren(p) => self.bind(&p.pat, value),
            // `let State { actions, .. } = s;`: each name is that field.
            Pat::Struct(p) if value.root.is_some() => {
                let of = value.root.as_ref().and_then(|r| self.taken_apart(&p.path, r));
                for f in &p.fields {
                    self.bind_field(&f.pat, of.as_ref().map(|(r, known)| if *known { r.within(member(&f.member)) } else { r.clone() }));
                }
            }
            // What is in a `Some` is what the field holds.
            Pat::TupleStruct(p) if p.path.get_ident().is_some_and(|i| i == "Some" || i == "Ok" || i == "Err") => {
                let value = Local { root: value.root.clone().filter(|r| *r != Root::State), ..Local::default() };
                p.elems.iter().for_each(|p| self.bind(p, &value));
            }
            Pat::TupleStruct(p) if value.root.is_some() => {
                let of = value.root.as_ref().and_then(|r| self.taken_apart(&p.path, r));
                self.bind_row(&p.elems, of);
            }
            Pat::Tuple(p) if value.root.is_some() => self.bind_row(&p.elems, value.root.clone().map(|r| (r, true))),
            Pat::Slice(p) => p.elems.iter().for_each(|p| self.bind(p, &Local { root: value.root.clone(), ..Local::default() })),
            p => {
                let root = value.root.as_ref().and_then(Root::cut);
                for name in pat_names(p) {
                    self.names.bind(name, Some(Local { root: root.clone(), ..Local::default() }));
                }
            }
        }
    }

    /// What the fields in a pattern that begins with `path` are in, for a value that is `root`, and whether they are known
    /// by their names there: two variants may each have a field of one name, and a name may be a variant's.
    fn taken_apart(&self, path: &syn::Path, root: &Root) -> Option<(Root, bool)> {
        let names = names(path);
        if let [.., of, variant] = names.as_slice()
            && of.starts_with(char::is_uppercase)
        {
            return Some((root.within(variant.clone()), true));
        }
        let is_struct =
            *root == Root::State || names == ["Self"] || matches!(self.reader.cx.type_id(self.at.module, &names), TypeId::Own(..));
        if is_struct { Some((root.clone(), true)) } else { Some((root.cut()?, false)) }
    }

    /// Binds what stands in a row, `(a, .., b)`: from a `..` on, which is which can't be told.
    fn bind_row(&mut self, elems: &syn::punctuated::Punctuated<Pat, syn::Token![,]>, of: Option<(Root, bool)>) {
        let mut counted = true;
        for (i, p) in elems.iter().enumerate() {
            counted &= !matches!(p, Pat::Rest(_));
            let root = of.as_ref().and_then(|(root, known)| if *known && counted { Some(root.within(i.to_string())) } else { root.cut() });
            self.bind_field(p, root);
        }
    }

    fn bind_field(&mut self, pat: &Pat, root: Option<Root>) {
        if !matches!(pat, Pat::Ident(_) | Pat::Wild(_) | Pat::Rest(_)) {
            // The pattern looks at what is in it.
            self.reads(root.as_ref());
        }
        self.bind(pat, &Local { root, ..Local::default() });
    }

    /// Reads `e` and binds the names of `pat` to its value. `looks` says that whether `pat` fits hangs on the value.
    fn bind_to(&mut self, pat: &Pat, e: &Expr, looks: bool) {
        if let (Pat::Tuple(p), Expr::Tuple(v)) = (pat, peel(e))
            && p.elems.len() == v.elems.len()
        {
            p.elems.iter().zip(&v.elems).for_each(|(p, v)| self.bind_to(p, v, looks));
            return;
        }
        // `let n = s.count;` is a copy.
        let name = match pat {
            Pat::Type(t) if !matches!(*t.ty, syn::Type::Reference(_)) => &*t.pat,
            p => p,
        };
        let copy = is_copied(e) && matches!(name, Pat::Ident(i) if i.by_ref.is_none());
        let root = self.root(e).filter(|_| !copy);
        self.look(e, root.as_ref().filter(|_| !looks));
        let ty = match peel(e) {
            Expr::Struct(s) if s.path.is_ident("Self") => self.reader.cx.owner(self.at),
            Expr::Struct(s) => Some(self.reader.cx.type_id(self.at.module, &names(&s.path))),
            e => self.type_of(e),
        };
        let value = Local { root, tx: self.is_tx(e), ty };
        self.bind(pat, &value);
    }

    /// Adds something that happens here, whatever the way that led here.
    fn happens(&mut self, path: Path, facts: Facts) {
        self.uses.paths = self.uses.paths.then(&Paths::one(path, facts));
    }

    /// The state's field `field` is changed.
    fn changes(&mut self, field: Field, at: Site) {
        let Some(polls) = self.reader.polls else { return };
        let (maybe, why) = match polls.see(&field) {
            Some((maybe, read)) => (maybe, format!("reads `{read}`")),
            None if polls.unread.is_empty() => return,
            None => (Some(Maybe::PollUnseen), String::new()),
        };
        let fact = Some(Rc::new(Fact { field: field.to_string(), at, why }));
        if maybe.is_some() {
            self.happens(Path { maybe, ..Path::default() }, Facts { maybe: fact, ..Facts::default() });
        } else {
            self.happens(Path { change: Some(When::Always), ..Path::default() }, Facts { change: fact, ..Facts::default() });
        }
    }

    fn change(&mut self, e: &Expr, site: Site) {
        match self.root(e) {
            Some(Root::Field(f)) => self.changes(f, site),
            // `*s = State::default()`: every field.
            Some(Root::State) => {
                let one = |p: &Polls| p.reads.iter().chain(&p.maybe_reads).chain(&p.of_another).next().cloned();
                if let Some(first) = self.reader.polls.and_then(one) {
                    self.changes(Field { cut: false, ..first }, site);
                }
            }
            None => {}
        }
    }

    /// The state's field `field` is given to code that isn't followed, which reads it and may change it.
    fn may_change(&mut self, field: Field, at: Site, why: String) {
        if self.reader.polls.is_some_and(|p| p.see(&field).is_some()) {
            let fact = Some(Rc::new(Fact { field: field.to_string(), at, why }));
            self.happens(Path { maybe: Some(Maybe::MayChange), ..Path::default() }, Facts { maybe: fact, ..Facts::default() });
        }
        self.own.reads.sure.insert(field);
    }

    /// The state is given to code out of sight.
    fn hands_state(&mut self, at: Site, why: String) {
        self.uses.state_out.get_or_insert_with(|| (at.clone(), why.clone()));
        let fact = Some(Rc::new(Fact { field: String::new(), at, why }));
        self.happens(Path { maybe: Some(Maybe::HandsOn), ..Path::default() }, Facts { maybe: fact, ..Facts::default() });
    }

    fn hands_tx(&mut self, at: Site, why: String) {
        let fact = Some(Rc::new(Fact { field: String::new(), at, why }));
        self.happens(Path { tx_out: true, ..Path::default() }, Facts { tx_out: fact, ..Facts::default() });
    }

    /// Reads code that `attrs` are on: the builds that don't compile it go on without it.
    fn gated<T>(&mut self, attrs: &[syn::Attribute], read: impl FnOnce(&mut Self) -> T) -> T {
        let cfg = Cfg::on(attrs);
        if self.under.implies(&cfg) {
            return read(self);
        }
        let without = self.uses.paths.in_builds(&cfg.negated());
        let read = self.only_under(&cfg, read);
        self.uses.paths.add(without);
        read
    }

    /// Reads code as only the builds with `cfg` have it.
    fn only_under<T>(&mut self, cfg: &Cfg, read: impl FnOnce(&mut Self) -> T) -> T {
        let under = self.under.and(cfg);
        let around = std::mem::replace(&mut self.under, under);
        self.uses.paths = self.uses.paths.in_builds(cfg);
        let read = read(self);
        self.under = around;
        read
    }

    /// Reads a piece of code by itself, from its start.
    fn piece(&mut self, read: impl FnOnce(&mut Self)) -> Piece {
        let paths = std::mem::replace(&mut self.uses.paths, Paths::start());
        let jumps = std::mem::take(&mut self.jumps);
        read(self);
        (std::mem::replace(&mut self.uses.paths, paths), std::mem::replace(&mut self.jumps, jumps))
    }

    /// Goes on with a piece of code that was read by itself.
    fn go_on(&mut self, (paths, jumps): Piece) {
        let left = !jumps.is_empty();
        let beside: Vec<&Paths> = std::iter::once(&paths).chain(jumps.values()).collect();
        for (to, there) in &jumps {
            let there = self.uses.paths.then(&there.clone().seen_from_outside(&beside));
            self.jumps.entry(*to).or_default().add(there);
        }
        let paths = paths.seen_from_outside(&[]);
        let before = std::mem::take(&mut self.uses.paths);
        self.uses.paths = if left { before.past_a_way_out() } else { before }.then(&paths);
    }

    /// Code that may not run: `other` is what runs instead.
    fn either(&mut self, one: impl FnOnce(&mut Self), other: impl FnOnce(&mut Self)) {
        let piece = self.piece(|w| {
            one(w);
            let first = std::mem::replace(&mut w.uses.paths, Paths::start());
            other(w);
            w.uses.paths.add(first);
        });
        self.go_on(piece);
    }

    /// Everything here goes to `to` instead.
    fn jump(&mut self, to: Jump) {
        let paths = std::mem::take(&mut self.uses.paths);
        if !paths.is_empty() {
            self.jumps.entry(to).or_default().add(paths);
        }
    }

    /// Which loop or block a `break` or `continue` means.
    fn meant(&self, label: Option<&syn::Lifetime>) -> Option<usize> {
        self.loops.iter().rposition(|l| match label {
            Some(label) => l.label.as_ref() == Some(&label.ident.to_string()),
            None => l.is_loop,
        })
    }

    /// A loop: each round runs `head`, which may end it, and then `body`. `ends` says that `head` can.
    fn rounds(&mut self, label: Option<&syn::Label>, ends: bool, head: impl FnOnce(&mut Self), body: impl FnOnce(&mut Self)) {
        let id = self.loops.len();
        self.loops.push(Around { label: label.map(|l| l.name.ident.to_string()), is_loop: true });
        let mut done = Paths::default();
        let (mut round, mut jumps) = self.piece(|w| {
            w.in_scope(|w| {
                head(w);
                done = w.uses.paths.clone();
                body(w);
            });
        });
        self.loops.pop();
        round.add(jumps.remove(&Jump::Continue(id)).unwrap_or_default());
        let broken = jumps.remove(&Jump::Break(id)).unwrap_or_default();
        let before = round.seen_from_outside(&[]).repeated();
        let mut after = before.then(&broken);
        if ends {
            after.add(before.then(&done));
        }
        let jumps = jumps.into_iter().map(|(to, there)| (to, before.then(&there))).collect();
        self.go_on((after, jumps));
    }

    fn in_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.names.enter();
        f(self);
        self.names.leave();
    }

    /// A call at `site` to `callee`, given `all`: a method's receiver first, then the arguments, in the order of the
    /// callee's parameters. `roots` says what each stands for.
    fn call(&mut self, site: Site, callee: Callee, all: &[&Expr], roots: Vec<Option<Root>>, written: &str) {
        let roots: Vec<(usize, Root)> = roots.into_iter().enumerate().filter_map(|(i, root)| Some((i, root?))).collect();
        let hands_tx = all.iter().any(|a| self.is_tx(a));
        if roots.is_empty() && !hands_tx {
            return;
        }
        let why = match callee {
            Callee::Known => {
                for (_, root) in &roots {
                    self.reads(Some(root));
                }
                return;
            }
            Callee::Tree(f) => match self.reader.function(f, roots.clone(), self.reading) {
                Ok((uses, reading)) => {
                    self.own.calls.insert((reading, false));
                    if let Some(asks) = uses.asks {
                        self.uses.asks_under(&asks.and(&self.under));
                    }
                    if let (None, Some((_, why))) = (&self.uses.state_out, uses.state_out) {
                        self.uses.state_out = Some((site.clone(), why));
                    }
                    self.go_on((uses.paths.called_at(&site), BTreeMap::new()));
                    return;
                }
                Err(why) => format!("`{written}` isn't followed: {why}"),
            },
            Callee::PerBuild { why, functions } => match self.call_each_build(&site, functions, &roots) {
                Ok(()) => return,
                Err(not) => format!("`{written}` isn't followed: {why}, and {not}"),
            },
            Callee::Unsure { why, candidates } => {
                self.call_one_of(&site, candidates, roots, hands_tx, &format!("`{written}` isn't followed: {why}"));
                return;
            }
            Callee::OutOfSight => format!("`{written}` is out of sight"),
        };
        for (_, root) in roots {
            match root {
                // A field given to code out of sight is read there, and may be changed.
                Root::Field(f) => self.may_change(f, site.clone(), why.clone()),
                Root::State => self.hands_state(site.clone(), why.clone()),
            }
        }
        if hands_tx {
            self.hands_tx(site, why);
        }
    }

    /// A call of a function that is written once for each build, `functions`: the ways through each are those of its builds.
    /// `Err` says why one isn't followed.
    fn call_each_build(&mut self, site: &Site, functions: List, roots: &[(usize, Root)]) -> Result<(), &'static str> {
        let (mut all, mut readings) = (Vec::new(), Vec::new());
        for (f, under) in self.reader.cx.per_build(functions, site) {
            let (uses, reading) = self.reader.function(f, roots.to_vec(), self.reading)?;
            if let Some(asks) = &uses.asks {
                self.uses.asks_under(&asks.and(&under).and(&self.under));
            }
            if let (None, Some((_, why))) = (&self.uses.state_out, &uses.state_out) {
                self.uses.state_out = Some((site.clone(), why.clone()));
            }
            all.push((uses, under));
            readings.push(reading);
        }
        if readings.len() == 1 {
            self.own.calls.extend(readings.into_iter().map(|reading| (reading, false)));
        } else {
            self.own.by_build.insert(readings);
        }
        // Mostly none does anything that matters here: then the build makes no difference.
        let ways =
            |uses: &Uses| (uses.asks.clone(), uses.paths.0.iter().map(|(p, way)| (p.clone(), way.under.clone())).collect::<Vec<_>>());
        let same = all.windows(2).all(|two| ways(&two[0].0) == ways(&two[1].0));
        let mut paths = Paths::default();
        for (uses, under) in all {
            paths.add(if same { uses.paths } else { uses.paths.in_builds(&under) });
        }
        self.go_on((paths.called_at(site), BTreeMap::new()));
        Ok(())
    }

    /// A call that may be any of `candidates`: what any of them does may happen.
    fn call_one_of(&mut self, site: &Site, candidates: List, roots: Vec<(usize, Root)>, hands_tx: bool, why: &str) {
        let fact = |field: &str| Some(Rc::new(Fact { field: field.to_string(), at: site.clone(), why: why.to_string() }));
        let fields = roots.iter().filter_map(|(_, r)| if let Root::Field(f) = r { Some(f.clone()) } else { None });
        self.own.reads.maybe.extend(fields);
        let (all, reading) = self.reader.any_of(candidates, roots, self.reading);
        self.own.calls.insert((reading, true));
        if all.state_out {
            self.uses.state_out.get_or_insert_with(|| (site.clone(), why.to_string()));
        }
        let tx_out = hands_tx && all.tx_out;
        let path = Path { maybe_live: all.live, tx_out, maybe: all.maybe.as_ref().map(|(maybe, ..)| *maybe), ..Path::default() };
        let facts = Facts {
            maybe_live: fact("").filter(|_| all.live),
            tx_out: fact("").filter(|_| tx_out),
            maybe: all.maybe.as_ref().and_then(|(.., field)| fact(field)),
            ..Facts::default()
        };
        self.happens(path, facts);
    }

    /// Reads an argument, and gives what it stands for: what the call does with that is the call's to say.
    fn arg(&mut self, arg: &Expr, called: &str) -> Option<Root> {
        self.gated(first_attrs(arg), |w| w.bare_arg(arg, called))
    }

    fn bare_arg(&mut self, arg: &Expr, called: &str) -> Option<Root> {
        if let Expr::Closure(c) = peel(arg) {
            self.closure(c, Some(called));
            return None;
        }
        let root = self.handed(arg);
        self.look(arg, root.as_ref());
        root
    }

    /// A closure written here, given to `called` if to anything. One that runs then and there, any number of times, is
    /// read as part of the body; a callback kept for later has a state and a `Tx` of its own, and a place is read as
    /// itself.
    fn closure(&mut self, c: &ExprClosure, called: Option<&str>) {
        let cx = self.reader.cx;
        let place = cx.index.is_body(self.at.file, c.span()).and_then(|k| cx.kind(k));
        if !called.is_some_and(|n| INLINE.contains(&n)) || place.is_some() {
            return;
        }
        let (mut round, mut jumps) = self.piece(|w| {
            w.in_scope(|w| {
                c.inputs.iter().for_each(|p| w.bind(p, &Local::default()));
                w.visit_expr(&c.body);
            });
        });
        round.add(jumps.remove(&Jump::Return).unwrap_or_default());
        self.go_on((round.seen_from_outside(&[]).repeated(), jumps));
    }

    /// The left side of an assignment: what it goes through is read, and what it sets isn't.
    fn assigned(&mut self, e: &Expr) {
        match e {
            Expr::Paren(p) => self.assigned(&p.expr),
            Expr::Group(g) => self.assigned(&g.expr),
            Expr::Reference(r) => self.assigned(&r.expr),
            Expr::Unary(u) => self.assigned(&u.expr),
            Expr::Field(f) => self.assigned(&f.base),
            Expr::Index(i) => {
                self.assigned(&i.expr);
                self.visit_expr(&i.index);
            }
            Expr::Path(_) => {}
            e => self.visit_expr(e),
        }
    }
}

impl<'ast> Visit<'ast> for Walker<'_, '_, '_> {
    /// Everything a body does is in one: here the rule asks whether it may go on.
    fn visit_expr(&mut self, e: &'ast Expr) {
        self.reader.cx.budget.tick();
        self.gated(attrs_of(e), |w| visit::visit_expr(w, e));
    }

    fn visit_stmt(&mut self, s: &'ast Stmt) {
        let attrs = match s {
            Stmt::Local(l) => l.attrs.as_slice(),
            Stmt::Expr(e, _) => first_attrs(e),
            Stmt::Macro(m) => &m.attrs,
            Stmt::Item(_) => &[],
        };
        self.gated(attrs, |w| visit::visit_stmt(w, s));
    }

    fn visit_field_value(&mut self, f: &'ast syn::FieldValue) {
        self.gated(&f.attrs, |w| visit::visit_field_value(w, f));
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}

    fn visit_expr_closure(&mut self, c: &'ast ExprClosure) {
        self.closure(c, None);
    }

    fn visit_block(&mut self, b: &'ast syn::Block) {
        self.in_scope(|w| visit::visit_block(w, b));
    }

    fn visit_expr_block(&mut self, b: &'ast syn::ExprBlock) {
        let Some(label) = &b.label else {
            self.visit_block(&b.block);
            return;
        };
        let id = self.loops.len();
        self.loops.push(Around { label: Some(label.name.ident.to_string()), is_loop: false });
        let (mut paths, mut jumps) = self.piece(|w| w.visit_block(&b.block));
        self.loops.pop();
        paths.add(jumps.remove(&Jump::Break(id)).unwrap_or_default());
        self.go_on((paths, jumps));
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        let Some(init) = &l.init else {
            self.bind(&l.pat, &Local::default());
            return;
        };
        if let Some((_, diverge)) = &init.diverge {
            // What the pattern binds isn't there when it doesn't fit.
            self.visit_expr(&init.expr);
            self.either(|w| w.visit_expr(diverge), |_| {});
        }
        // `let q = &mut s.queue;`: `q` is that field.
        self.bind_to(&l.pat, &init.expr, false);
    }

    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.bind_to(&l.pat, &l.expr, true);
    }

    fn visit_expr_if(&mut self, i: &'ast syn::ExprIf) {
        self.names.enter();
        self.visit_expr(&i.cond);
        self.either(
            |w| {
                w.visit_block(&i.then_branch);
                // What the condition binds is gone in the other branch.
                w.names.leave();
            },
            |w| {
                if let Some((_, other)) = &i.else_branch {
                    w.visit_expr(other);
                }
            },
        );
    }

    fn visit_expr_match(&mut self, m: &'ast syn::ExprMatch) {
        self.visit_expr(&m.expr);
        let piece = self.piece(|w| {
            // What reaches the next arm: a guard may have run.
            let mut reaches = Paths::start();
            let mut out = Paths::default();
            for a in &m.arms {
                w.uses.paths = reaches.clone();
                // A build without this arm goes on to the next.
                w.only_under(&Cfg::on(&a.attrs), |w| {
                    w.in_scope(|w| {
                        let (pat, guard) = unguarded(&a.pat);
                        w.bind_to(pat, &m.expr, true);
                        if let Some(guard) = guard {
                            w.visit_expr(guard);
                            reaches.add(w.uses.paths.clone());
                        }
                        w.visit_expr(&a.body);
                    });
                });
                out.add(std::mem::take(&mut w.uses.paths));
            }
            w.uses.paths = out;
        });
        self.go_on(piece);
    }

    fn visit_expr_for_loop(&mut self, l: &'ast syn::ExprForLoop) {
        self.visit_expr(&l.expr);
        // `for slot in &mut s.slots`: each is in that field.
        let of = Local { root: self.root(&l.expr).filter(|r| *r != Root::State), ..Local::default() };
        self.rounds(l.label.as_ref(), true, |w| w.bind(&l.pat, &of), |w| w.visit_block(&l.body));
    }

    fn visit_expr_while(&mut self, l: &'ast syn::ExprWhile) {
        self.rounds(l.label.as_ref(), true, |w| w.visit_expr(&l.cond), |w| w.visit_block(&l.body));
    }

    fn visit_expr_loop(&mut self, l: &'ast syn::ExprLoop) {
        self.rounds(l.label.as_ref(), false, |_| {}, |w| w.visit_block(&l.body));
    }

    fn visit_expr_break(&mut self, b: &'ast syn::ExprBreak) {
        if let Some(e) = &b.expr {
            self.visit_expr(e);
        }
        if let Some(id) = self.meant(b.label.as_ref()) {
            self.jump(Jump::Break(id));
        }
    }

    fn visit_expr_continue(&mut self, c: &'ast syn::ExprContinue) {
        if let Some(id) = self.meant(c.label.as_ref()) {
            self.jump(Jump::Continue(id));
        }
    }

    fn visit_expr_return(&mut self, r: &'ast syn::ExprReturn) {
        if let Some(e) = &r.expr {
            self.visit_expr(e);
        }
        self.jump(Jump::Return);
    }

    fn visit_expr_try(&mut self, t: &'ast syn::ExprTry) {
        self.visit_expr(&t.expr);
        self.either(|w| w.jump(Jump::Return), |_| {});
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(args) = self.reader.cx.index.macro_args(self.at.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
        if m.path.segments.last().is_some_and(|s| ENDS.contains(&s.ident.to_string().as_str())) {
            self.uses.paths = Paths::default();
        }
    }

    fn visit_expr_field(&mut self, f: &'ast syn::ExprField) {
        let root = self.root(&f.base).map(|r| r.within(member(&f.member)));
        self.reads(root.as_ref());
        self.look(&f.base, root.as_ref());
    }

    fn visit_expr_index(&mut self, i: &'ast syn::ExprIndex) {
        let root = self.root(&i.expr);
        self.reads(root.as_ref());
        self.look(&i.expr, root.as_ref());
        self.visit_expr(&i.index);
    }

    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        // A name that stands for a field reads it.
        let root = p.path.get_ident().and_then(|i| self.names.get(&i.to_string())).and_then(|l| l.root.clone());
        self.reads(root.as_ref());
    }

    fn visit_expr_assign(&mut self, a: &'ast syn::ExprAssign) {
        self.visit_expr(&a.right);
        self.assigned(&a.left);
        if is_variable(&a.left) {
            return;
        }
        self.change(&a.left, Site::of(self.at.file, a.left.span()));
    }

    fn visit_expr_binary(&mut self, b: &'ast syn::ExprBinary) {
        use syn::BinOp as B;
        self.visit_expr(&b.left);
        if matches!(b.op, B::And(_) | B::Or(_)) {
            // The right side may not run.
            self.either(|w| w.visit_expr(&b.right), |_| {});
            return;
        }
        self.visit_expr(&b.right);
        let assigns = matches!(
            b.op,
            B::AddAssign(_)
                | B::SubAssign(_)
                | B::MulAssign(_)
                | B::DivAssign(_)
                | B::RemAssign(_)
                | B::BitXorAssign(_)
                | B::BitAndAssign(_)
                | B::BitOrAssign(_)
                | B::ShlAssign(_)
                | B::ShrAssign(_)
        );
        if assigns && !is_variable(&b.left) {
            self.change(&b.left, Site::of(self.at.file, b.left.span()));
        }
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        let Expr::Path(p) = &*c.func else {
            visit::visit_expr_call(self, c);
            return;
        };
        let last = p.path.segments.last().map_or_else(String::new, |s| s.ident.to_string());
        let roots: Vec<Option<Root>> = c.args.iter().map(|a| self.arg(a, &last)).collect();
        let site = Site::of(self.at.file, c.func.span());
        let written = names(&p.path);
        if let Some([krate, module, name]) = self.reader.cx.index.full_path(self.at.module, &written).as_deref()
            && matches!(krate.as_str(), "std" | "core")
            && module == "mem"
            && SWAPS.contains(&name.as_str())
        {
            self.all_read(&roots);
            for (a, _) in c.args.iter().zip(&roots).filter(|(_, r)| r.is_some()) {
                self.change(a, site.clone());
            }
            return;
        }
        let callee = self.reader.cx.callee_beside(self.at, &p.path, &self.names);
        let all: Vec<&Expr> = c.args.iter().collect();
        self.call(site, callee, &all, roots, &written.join("::"));
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        let name = m.method.to_string();
        let root = self.root(&m.receiver);
        self.look(&m.receiver, root.as_ref());
        let given: Vec<Option<Root>> = m.args.iter().map(|a| self.arg(a, &name)).collect();
        let site = Site::of(self.at.file, m.method.span());
        if name == "live_only" && m.args.is_empty() {
            self.happens(Path { live: Some((When::Always, site)), ..Path::default() }, Facts::default());
            return;
        }
        if ASKS.contains(&name.as_str()) {
            let under = self.under.clone();
            self.uses.asks_under(&under);
            // Nothing is wrong on this way any more.
            self.uses.paths = Paths::default();
            return;
        }
        let all: Vec<&Expr> = std::iter::once(&*m.receiver).chain(m.args.iter()).collect();
        let written = format!(".{name}()");
        if let Some(Root::Field(f)) = &root {
            if ADDS.contains(&name.as_str()) {
                self.reads(root.as_ref());
                self.all_read(&given);
                self.changes(f.clone(), site);
                return;
            }
            if READS.contains(&name.as_str()) {
                self.reads(root.as_ref());
                self.all_read(&given);
                return;
            }
        }
        let callee = self.reader.cx.method_callee(self.type_of(&m.receiver).as_ref(), &name);
        match root {
            // A method of a field, out of sight unless it is the tree's: it reads that field, and may change it.
            Some(Root::Field(f)) if !matches!(callee, Callee::Tree(_) | Callee::PerBuild { .. } | Callee::Unsure { .. }) => {
                let why = format!("`{written}` isn't followed");
                self.may_change(f, site.clone(), why.clone());
                for root in given.into_iter().flatten() {
                    match root {
                        Root::Field(f) => self.may_change(f, site.clone(), why.clone()),
                        Root::State => self.hands_state(site.clone(), why.clone()),
                    }
                }
                if m.args.iter().any(|a| self.is_tx(a)) {
                    self.hands_tx(site, why);
                }
            }
            root => self.call(site, callee, &all, std::iter::once(root).chain(given).collect(), &written),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{check_text, with_context};
    use super::{Code, Polls, Reader};
    use crate::places::Kind;

    const SPEC: &str = "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }).run() }\n";

    fn found(text: &str) -> (Vec<String>, Vec<String>) {
        let (report, _) = check_text(&format!("{text}{SPEC}"));
        let findings = report
            .findings
            .iter()
            .filter(|f| f.rule == super::RULE)
            .map(|f| format!("{}:{} {}", f.site.line, f.site.column, f.message))
            .collect();
        let not_read = report
            .not_read
            .iter()
            .filter(|n| n.rule == super::RULE)
            .map(|n| format!("{}:{} {}", n.site.line, n.site.column, n.why))
            .collect();
        (findings, not_read)
    }

    /// simee#41's shape, in a live-only handler: the work is queued, and `poll` would do it.
    #[test]
    fn work_queued_by_a_live_only_handler_is_found() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row().on_hover_change(|s: &mut S, inside: bool, tx: &mut Tx| { tx.live_only(); s.actions.push(Action::Prefetch); }) }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { for a in s.actions.drain(..) { run(a); } true }\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(
            findings[0].starts_with("1:85 this handler calls `live_only` and changes `actions` (a.rs:1:108), which `poll` reads"),
            "{findings:#?}"
        );
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    /// Through the tree's own functions, as simee's `queue(s, tx, action)` did, and through a method of the state.
    #[test]
    fn a_helper_does_not_hide_it() {
        let (findings, _) = found(concat!(
            "fn view() -> El { row().on_magnify(|s: &mut S, e, tx: &mut Tx| { tx.live_only(); queue(s, Action::Zoom); }).on_key(S::key) }\n",
            "fn queue(s: &mut S, a: Action) { s.actions.push(a); }\n",
            "impl S { fn key(&mut self, k: Key, tx: &mut Tx) -> bool { tx.live_only(); self.pend(); true } fn pend(&mut self) { self.dirty = true; } }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { step(s) }\n",
            "fn step(s: &mut S) -> bool { s.dirty || !s.actions.is_empty() }\n",
        ));
        assert_eq!(findings.len(), 2, "{findings:#?}");
        assert!(findings[0].contains("changes `actions` (a.rs:1:82)"), "{findings:#?}");
        assert!(findings[1].contains("changes `dirty` (a.rs:3:80)"), "{findings:#?}");
    }

    /// However many calls may be any of the same methods, those are asked once.
    #[test]
    fn the_methods_a_call_may_be_are_asked_once_for_all_calls() {
        let mut text = String::from("fn view() -> El { row().on_press(|s: &mut S, tx: &mut Tx| { go(s); }) }\nfn go(s: &mut S) { ");
        (0..20).for_each(|i| text.push_str(&format!("c{i}(s); ")));
        text.push_str("}\n");
        (0..20).for_each(|i| text.push_str(&format!("fn c{i}(s: &mut S) {{ let x = make(); x.step(s); x.step(s); }}\n")));
        (0..5).for_each(|i| text.push_str(&format!("struct T{i};\nimpl T{i} {{ fn step(&self, s: &mut S) {{ s.dirty = true; }} }}\n")));
        with_context(&text, |cx| {
            let polls = Polls::default();
            let mut reader = Reader::new(cx, Some(&polls));
            let handler = cx.places.found.iter().position(|p| p.kind == Kind::Handler).expect("a handler");
            reader.place(handler).expect("its code");
            assert_eq!(reader.one_of.len(), 1);
            let steps: Vec<_> = (reader.callers.iter())
                .filter(|((code, _), _)| matches!(code, Code::Function(f) if cx.tree.functions[*f].name == "step"))
                .collect();
            assert_eq!(steps.len(), 5);
            for (_, callers) in steps {
                assert!(callers.len() == 1 && callers.iter().all(|(code, _)| matches!(code, Code::OneOf(_))), "{callers:?}");
            }
        });
    }

    /// A method that may call itself through a name that can't be told, and what the other one of that name does.
    #[test]
    fn methods_that_may_call_each_other_are_followed() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row().on_press(|s: &mut S, tx: &mut Tx| { tx.live_only(); let x = make(); x.step(s); }) }\n",
            "struct A;\nimpl A { fn step(&self, s: &mut S) { let y = make(); y.step(s); } }\n",
            "struct B;\nimpl B { fn step(&self, s: &mut S) { if s.more { let y = make(); y.step(s); } s.dirty = true; } }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.dirty }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
        assert!(not_read[0].contains("may change `dirty` at a.rs:1:"), "{not_read:#?}");
    }

    /// `go` is read while the methods it may call are still being asked, and then called by a handler itself: what the
    /// second method does is known by then.
    #[test]
    fn a_function_read_while_its_methods_are_asked_knows_all_of_them() {
        let (findings, not_read) = found(concat!(
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.dirty }\n",
            "fn view() -> El {\n",
            "row().on_press(|s: &mut S, tx: &mut Tx| { let x = make(); x.step(s, tx); });\n",
            "row().on_press(|s: &mut S, tx: &mut Tx| { tx.live_only(); go(s, tx); })\n",
            "}\n",
            "fn go(s: &mut S, tx: &mut Tx) { s.dirty = true; let y = make(); y.step(s, tx); }\n",
            "struct A;\nimpl A { fn step(&self, s: &mut S, tx: &mut Tx) { if s.more { go(s, tx); } } }\n",
            "struct B;\nimpl B { fn step(&self, s: &mut S, tx: &mut Tx) { tx.request_poll(); } }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert!(not_read.iter().any(|n| n.contains("a.rs:4:") && n.contains("may ask for a poll")), "{not_read:#?}");
    }

    /// Rune's own example of `request_poll`, a handler that isn't live-only, and one that changes only what `poll` doesn't read.
    #[test]
    fn a_handler_that_asks_or_is_not_live_only_is_not_a_finding() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row()\n",
            "    .on_hover_change(|s: &mut S, inside, tx: &mut Tx| { tx.live_only(); if inside { s.dirty_query = true; tx.request_poll(); } })\n",
            "    .on_press(|s: &mut S| s.dirty_query = true)\n",
            "    .on_scroll(|s: &mut S, e, tx: &mut Tx| { s.offset += 1.0; tx.live_only(); })\n",
            "    .on_key(|s: &mut S, k, tx: &mut Tx| { tx.live_only(); queue_and_ask(s, tx); })\n",
            "}\n",
            "fn queue_and_ask(s: &mut S, tx: &mut Tx) { s.dirty_query = true; tx.wake_after(Duration::ZERO); }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { std::mem::take(&mut s.dirty_query) }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    /// A poll hook out of sight, a method of a field out of sight: said, not guessed.
    #[test]
    fn what_cannot_be_followed_is_said() {
        let (report, _) = check_text(concat!(
            "fn view() -> El { row().on_scroll(|s: &mut S, e, tx: &mut Tx| { tx.live_only(); s.camera.zoom_about(e.x, e.y, 2.0); }) }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.camera.settle(now) }\n",
            "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }).run() }\n",
        ));
        let not_read: Vec<String> = report.not_read.iter().filter(|n| n.rule == super::RULE).map(|n| n.why.clone()).collect();
        assert_eq!(
            not_read,
            ["this live-only handler may change `camera` at a.rs:1:90, which `poll` reads: `.zoom_about()` isn't followed"]
        );
        let (report, _) = check_text(concat!(
            "fn view() -> El { row().on_scroll(|s: &mut S, e, tx: &mut Tx| { tx.live_only(); s.queue.push(1); }) }\n",
            "fn main() { App::new(AppSpec { poll: Some(other::poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }).run() }\n",
        ));
        assert!(report.findings.is_empty(), "{:?}", report.findings);
        let not_read: Vec<String> = report.not_read.iter().filter(|n| n.rule == super::RULE).map(|n| n.why.clone()).collect();
        assert_eq!(not_read.len(), 1, "{not_read:?}");
        assert!(not_read[0].contains("the poll hook `other::poll` at a.rs:2:43 is out of sight"), "{not_read:?}");
    }

    #[test]
    fn a_mark_silences_it() {
        let (findings, _) = found(concat!(
            "fn view() -> El { row().on_scroll(|s: &mut S, e, tx: &mut Tx| {\n",
            "    tx.live_only(); // render-ok(live-only-queues-work): `poll` asks for a wake every 300 ms and picks it up then\n",
            "    s.actions.push(1);\n",
            "}) }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { !s.actions.is_empty() }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
    }

    /// Each handler's body, with what it gives: findings, and sites not read.
    fn each(cases: &[(&str, usize, usize)]) {
        for (body, findings_, not_read_) in cases {
            let (findings, not_read) = found(&format!(
                "fn view() -> El {{ row().on_key(|s: &mut S, k: K, tx: &mut Tx| {{ {body} }}) }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ s.query.is_empty() }}\n\
                 fn update(s: &mut S, k: K) -> bool {{ if k.same {{ return false; }} s.query = k.text; true }}\n\
                 fn quiet(s: &mut S, tx: &mut Tx) {{ tx.live_only(); s.query = 1; }}\n"
            ));
            assert_eq!((findings.len(), not_read.len()), (*findings_, *not_read_), "{body}: {findings:#?} {not_read:#?}");
        }
    }

    /// A change on one way and `live_only` on another: Rune polls after the change.
    #[test]
    fn different_ways_through_a_handler_are_told_apart() {
        each(&[
            ("if k.same { tx.live_only(); return; } s.query = k.text;", 0, 0),
            ("if k.up { s.query = 1; } else { tx.live_only(); }", 0, 0),
            ("match k { K::Up => s.query = 1, K::Down => { tx.live_only(); } _ => {} }", 0, 0),
            ("let Some(t) = k.text else { tx.live_only(); return; }; s.query = t;", 0, 0),
            ("for r in k.rows { if r.same { tx.live_only(); break; } else { s.query = 1; break; } }", 0, 0),
            ("'a: { if k.up { tx.live_only(); break 'a; } s.query = 1; }", 0, 0),
            ("if k.up { tx.live_only(); panic!(); } s.query = 1;", 0, 0),
        ]);
    }

    #[test]
    fn a_change_and_live_only_on_one_way_are_found() {
        each(&[
            ("tx.live_only(); if k.up { s.query = 1; }", 1, 0),
            ("if k.up { s.query = 1; } tx.live_only();", 1, 0),
            ("if k.up { return; } s.query = 1; tx.live_only();", 1, 0),
            ("if k.up { tx.live_only(); s.query = 1; } else { s.query = 2; }", 1, 0),
            ("match k { K::Up => { tx.live_only(); s.query = 1; } _ => tx.live_only() }", 1, 0),
            ("tx.live_only(); for r in k.rows { s.query = r; }", 1, 0),
            ("tx.live_only(); loop { if k.up { s.query = 1; break; } }", 1, 0),
            ("tx.live_only(); k.text.map(|t| s.query = t);", 1, 0),
            ("quiet(s, tx);", 1, 0),
            ("tx.live_only(); update(s, k);", 1, 0),
            // Two of them, each wrong.
            ("if k.up { tx.live_only(); s.query = 1; } else { tx.live_only(); s.query = 2; }", 2, 0),
        ]);
    }

    /// Two conditions may rule each other out, and a poll asked for under one may cover the change: said, not guessed.
    #[test]
    fn conditions_that_cannot_be_tied_are_said() {
        each(&[
            ("let new = update(s, k); if !new { tx.live_only(); }", 0, 1),
            ("if update(s, k) { return; } tx.live_only();", 0, 1),
            ("update(s, k)?; tx.live_only();", 0, 1),
            ("if k.up { s.query = 1; } if !k.up { tx.live_only(); }", 0, 1),
            ("tx.live_only(); let new = update(s, k); if new { tx.request_poll(); }", 0, 1),
            ("tx.live_only(); if k.up { s.query = 1; tx.request_poll(); }", 0, 0),
        ]);
    }

    #[test]
    fn a_name_bound_again_is_another() {
        each(&[
            ("tx.live_only(); let mut s = Row { query: 0 }; s.query = 2;", 0, 0),
            ("tx.live_only(); { let mut s = Row { query: 0 }; } s.query = 2;", 1, 0),
            ("tx.live_only(); k.rows.iter().for_each(|s| s.query = 2);", 0, 0),
            ("tx.live_only(); let s = &mut *s; s.query = 2;", 1, 0),
        ]);
    }

    /// Patterns take the state or a field apart; `std::mem` puts another value in one.
    #[test]
    fn changes_through_patterns_are_found() {
        each(&[
            ("tx.live_only(); if let Some(q) = &mut s.query { q.push(1); }", 1, 0),
            ("tx.live_only(); match &mut s.query { Some(q) if k.up => q.push(1), _ => {} }", 1, 0),
            ("tx.live_only(); let State { query, .. } = s; query.push(1);", 1, 0),
            // `poll` reads `query`, and this is somewhere in it.
            ("tx.live_only(); let State { query: Query { text }, .. } = s; *text = 1;", 0, 1),
            ("tx.live_only(); let State { query: q @ Query { .. }, .. } = s; *q = 1;", 1, 0),
            ("tx.live_only(); let State { other, .. } = s; other.push(1);", 0, 0),
            ("tx.live_only(); let (q, o) = (&mut s.query, &mut s.other); q.push(1);", 1, 0),
            ("tx.live_only(); std::mem::swap(&mut s.query, &mut other);", 1, 0),
            ("tx.live_only(); *s = S::default();", 1, 0),
        ]);
    }

    /// What `poll` takes apart it reads; what it only sets it doesn't.
    #[test]
    fn what_poll_reads_is_what_it_looks_at() {
        for (poll, findings_) in [
            ("let State { actions, .. } = s; !actions.is_empty()", 1),
            ("let State { actions, .. } = s; true", 0),
            ("matches(s)", 1),
            ("s.actions = Vec::new(); false", 0),
            ("s.actions[s.at] = 1; false", 0),
            ("s.other[s.actions] = 1; false", 1),
            ("s.actions += 1; false", 1),
        ] {
            let (findings, not_read) = found(&format!(
                "fn view() -> El {{ row().on_key(|s: &mut S, tx: &mut Tx| {{ tx.live_only(); s.actions.push(1); }}) }}\n\
                 fn matches(State {{ actions, .. }}: &State) -> bool {{ actions.len() > 0 }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ {poll} }}\n"
            ));
            assert_eq!((findings.len(), not_read.len()), (findings_, 0), "{poll}: {findings:#?} {not_read:#?}");
        }
    }

    /// 12 to the 40th ways lead to the change, through more functions than were once followed, and one of them calls the
    /// first again.
    #[test]
    fn many_ways_to_one_change_are_read_once() {
        let mut text = String::from("fn view() -> El { row().on_key(|s: &mut S, tx: &mut Tx| { tx.live_only(); f0(s); }) }\n");
        for i in 0..40 {
            text.push_str(&format!("fn f{i}(s: &mut S) {{ {} }}\n", format!("f{}(s);", i + 1).repeat(12)));
        }
        text.push_str("fn f40(s: &mut S) { if s.n > 0 { f0(s); } s.query = 1; }\n");
        text.push_str("fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.query == 1 }\n");
        let (findings, not_read) = found(&text);
        assert_eq!((findings.len(), not_read.len()), (1, 0), "{findings:#?} {not_read:#?}");
    }

    /// Loops in loops and branches after branches: each piece of code is read once.
    #[test]
    fn nested_loops_and_branches_are_read_once() {
        let loops = "for a in b { if a { continue; } ".repeat(40) + "s.query = 1;" + &"}".repeat(40);
        let branches = "if a { s.query = 1; } else if b { return; }".repeat(300);
        let calls = "if a { tx.live_only(); }".repeat(600);
        each(&[(&format!("tx.live_only(); {loops}"), 1, 0), (&format!("tx.live_only(); {branches}"), 1, 0)]);
        let (findings, not_read) = found(&format!(
            "fn view() -> El {{ row().on_key(|s: &mut S, tx: &mut Tx| {{ s.query = 1; {calls} }}) }}\n\
             fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ s.query == 1 }}\n"
        ));
        assert!(!findings.is_empty(), "{not_read:#?}");
    }

    /// One of several functions of a name is live-only: said.
    #[test]
    fn a_function_that_may_be_live_only_is_said() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row().on_key(|s: &mut S, tx: &mut Tx| { quiet(tx); s.query = 1; }) }\n",
            "mod a { pub fn quiet(tx: &mut Tx) { tx.live_only(); } }\nmod b { pub fn quiet(tx: &mut Tx) {} }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.query == 1 }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
        assert!(not_read[0].contains("may be live-only: `quiet` isn't followed"), "{not_read:#?}");
    }

    /// What `poll` reads is found through any number of calls, round a cycle too. Below a call that may be one of several
    /// it may be read, unless another way leads there for sure.
    #[test]
    fn what_poll_reads_far_below_is_found() {
        for (first, finding) in [("f0(s);", true), ("x.m(s);", false), ("x.m(s); f0(s);", true), ("f0(s); x.m(s);", true)] {
            let mut text = format!(
                "fn view() -> El {{ row().on_key(|s: &mut S, tx: &mut Tx| {{ tx.live_only(); s.query = 1; }}) }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ let x = make(); {first} true }}\n\
                 struct A; impl A {{ fn m(&self, s: &mut S) {{ f0(s); }} }}\nstruct B; impl B {{ fn m(&self, s: &mut S) {{}} }}\n"
            );
            for i in 0..100 {
                text.push_str(&format!("fn f{i}(s: &mut S) {{ if s.n{i} {{ f{}(s); }} }}\n", i + 1));
            }
            text.push_str("fn f100(s: &mut S) { if s.query == 1 { f0(s); } }\n");
            let (findings, not_read) = found(&text);
            assert_eq!((findings.len(), not_read.len()), if finding { (1, 0) } else { (0, 1) }, "{first}: {findings:#?} {not_read:#?}");
            assert!(finding || not_read[0].contains("which a function `poll` may call reads"), "{first}: {not_read:#?}");
        }
    }

    /// A function taken for itself, or that calls itself on every way, doesn't hide what follows; one of the type `!` ends
    /// the way.
    #[test]
    fn a_function_that_seems_never_to_return_hides_nothing() {
        for (body, findings_) in [("fn draw(s: &mut S) { ui::draw(s); }", 1), ("fn draw(s: &mut S) -> ! { fail() }", 0)] {
            let end = if findings_ == 0 { "panic!()" } else { "" };
            let (findings, not_read) = found(&format!(
                "fn view() -> El {{ row().on_key(|s: &mut S, tx: &mut Tx| {{ tx.live_only(); draw(s); s.query = 1; }}) }}\n{}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ s.query == 1 }}\n",
                body.replace("fail()", end)
            ));
            assert_eq!((findings.len(), not_read.len()), (findings_, 0), "{body}: {findings:#?} {not_read:#?}");
        }
    }

    /// One function called with its parameters in ever other places: read in some ways, and then said.
    #[test]
    fn a_function_called_in_too_many_ways_is_said() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row().on_key(|s: &mut S, tx: &mut Tx| { tx.live_only(); f(&mut s.a, &mut s.b, &mut s.c, &mut s.d, &mut s.e); }) }\n",
            "fn f(a: &mut u8, b: &mut u8, c: &mut u8, d: &mut u8, e: &mut u8) { if g() { f(b, a, c, d, e); } if g() { f(b, c, d, e, a); } }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.a == 1 }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
        assert!(not_read[0].contains("it is called in more ways than are followed"), "{not_read:#?}");
    }

    /// A handler that hands its `Tx` to code out of sight may ask for a poll there: said.
    #[test]
    fn a_tx_handed_on_is_said() {
        let (findings, not_read) = found(concat!(
            "use other::done;\n",
            "fn view() -> El { row().on_key(|s: &mut S, tx: &mut Tx| { tx.live_only(); s.query = 1; done(tx); }) }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.query == 1 }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
        assert!(not_read[0].contains("hands its `Tx` on at a.rs:2:88, which may ask for a poll: `done` is out of sight"), "{not_read:#?}");
    }

    /// A loop may run no round, and may run another after one.
    #[test]
    fn a_loop_runs_any_number_of_times() {
        each(&[
            ("for r in k.rows { tx.live_only(); } if k.up { s.query = 1; }", 0, 1),
            ("for r in k.rows { if r.up { s.query = 1; continue; } tx.live_only(); }", 0, 1),
            ("for r in k.rows { tx.request_poll(); } tx.live_only(); s.query = 1;", 0, 1),
        ]);
    }

    /// Two fields of one struct in the state are two fields.
    #[test]
    fn a_field_in_a_field_is_told_apart() {
        for (change, poll, findings_, not_read_) in [
            ("s.scene.hovering = true", "s.scene.follow == 1", 0, 0),
            ("s.scene.view.over = true", "s.scene.view.at == 1", 0, 0),
            ("s.scene.follow = 1", "s.scene.follow == 1", 1, 0),
            ("s.scene = Scene::default()", "s.scene.follow == 1", 1, 0),
            ("s.scene.hover(1)", "s.scene.follow == 1", 0, 0),
            ("s.scene.track(1)", "s.scene.follow == 1", 1, 0),
            ("s.scene.hovering = true", "s.scene.following()", 0, 0),
            ("s.scene.hovering = true", "let c = &s.scene; c.follow == 1", 0, 0),
            ("s.scene.follow = 1", "let Scene { follow, .. } = &s.scene; *follow == 1", 1, 0),
            ("let Scene { hovering, .. } = &mut s.scene; *hovering = true", "s.scene.follow == 1", 0, 0),
            ("s.rows[k.at].open = true", "s.rows[0].size == 1", 0, 0),
            ("for r in &mut s.rows { r.open = true; }", "s.rows[0].open", 1, 0),
            // `poll` looks at all of it, and at which field can't be seen.
            ("s.scene.hovering = true", "s.scene != old()", 0, 1),
            ("s.scene.hovering = true", "other::look(&s.scene)", 0, 1),
            ("s.pair = (1, 2)", "let (a, _) = &s.pair; *a == 1", 1, 0),
        ] {
            let (findings, not_read) = found(&format!(
                "fn view() -> El {{ row().on_key(|s: &mut S, k: K, tx: &mut Tx| {{ tx.live_only(); {change}; }}) }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ {poll} }}\n\
                 struct S {{ scene: Scene }}\nstruct Scene {{ hovering: bool, follow: u8 }}\n\
                 impl Scene {{ fn hover(&mut self, n: u8) {{ self.hovering = true; }} fn track(&mut self, n: u8) {{ self.follow = n; }}\n\
                 fn following(&self) -> bool {{ self.follow == 1 }} }}\n"
            ));
            assert_eq!((findings.len(), not_read.len()), (findings_, not_read_), "{change} / {poll}: {findings:#?} {not_read:#?}");
        }
    }

    /// A field's value kept in a variable, or given to a function, is another: setting that leaves the state alone.
    #[test]
    fn a_copy_of_a_field_is_not_the_field() {
        each(&[
            ("tx.live_only(); let mut n = s.query; n += 1; n = 2;", 0, 0),
            ("tx.live_only(); let mut c = s.query; c.x = 1;", 0, 0),
            ("tx.live_only(); let mut c: Cursor = s.query; c.x = 1;", 0, 0),
            ("tx.live_only(); let n = &mut s.query; *n += 1;", 1, 0),
            ("tx.live_only(); s.other = s.query;", 0, 0),
        ]);
    }

    /// A state that holds itself: the path to a field ends somewhere, and there it is said.
    #[test]
    fn a_state_in_itself_is_said() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row().on_key(|s: &mut S, tx: &mut Tx| { tx.live_only(); open(&mut s.root); }) }\n",
            "fn open(n: &mut Node) { if n.leaf { n.open = true; } else { open(&mut n.next); } }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.root.next.next.next.next.next.next.next.next.next.next.size == 1 }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
    }

    /// Each window's `poll` reads its own state.
    #[test]
    fn a_field_of_another_state_is_another_field() {
        let two = |handler: &str, prefs: &str, more: &str| {
            let (report, _) = check_text(&format!(
                "struct State {{ hovered: u8 }}\nstruct Prefs {{ hovered: u8, saved: u8 }}\n{more}\n\
                 fn view() -> El {{ row().on_key(|{handler}| {{ tx.live_only(); s.hovered = 1; }}) }}\n\
                 fn poll(s: &mut State, now: f64, tx: &mut Tx) -> bool {{ s.hovered == 1 }}\n\
                 fn prefs(s: &mut {prefs}, now: f64, tx: &mut Tx) -> bool {{ s.saved == 1 }}\n\
                 fn a() -> A {{ AppSpec {{ poll: Some(poll), ..base() }} }}\nfn b() -> B {{ AppSpec {{ poll: Some(prefs), ..base() }} }}\n"
            ));
            (report.findings.len(), report.not_read.iter().filter(|n| n.rule == super::RULE).count())
        };
        assert_eq!(two("s: &mut Prefs, tx: &mut Tx", "Prefs", ""), (0, 0));
        assert_eq!(two("s: &mut State, tx: &mut Tx", "Prefs", ""), (1, 0));
        assert_eq!(two("s: &mut Main, tx: &mut Tx", "Prefs", "type Main = State;"), (1, 0));
        assert_eq!(two("s: &mut other::State, tx: &mut Tx", "Prefs", ""), (0, 0));
        // Not written, and there are two it may be; or a type that can't be found.
        assert_eq!(two("s, tx: &mut Tx", "Prefs", ""), (0, 1));
        assert_eq!(two("s: &mut Gone, tx: &mut Tx", "Prefs", ""), (0, 1));
        // One state: it is that one.
        assert_eq!(two("s, tx: &mut Tx", "State", ""), (1, 0));
    }

    #[test]
    fn another_crates_function_is_not_the_trees() {
        let (findings, not_read) = found(concat!(
            "use other::note;\n",
            "fn view() -> El { row().on_key(|s: &mut S, tx: &mut Tx| { tx.live_only(); note(s); }) }\n",
            "mod x { fn note(s: &mut Other) { s.query = 1; } }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.query == 1 }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
        assert!(not_read[0].contains("hands its state on at a.rs:2:75, where it may queue work: `note` is out of sight"), "{not_read:#?}");
    }

    /// Functions written once for each build are followed: what one does and what the other does never meet.
    #[test]
    fn a_function_written_once_for_each_build_is_followed() {
        const POLL: &str = "struct S { q: u8 }\nfn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.q > 0 }\n";
        let under = |handler: &str, twins: &str| {
            let (report, _) = check_text(&format!(
                "fn view(s: &S) -> El {{ row().on_press(|s: &mut S, tx: &mut Tx| {{ {handler} }}) }}\n{twins}{POLL}{SPEC}"
            ));
            let cfg = |f: &super::super::Finding| f.under.as_ref().map_or_else(|| "all".to_string(), ToString::to_string);
            (report.findings.iter().map(cfg).collect::<Vec<_>>(), report.not_read.len())
        };
        let twin = |a: &str, b: &str| {
            format!("#[cfg(d)] fn t(s: &mut S, tx: &mut Tx) {{ {a} }}\n#[cfg(not(d))] fn t(s: &mut S, tx: &mut Tx) {{ {b} }}\n")
        };
        let of = |found: &[&str], not_read| (found.iter().map(ToString::to_string).collect::<Vec<_>>(), not_read);
        assert_eq!(under("tx.live_only(); t(s, tx);", &twin("s.q = 1;", "")), of(&["d"], 0));
        assert_eq!(under("tx.live_only(); s.q = 1; t(s, tx);", &twin("", "")), of(&["all"], 0));
        assert_eq!(under("tx.live_only(); t(s, tx);", &twin("s.q = 1;", "s.q = 2;")), of(&["all"], 0));
        assert_eq!(under("tx.live_only(); t(s, tx);", &twin("", "")), of(&[], 0));
        // One build is live-only, the other changes the state.
        let other = twin("tx.live_only();", "") + &twin("", "s.q = 1;").replace("fn t(", "fn u(");
        assert_eq!(under("t(s, tx); u(s, tx);", &other), of(&[], 0));
        // One build asks for a poll, always or under a condition: that covers nothing in the other.
        assert_eq!(under("tx.live_only(); s.q = 1; t(s, tx);", &twin("tx.request_poll();", "")), of(&["not(d)"], 0));
        assert_eq!(under("tx.live_only(); s.q = 1; t(s, tx);", &twin("if s.q > 0 { tx.request_poll(); }", "")), of(&["not(d)"], 0));
        assert_eq!(under("tx.live_only(); s.q = 1; t(s, tx);", &twin("tx.request_poll();", "tx.request_poll();")), of(&[], 0));
        // Both ask only under a condition, or the handler does itself: whether that covers the change can't be told.
        let sometimes = "if s.q > 0 { tx.request_poll(); }";
        assert_eq!(under("tx.live_only(); s.q = 1; t(s, tx);", &twin(sometimes, sometimes)), of(&[], 1));
        assert_eq!(under(&format!("tx.live_only(); s.q = 1; {sometimes} t(s, tx);"), &twin("tx.request_poll();", "")), of(&[], 1));
    }

    /// Code under a `#[cfg(..)]` happens in its builds alone: what never meets in one build is no finding, and a finding
    /// names the builds it is in.
    #[test]
    fn what_a_call_stands_under_is_kept() {
        let under = |handler: &str, more: &str| {
            let (report, _) = check_text(&format!(
                "struct S {{ q: u8 }}\nfn view(s: &S) -> El {{ row().on_press({handler}) }}\n{more}\n\
                 fn set(s: &mut S) {{ s.q = 1; }}\n\
                 #[cfg(d)] fn t(s: &mut S) {{ s.q = 1; }}\n#[cfg(not(d))] fn t(s: &mut S) {{}}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ s.q > 0 }}\n{SPEC}"
            ));
            let cfg = |f: &super::super::Finding| f.under.as_ref().map_or_else(|| "all".to_string(), ToString::to_string);
            (report.findings.iter().map(cfg).collect::<Vec<_>>().join(";"), report.not_read.len())
        };
        for (body, found, not_read) in [
            // One version is left, and `live_only` is in the other build.
            ("#[cfg(d)] t(s); #[cfg(not(d))] tx.live_only();", "", 0),
            ("#[cfg(d)] set(s); #[cfg(not(d))] tx.live_only();", "", 0),
            ("#[cfg(d)] s.q = 1; #[cfg(not(d))] tx.live_only();", "", 0),
            ("#[cfg(d)] { t(s); } #[cfg(not(d))] { tx.live_only(); }", "", 0),
            ("#[cfg(not(d))] t(s); tx.live_only();", "", 0),
            // One build has both.
            ("#[cfg(d)] t(s); tx.live_only();", "d", 0),
            ("#[cfg(e)] t(s); tx.live_only();", "all(e, d)", 0),
            ("#[cfg(d)] s.q = 1; #[cfg(d)] tx.live_only();", "d", 0),
            ("if s.q > 0 { #[cfg(d)] set(s); tx.live_only(); }", "d", 0),
            // What only one build does takes nothing from the other.
            ("#[cfg(d)] t(s); tx.live_only(); s.q = 1;", "all", 0),
            ("tx.live_only(); s.q = 1; #[cfg(d)] tx.request_poll();", "not(d)", 0),
            ("tx.live_only(); #[cfg(d)] return; s.q = 1;", "not(d)", 0),
            ("tx.live_only(); match s.q { #[cfg(d)] 0 => set(s), _ => {} }", "d", 0),
            ("tx.live_only(); run(#[cfg(d)] set(s));", "d", 0),
            // Only tests compile it: read as any other, as elsewhere.
            ("#[cfg(test)] s.q = 1; tx.live_only();", "all", 0),
        ] {
            assert_eq!(under(&format!("|s: &mut S, tx: &mut Tx| {{ {body} }}"), ""), (found.to_string(), not_read), "{body}");
        }
        // Each does it always, in the builds that have it: no condition is between them.
        let two = "fn a(tx: &mut Tx) { #[cfg(d)] tx.live_only(); }\nfn b(s: &mut S) { #[cfg(d)] s.q = 1; }";
        assert_eq!(under("|s: &mut S, tx: &mut Tx| { a(tx); b(s); }", two), ("d".to_string(), 0));
        // The handler itself is written once for each build.
        let press = |a: &str, b: &str| {
            let twin = |cfg: &str, body: &str| format!("#[cfg({cfg})] fn press(s: &mut S, tx: &mut Tx) {{ {body} }}\n");
            under("press", &(twin("d", a) + &twin("not(d)", b)))
        };
        assert_eq!(press("tx.live_only(); s.q = 1;", ""), ("d".to_string(), 0));
        assert_eq!(press("", "tx.live_only(); t(s); set(s);"), ("not(d)".to_string(), 0));
        assert_eq!(press("tx.live_only();", "s.q = 1;"), (String::new(), 0));
        // What only builds without the handler do is no mistake of it, wherever its `cfg` is written.
        let wake = "fn wake(tx: &mut Tx) { #[cfg(d)] tx.request_poll(); }\nfn unset(s: &mut S) { #[cfg(not(d))] s.q = 1; }\n";
        let quiet = "tx.live_only(); s.q = 1; wake(tx);";
        for (body, in_d, in_not_d) in [(quiet, "", "not(d)"), ("tx.live_only(); unset(s);", "", "not(d)")] {
            let press = format!("fn press(s: &mut S, tx: &mut Tx) {{ {body} }}");
            for (cfg, found) in [("d", in_d), ("not(d)", in_not_d)] {
                assert_eq!(under("press", &format!("{wake}#[cfg({cfg})] {press}")), (found.to_string(), 0), "{cfg}: {body}");
                let module = format!("{wake}#[cfg({cfg})] mod m {{ use super::*; pub {press} }}");
                assert_eq!(under("m::press", &module), (found.to_string(), 0), "{cfg}: {body}");
                let view = format!("{wake}#[cfg({cfg})] fn other() -> El {{ row().on_press(|s: &mut S, tx: &mut Tx| {{ {body} }}) }}");
                assert_eq!(under("|s: &mut S, tx: &mut Tx| {}", &view), (found.to_string(), 0), "{cfg}: {body}");
            }
        }
        // The handler's builds ask only under a condition: whether that covers the change can't be told.
        let sometimes = "fn wake(s: &S, tx: &mut Tx) { #[cfg(d)] if s.q > 0 { tx.request_poll(); } }\n";
        let press = "#[cfg(d)] fn press(s: &mut S, tx: &mut Tx) { tx.live_only(); s.q = 1; wake(s, tx); }";
        assert_eq!(under("press", &format!("{sometimes}{press}")), (String::new(), 1));
    }

    /// The work has an end, and each build its answer, also with a name of its own for each of many statements, round a
    /// cycle of calls and below and above the number of names that are told apart.
    #[test]
    fn many_cfgs_round_a_cycle_have_an_end() {
        for n in [3, 12, 16, 17, 40] {
            let each: Vec<String> = (0..n).map(|i| format!("#[cfg(feature = \"f{i}\")] {{ s.q = {i}; g(s, tx); }}")).collect();
            let each = each.join("\n");
            let (findings, _) = found(&format!(
                "struct S {{ q: u8 }}\nfn view(s: &S) -> El {{ row().on_press(|s: &mut S, tx: &mut Tx| {{ tx.live_only(); f(s, tx); }}) }}\n\
                 fn f(s: &mut S, tx: &mut Tx) {{ {each} }}\nfn g(s: &mut S, tx: &mut Tx) {{ if s.q > 9 {{ f(s, tx); }} }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ s.q > 0 }}\n"
            ));
            assert_eq!(findings.len(), 1, "{n}: {findings:#?}");
        }
    }

    /// Such a method called on a field of the state is followed too, from a handler and from `poll`.
    #[test]
    fn a_method_of_a_field_written_once_for_each_build_is_followed() {
        let of = |handler: &str, poll: &str, a: &str, b: &str| {
            let (report, _) = check_text(&format!(
                "struct Log {{ n: u8 }}\nstruct S {{ log: Log }}\n\
                 impl Log {{\n#[cfg(d)] fn frame(&mut self) {{ {a} }}\n#[cfg(not(d))] fn frame(&mut self) {{ {b} }}\n}}\n\
                 fn view(s: &S) -> El {{ row().on_press(|s: &mut S, tx: &mut Tx| {{ tx.live_only(); {handler} }}) }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ {poll} }}\n{SPEC}"
            ));
            let cfg = |f: &super::super::Finding| f.under.as_ref().map_or_else(|| "all".to_string(), ToString::to_string);
            let not_read: Vec<_> = report.not_read.iter().map(|n| n.why.clone()).collect();
            (report.findings.iter().map(cfg).collect::<Vec<_>>().join(";"), not_read)
        };
        let none = Vec::<String>::new();
        // The handler calls it.
        assert_eq!(of("s.log.frame();", "s.log.n > 0", "", ""), (String::new(), none.clone()));
        assert_eq!(of("s.log.frame();", "s.log.n > 0", "self.n = 1;", ""), ("d".to_string(), none.clone()));
        assert_eq!(of("s.log.frame();", "s.log.n > 0", "self.n = 1;", "self.n = 2;"), ("all".to_string(), none.clone()));
        // `poll` calls it.
        let set = "s.log = Log::default();";
        assert_eq!(of(set, "s.log.frame(); false", "", ""), (String::new(), none.clone()));
        assert_eq!(of(set, "s.log.frame(); false", "run(self.n);", "stop(self.n);"), ("all".to_string(), none));
        let (findings, not_read) = of(set, "s.log.frame(); false", "run(self.n);", "");
        assert_eq!((findings.as_str(), not_read.len()), ("", 1), "{not_read:#?}");
        assert!(not_read[0].contains("which a function `poll` may call reads"), "{not_read:#?}");
    }

    /// What `poll` reads in a function written once for each build: sure when each reads it, and named when only one does.
    #[test]
    fn what_poll_reads_in_one_build_is_said() {
        let of = |a: &str, b: &str| {
            let (findings, not_read) = found(&format!(
                "struct S {{ q: u8 }}\nfn view(s: &S) -> El {{ row().on_press(|s: &mut S, tx: &mut Tx| {{ tx.live_only(); s.q = 1; }}) }}\n\
                 fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool {{ t(s) }}\n\
                 #[cfg(d)] fn t(s: &S) -> bool {{ {a} }}\n#[cfg(not(d))] fn t(s: &S) -> bool {{ {b} }}\n\
                 fn below(s: &S) -> bool {{ s.q > 2 }}\n"
            ));
            assert!(not_read.iter().all(|n| n.contains("which a function `poll` may call reads")), "{not_read:#?}");
            (findings.len(), not_read.len())
        };
        assert_eq!(of("s.q > 0", "s.q > 1"), (1, 0));
        assert_eq!(of("s.q > 0", "false"), (0, 1));
        assert_eq!(of("false", "below(s)"), (0, 1));
        assert_eq!(of("false", "true"), (0, 0));
    }
}
