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
//! A finding needs one way through the handler that does both and doesn't ask: a change in one arm and `live_only` in
//! another, or after a `return`, is none. Which conditions hold together can't be seen, so where the two stand under
//! separate ones, or the handler asks under one, the site is named as not read.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, ExprClosure, Pat};

use super::{Callee, Context, INLINE, NotRead, Report};
use crate::places::Kind;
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

/// A name in a body that stands for the state, or for one of its fields.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Root {
    State,
    Field(String),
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

/// The ways through a piece of code, told apart only by what matters here: there are few, however many branches it has.
#[derive(Clone, Debug, Default)]
struct Paths(BTreeMap<Path, Facts>);

impl Paths {
    /// Code that does nothing.
    fn start() -> Paths {
        Paths::one(Path::default(), Facts::default())
    }

    fn one(path: Path, facts: Facts) -> Paths {
        Paths(BTreeMap::from([(path, facts)]))
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn add(&mut self, other: Paths) {
        for (path, facts) in other.0 {
            self.0.entry(path).or_insert(facts);
        }
        if self.0.len() > PATHS {
            // One `live_only` stands for them all.
            let first = self.0.keys().find_map(|p| p.live.as_ref()).map(|(_, site)| site.clone());
            let all = std::mem::take(&mut self.0);
            for (mut path, facts) in all {
                if let (Some((_, site)), Some(first)) = (&mut path.live, &first) {
                    *site = first.clone();
                }
                self.0.entry(path).or_insert(facts);
            }
        }
    }

    /// These, and then `next`.
    fn then(&self, next: &Paths) -> Paths {
        let mut out = Paths::default();
        for (a, first) in &self.0 {
            let mut row = Paths::default();
            for (b, second) in &next.0 {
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
                row.0.entry(path).or_insert(facts);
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
            out.add(more);
            if out.0.len() <= before {
                return out;
            }
        }
    }

    /// These as seen from outside: what only some of them do hangs on a condition. `beside` are the other ways out.
    fn seen_from_outside(self, beside: &[&Paths]) -> Paths {
        let all = || self.0.keys().chain(beside.iter().flat_map(|p| p.0.keys()));
        let live = all().any(|p| p.live.is_none());
        let change = all().any(|p| p.change.is_none());
        self.map(|path, _| {
            if let Some((when, _)) = &mut path.live
                && live
            {
                *when = (*when).max(When::Sometimes);
            }
            if change {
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
        self.map(|path, facts| {
            path.live = path.live.take().map(|(when, _)| (when, site.clone()));
            *facts = Facts {
                change: here(&facts.change),
                maybe_live: here(&facts.maybe_live),
                tx_out: here(&facts.tx_out),
                maybe: here(&facts.maybe),
            };
        })
    }

    fn map(self, mut f: impl FnMut(&mut Path, &mut Facts)) -> Paths {
        let mut out = Paths::default();
        for (mut path, mut facts) in self.0 {
            f(&mut path, &mut facts);
            out.0.entry(path).or_insert(facts);
        }
        out
    }
}

/// What a body does with the state and the `Tx` it is given.
#[derive(Clone, Debug, Default)]
struct Uses {
    /// The state's fields it reads.
    reads: BTreeSet<String>,
    /// The state's fields a function it may call reads: one of several of a name.
    maybe_reads: BTreeSet<String>,
    /// Where it first hands the state to code out of sight, and why that can't be followed.
    state_out: Option<(Site, String)>,
    /// Whether it asks for a poll, on any way through it.
    asks: bool,
    /// The ways through it that don't ask for one.
    paths: Paths,
}

impl Uses {
    /// Adds what a later reading found; says whether that is more than was known.
    fn grow(&mut self, more: Uses) -> bool {
        let size = |u: &Uses| (u.reads.len(), u.maybe_reads.len(), u.state_out.is_some(), u.asks, u.paths.0.len());
        let before = size(self);
        self.reads.extend(more.reads);
        self.maybe_reads.extend(more.maybe_reads);
        self.state_out = self.state_out.take().or(more.state_out);
        self.asks |= more.asks;
        for (path, facts) in more.paths.0 {
            self.paths.0.entry(path).or_insert(facts);
        }
        size(self) != before
    }
}

/// What every poll hook reads, and why that may not be all of it.
#[derive(Debug, Default)]
struct Polls {
    reads: BTreeSet<String>,
    maybe_reads: BTreeSet<String>,
    unread: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Code {
    /// An index into [`crate::places::Places::found`].
    Place(usize),
    /// An index into [`rune_a11y_lint::Tree::functions`].
    Function(usize),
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
            callers: HashMap::new(),
            ways: HashMap::new(),
            todo: VecDeque::new(),
            waiting: HashSet::new(),
            depth: 0,
        }
    }

    /// What the place `i` does with its state. `None` when its code wasn't found.
    fn place(&mut self, i: usize) -> Option<Uses> {
        self.cx.places.found.get(i).and_then(|p| self.cx.index.body(&p.place))?;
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

    /// A function that seems never to return, though its type doesn't say so, hides whatever follows its call. It calls
    /// itself on every way, or a name was taken for its own: let it return, having done nothing. Says whether any did.
    fn let_return(&mut self) -> bool {
        let stuck: Vec<Reading> = (self.done.iter())
            .filter(|(_, uses)| uses.paths.is_empty() && !uses.asks)
            .filter(|((code, _), _)| match code {
                Code::Function(f) => !matches!(self.cx.code(*f), Some((_, Body::Fn(sig, _), _)) if never_returns(sig)),
                Code::Place(_) => false,
            })
            .map(|(reading, _)| reading.clone())
            .collect();
        for reading in &stuck {
            self.done.entry(reading.clone()).or_default().paths = Paths::start();
            for caller in self.callers.get(reading).cloned().unwrap_or_default() {
                self.later(caller);
            }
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
        let uses = self.read(reading);
        if self.done.entry(reading.clone()).or_default().grow(uses) {
            for caller in self.callers.get(reading).cloned().unwrap_or_default() {
                self.later(caller);
            }
        }
    }

    /// What `f`, given `roots`, is known to do so far. `Err` says why it isn't followed.
    fn function(&mut self, f: usize, roots: Vec<(usize, Root)>, caller: &Reading) -> Result<Uses, &'static str> {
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
        Ok(self.done.get(&reading).cloned().unwrap_or_default())
    }

    fn read(&mut self, reading: &Reading) -> Uses {
        let cx = self.cx;
        let code = match reading.0 {
            Code::Function(f) => cx.code(f),
            Code::Place(i) => (cx.places.found.get(i)).and_then(|p| Some((p.place.file, cx.index.body(&p.place)?, cx.around(&p.place)))),
        };
        let Some((file, body, around)) = code else { return Uses::default() };
        let mut w = Walker {
            owner: around.and_then(|f| cx.tree.functions.get(f)).and_then(|f| f.owner.clone()),
            reader: self,
            reading,
            file,
            around,
            generics: body.generics(),
            names: Scopes::new(),
            uses: Uses { paths: Paths::start(), ..Uses::default() },
            jumps: BTreeMap::new(),
            loops: Vec::new(),
        };
        w.parameters(body, &reading.1);
        match body {
            Body::Fn(_, block) => w.visit_block(block),
            Body::Closure(c) => w.visit_expr(&c.body),
        }
        let returned = w.jumps.remove(&Jump::Return).unwrap_or_default();
        w.uses.paths.add(returned);
        let paths = std::mem::take(&mut w.uses.paths);
        Uses { paths: paths.seen_from_outside(&[]), ..w.uses }
    }
}

fn never_returns(sig: &syn::Signature) -> bool {
    matches!(&sig.output, syn::ReturnType::Type(_, ty) if matches!(**ty, syn::Type::Never(_)))
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    let mut polls = Polls::default();
    for o in cx.places.out_of_sight.iter().filter(|o| o.kind == Kind::Poll) {
        let at = Site::from_place(&o.place).show(cx.tree);
        polls.unread.push(format!("the poll hook `{}` at {at} is out of sight", o.written));
    }
    let places = |kind| cx.places.found.iter().enumerate().filter(move |(_, p)| p.kind == kind);
    let mut reader = Reader::new(cx, None);
    for (i, p) in places(Kind::Poll) {
        let Some(uses) = reader.place(i) else {
            polls.unread.push(format!("the code of the poll hook at {} wasn't found", Site::from_place(&p.place).show(cx.tree)));
            continue;
        };
        polls.reads.extend(uses.reads);
        polls.maybe_reads.extend(uses.maybe_reads);
        polls.unread.extend(uses.state_out.map(|(site, why)| format!("`poll` hands its state on at {}: {why}", site.show(cx.tree))));
    }
    if places(Kind::Poll).next().is_none() && polls.unread.is_empty() {
        // No poll hook: no work waits for one.
        return;
    }
    let mut reader = Reader::new(cx, Some(&polls));
    for (i, _) in places(Kind::Handler) {
        let Some(uses) = reader.place(i) else { continue };
        // For each `live_only`, what is wrong with it: a finding before a site that isn't read.
        let mut said: BTreeMap<Site, (u8, String)> = BTreeMap::new();
        for (path, facts) in &uses.paths.0 {
            let Some((site, rank, why)) = judge(cx, &polls, uses.asks, path, facts) else { continue };
            let new = said.get(&site).is_none_or(|(before, _)| rank < *before);
            if new {
                said.insert(site, (rank, why));
            }
        }
        for (site, (rank, why)) in said {
            if rank == 0 {
                cx.report(out, RULE, site, why);
            } else {
                out.not_read.push(NotRead { rule: RULE, site, why });
            }
        }
    }
}

/// What is wrong on one way through a handler, at which `live_only`: 0 for a finding, and more for what can't be told.
/// `asks` says that the handler asks for a poll on another way.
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
    ty: Option<String>,
}

struct Walker<'r, 'c, 'a> {
    reader: &'r mut Reader<'c, 'a>,
    reading: &'r Reading,
    file: usize,
    around: Option<usize>,
    owner: Option<String>,
    generics: Vec<String>,
    names: Scopes<Local>,
    /// What was found so far. Its paths are those that reach the code being read, from the start of the innermost piece
    /// read by itself ([`Walker::piece`]).
    uses: Uses,
    /// The paths that left for somewhere else.
    jumps: BTreeMap<Jump, Paths>,
    loops: Vec<Around>,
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
            let ty = ty.and_then(|t| self.written(t));
            if let Some(name) = name {
                self.names.bind(name, Some(Local { root, tx: ty.as_deref() == Some("Tx"), ty }));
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

    /// The name of a type as written, unless it is a type parameter.
    fn written(&self, ty: &syn::Type) -> Option<String> {
        type_name(ty).filter(|t| !self.generics.contains(t))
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
            Expr::Field(f) => self.field(f).map(Root::Field),
            Expr::Index(i) => self.root(&i.expr),
            e => self.local(e).and_then(|l| l.root.clone()),
        }
    }

    /// The state's field that `f` is or is in.
    fn field(&self, f: &syn::ExprField) -> Option<String> {
        Some(match self.root(&f.base)? {
            Root::State => member(&f.member),
            Root::Field(field) => field,
        })
    }

    fn is_tx(&self, e: &Expr) -> bool {
        self.local(e).is_some_and(|l| l.tx)
    }

    /// The type written for `e`, a name.
    fn type_of(&self, e: &Expr) -> Option<String> {
        if matches!(peel(e), Expr::Path(p) if p.path.is_ident("self")) {
            return self.owner.clone();
        }
        self.local(e).and_then(|l| l.ty.clone())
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
                let ty = self.written(&t.ty);
                self.bind(&t.pat, &Local { root: value.root.clone(), tx: value.tx || ty.as_deref() == Some("Tx"), ty });
            }
            Pat::Reference(r) => self.bind(&r.pat, value),
            Pat::Paren(p) => self.bind(&p.pat, value),
            // `let State { actions, .. } = s;`: each name is that field.
            Pat::Struct(p) if value.root == Some(Root::State) => {
                for f in &p.fields {
                    self.bind_field(&f.pat, member(&f.member));
                }
            }
            Pat::TupleStruct(p) if value.root == Some(Root::State) => {
                for (i, p) in p.elems.iter().enumerate() {
                    if matches!(p, Pat::Rest(_)) {
                        break;
                    }
                    self.bind_field(p, i.to_string());
                }
            }
            // `if let Some(q) = &mut s.queue`: what is in a field is that field.
            p => {
                let root = value.root.clone().filter(|r| *r != Root::State);
                for name in pat_names(p) {
                    self.names.bind(name, Some(Local { root: root.clone(), ..Local::default() }));
                }
            }
        }
    }

    fn bind_field(&mut self, pat: &Pat, field: String) {
        if !matches!(pat, Pat::Ident(_) | Pat::Wild(_)) {
            // The pattern looks at what is in it.
            self.uses.reads.insert(field.clone());
        }
        self.bind(pat, &Local { root: Some(Root::Field(field)), ..Local::default() });
    }

    /// Binds the names of `pat` to the value of `e`.
    fn bind_to(&mut self, pat: &Pat, e: &Expr) {
        if let (Pat::Tuple(p), Expr::Tuple(v)) = (pat, peel(e))
            && p.elems.len() == v.elems.len()
        {
            p.elems.iter().zip(&v.elems).for_each(|(p, v)| self.bind_to(p, v));
            return;
        }
        let ty = match peel(e) {
            Expr::Struct(s) => s.path.segments.last().map(|s| s.ident.to_string()).filter(|n| n != "Self"),
            e => self.type_of(e),
        };
        let value = Local { root: self.root(e), tx: self.is_tx(e), ty };
        self.bind(pat, &value);
    }

    /// Adds something that happens here, whatever the way that led here.
    fn happens(&mut self, path: Path, facts: Facts) {
        self.uses.paths = self.uses.paths.then(&Paths::one(path, facts));
    }

    /// The state's field `field` is changed.
    fn changes(&mut self, field: String, at: Site) {
        let Some(polls) = self.reader.polls else { return };
        let maybe = if polls.reads.contains(&field) {
            None
        } else if polls.maybe_reads.contains(&field) {
            Some(Maybe::MayBeRead)
        } else if polls.unread.is_empty() {
            return;
        } else {
            Some(Maybe::PollUnseen)
        };
        let fact = Some(Rc::new(Fact { field, at, why: String::new() }));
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
                if let Some(first) = self.reader.polls.and_then(|p| p.reads.first().or(p.maybe_reads.first())).cloned() {
                    self.changes(first, site);
                }
            }
            None => {}
        }
    }

    /// The state's field `field` is given to code that isn't followed, which reads it and may change it.
    fn may_change(&mut self, field: String, at: Site, why: String) {
        if self.reader.polls.is_some_and(|p| p.reads.contains(&field)) {
            let fact = Some(Rc::new(Fact { field: field.clone(), at, why }));
            self.happens(Path { maybe: Some(Maybe::MayChange), ..Path::default() }, Facts { maybe: fact, ..Facts::default() });
        }
        self.uses.reads.insert(field);
    }

    fn hands_tx(&mut self, at: Site, why: String) {
        let fact = Some(Rc::new(Fact { field: String::new(), at, why }));
        self.happens(Path { tx_out: true, ..Path::default() }, Facts { tx_out: fact, ..Facts::default() });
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
    /// callee's parameters.
    fn call(&mut self, site: Site, callee: Callee, all: &[&Expr], written: &str) {
        let roots: Vec<(usize, Root)> = all.iter().enumerate().filter_map(|(i, a)| Some((i, self.root(a)?))).collect();
        let hands_tx = all.iter().any(|a| self.is_tx(a));
        if roots.is_empty() && !hands_tx {
            return;
        }
        let why = match callee {
            Callee::Known => return,
            Callee::Tree(f) => match self.reader.function(f, roots.clone(), self.reading) {
                Ok(uses) => {
                    self.uses.reads.extend(uses.reads);
                    self.uses.maybe_reads.extend(uses.maybe_reads);
                    self.uses.asks |= uses.asks;
                    if let (None, Some((_, why))) = (&self.uses.state_out, uses.state_out) {
                        self.uses.state_out = Some((site.clone(), why));
                    }
                    self.go_on((uses.paths.called_at(&site), BTreeMap::new()));
                    return;
                }
                Err(why) => format!("`{written}` isn't followed: {why}"),
            },
            Callee::Unsure { why, candidates } => {
                self.call_one_of(&site, &candidates, &roots, hands_tx, &format!("`{written}` isn't followed: {why}"));
                return;
            }
            Callee::OutOfSight => format!("`{written}` is out of sight"),
        };
        for (_, root) in roots {
            match root {
                // A field given to code out of sight is read there, and may be changed.
                Root::Field(f) => self.may_change(f, site.clone(), why.clone()),
                Root::State => {
                    self.uses.state_out.get_or_insert_with(|| (site.clone(), why.clone()));
                    let fact = Some(Rc::new(Fact { field: String::new(), at: site.clone(), why: why.clone() }));
                    self.happens(Path { maybe: Some(Maybe::HandsOn), ..Path::default() }, Facts { maybe: fact, ..Facts::default() });
                }
            }
        }
        if hands_tx {
            self.hands_tx(site, why);
        }
    }

    /// A call that may be any of `candidates`: what any of them does may happen.
    fn call_one_of(&mut self, site: &Site, candidates: &[usize], roots: &[(usize, Root)], hands_tx: bool, why: &str) {
        let fact = |field: &str| Some(Rc::new(Fact { field: field.to_string(), at: site.clone(), why: why.to_string() }));
        let (mut path, mut facts, mut tx_out) = (Path::default(), Facts::default(), false);
        for &f in candidates {
            let Ok(uses) = self.reader.function(f, roots.to_vec(), self.reading) else { continue };
            self.uses.maybe_reads.extend(uses.reads.into_iter().chain(uses.maybe_reads));
            if uses.state_out.is_some() {
                self.uses.state_out.get_or_insert_with(|| (site.clone(), why.to_string()));
            }
            tx_out |= uses.asks;
            for (p, of) in &uses.paths.0 {
                tx_out |= p.tx_out;
                path.maybe_live |= p.live.is_some() || p.maybe_live;
                let changed = of.change.as_ref().map(|c| (Maybe::MayChange, c));
                for (maybe, of) in changed.into_iter().chain(p.maybe.zip(of.maybe.as_ref())) {
                    if path.maybe.is_none_or(|m| maybe < m) {
                        path.maybe = Some(maybe);
                        facts.maybe = fact(&of.field);
                    }
                }
            }
        }
        path.tx_out = hands_tx && tx_out;
        facts.tx_out = fact("").filter(|_| path.tx_out);
        facts.maybe_live = fact("").filter(|_| path.maybe_live);
        self.happens(path, facts);
    }

    fn arg(&mut self, arg: &Expr, called: &str) {
        match peel(arg) {
            Expr::Closure(c) => self.closure(c, Some(called)),
            e => self.visit_expr(e),
        }
    }

    /// A closure written here, given to `called` if to anything. One that runs then and there, any number of times, is
    /// read as part of the body; a callback kept for later has a state and a `Tx` of its own, and a place is read as
    /// itself.
    fn closure(&mut self, c: &ExprClosure, called: Option<&str>) {
        let cx = self.reader.cx;
        let place = cx.index.is_body(self.file, c.span()).and_then(|k| cx.kind(k));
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
        self.visit_expr(&init.expr);
        if let Some((_, diverge)) = &init.diverge {
            self.either(|w| w.visit_expr(diverge), |_| {});
        }
        // `let q = &mut s.queue;`: `q` is that field.
        self.bind_to(&l.pat, &init.expr);
    }

    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.visit_expr(&l.expr);
        self.bind_to(&l.pat, &l.expr);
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
                w.in_scope(|w| {
                    let (pat, guard) = unguarded(&a.pat);
                    w.bind_to(pat, &m.expr);
                    if let Some(guard) = guard {
                        w.visit_expr(guard);
                        reaches.add(w.uses.paths.clone());
                    }
                    w.visit_expr(&a.body);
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
        if let Some(args) = self.reader.cx.index.macro_args(self.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
        if m.path.segments.last().is_some_and(|s| ENDS.contains(&s.ident.to_string().as_str())) {
            self.uses.paths = Paths::default();
        }
    }

    fn visit_expr_field(&mut self, f: &'ast syn::ExprField) {
        if let Some(field) = self.field(f) {
            self.uses.reads.insert(field);
        }
        visit::visit_expr_field(self, f);
    }

    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        // A name that stands for a field reads it.
        if let Some(Root::Field(f)) = p.path.get_ident().and_then(|i| self.names.get(&i.to_string())).and_then(|l| l.root.clone()) {
            self.uses.reads.insert(f);
        }
    }

    fn visit_expr_assign(&mut self, a: &'ast syn::ExprAssign) {
        self.visit_expr(&a.right);
        self.assigned(&a.left);
        self.change(&a.left, Site::of(self.file, a.left.span()));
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
        if assigns {
            self.change(&b.left, Site::of(self.file, b.left.span()));
        }
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        let Expr::Path(p) = &*c.func else {
            visit::visit_expr_call(self, c);
            return;
        };
        let last = p.path.segments.last().map_or_else(String::new, |s| s.ident.to_string());
        for arg in &c.args {
            self.arg(arg, &last);
        }
        let site = Site::of(self.file, c.func.span());
        let written = names(&p.path);
        if let Some([krate, module, name]) = self.reader.cx.index.full_path(self.file, &written).as_deref()
            && matches!(krate.as_str(), "std" | "core")
            && module == "mem"
            && SWAPS.contains(&name.as_str())
        {
            c.args.iter().for_each(|a| self.change(a, site.clone()));
            return;
        }
        let callee = self.reader.cx.callee_beside(self.file, &p.path, self.around, &self.names);
        let all: Vec<&Expr> = c.args.iter().collect();
        self.call(site, callee, &all, &written.join("::"));
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        let name = m.method.to_string();
        for arg in &m.args {
            self.arg(arg, &name);
        }
        let site = Site::of(self.file, m.method.span());
        if name == "live_only" && m.args.is_empty() {
            self.happens(Path { live: Some((When::Always, site)), ..Path::default() }, Facts::default());
            return;
        }
        if ASKS.contains(&name.as_str()) {
            self.uses.asks = true;
            // Nothing is wrong on this way any more.
            self.uses.paths = Paths::default();
            return;
        }
        let all: Vec<&Expr> = std::iter::once(&*m.receiver).chain(m.args.iter()).collect();
        let written = format!(".{name}()");
        let root = self.root(&m.receiver);
        if let Some(Root::Field(f)) = &root {
            if ADDS.contains(&name.as_str()) {
                self.changes(f.clone(), site);
                return;
            }
            if READS.contains(&name.as_str()) {
                self.uses.reads.insert(f.clone());
                return;
            }
        }
        let callee = self.reader.cx.method_callee(self.type_of(&m.receiver), &name);
        match root {
            // A method of a field, out of sight unless it is the tree's: it reads that field, and may change it.
            Some(Root::Field(f)) if !matches!(callee, Callee::Tree(_) | Callee::Unsure { .. }) => {
                let why = format!("`{written}` isn't followed");
                self.may_change(f, site.clone(), why.clone());
                if m.args.iter().any(|a| self.is_tx(a)) {
                    self.hands_tx(site, why);
                }
            }
            _ => self.call(site, callee, &all, &written),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::check_text;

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
            ("tx.live_only(); let State { query: Query { text }, .. } = s; *text = 1;", 1, 0),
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
}
