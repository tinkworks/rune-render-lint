//! `blocking-in-frame`: a call that waits on a file, a process, a channel, the network or a clock, in a view, a poll hook
//! or a handler, all of which run on the UI thread while a frame waits. simee#1527 called an API this way when a page
//! opened.
//!
//! The calls are the standard library's, known by their path through the file's `use` items; one of the tree's own
//! functions called there is followed, so that a helper doesn't hide one. What can't be followed is said.

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, ExprClosure, Pat};

use super::{Callee, Context, ELSEWHERE, Finding, INLINE, List, NotRead, Report, Stands, called_name, is_called, where_};
use crate::marks::{self, Said};
use crate::places::Kind;
use crate::scope::TypeId;
use crate::syntax::{Body, Scopes, Site, names, pat_name, pat_names};

pub(crate) const RULE: &str = "blocking-in-frame";

/// The functions of the standard library that wait, by their full path.
const BLOCKING: &[&str] = &[
    "std::fs::canonicalize",
    "std::fs::copy",
    "std::fs::create_dir",
    "std::fs::create_dir_all",
    "std::fs::exists",
    "std::fs::hard_link",
    "std::fs::metadata",
    "std::fs::read",
    "std::fs::read_dir",
    "std::fs::read_link",
    "std::fs::read_to_string",
    "std::fs::remove_dir",
    "std::fs::remove_dir_all",
    "std::fs::remove_file",
    "std::fs::rename",
    "std::fs::set_permissions",
    "std::fs::symlink_metadata",
    "std::fs::write",
    "std::fs::File::create",
    "std::fs::File::create_new",
    "std::fs::File::open",
    "std::net::TcpStream::connect",
    "std::net::TcpStream::connect_timeout",
    "std::os::unix::net::UnixStream::connect",
    "std::thread::park",
    "std::thread::park_timeout",
    "std::thread::sleep",
];

/// Something a body does that matters here, in the order of the source.
enum Event {
    /// A call that waits: `std::fs::read`.
    Waits {
        site: Site,
        what: String,
        /// The `fn` item it is written in, whose mark holds for it.
        around: Option<usize>,
    },
    /// A call of the tree's function `to`.
    Calls {
        site: Site,
        to: usize,
    },
    /// A call that may be any of `candidates`: said when one of them reaches a call that waits.
    Unsure {
        site: Site,
        written: String,
        why: String,
        candidates: List,
    },
    /// Code given to something that may keep it for later: said when it reaches a call that waits.
    Kept {
        site: Site,
        given: String,
        events: Vec<Event>,
    },
    NotRead {
        site: Site,
        why: String,
    },
    OutOfSight(Site),
}

/// How a function first reaches a call that waits: at `site`, by the call `what` or through the function `through`.
struct Reach {
    site: Site,
    by: By,
}

enum By {
    Call(String),
    Function(usize),
}

/// A call that waits, as reached from a call site.
struct Hit {
    /// `std::fs::read`.
    what: String,
    /// Where it is called.
    at: Site,
    /// The functions of the tree it is reached through, the first called first. Empty when it is called right there.
    via: Vec<String>,
}

/// How many calls that wait a finding names beside the first. More are counted: the message is for a reader.
const NAMED: usize = 20;

/// How many functions with a call that waits are kept for each function that reaches them. With that many the count is
/// said to be "at least", so that the work doesn't grow with the square of the tree.
const COUNTED: usize = 100;

struct Rule<'c, 'a> {
    cx: &'c Context<'a>,
    /// What each function that a place may reach does.
    events: BTreeMap<usize, Vec<Event>>,
    /// The lists of functions that calls may be any of.
    lists: BTreeSet<List>,
    /// The first function of each list that reaches a call that waits, once [`Rule::find_reach`] is done.
    first: HashMap<List, usize>,
    /// The functions that reach a call that waits. Each has one way there, one of the shortest, however many there are.
    reach: HashMap<usize, Reach>,
    /// The calls that wait and have no mark, by the function they are in.
    open_waits: HashMap<usize, Vec<(String, Site)>>,
    /// For each function in `reach`, those in `open_waits` that it reaches, itself too: the first [`COUNTED`] in the order
    /// of the source.
    reached: HashMap<usize, Vec<usize>>,
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    let mut rule = Rule {
        cx,
        events: BTreeMap::new(),
        lists: BTreeSet::new(),
        first: HashMap::new(),
        reach: HashMap::new(),
        open_waits: HashMap::new(),
        reached: HashMap::new(),
    };
    let mut places = Vec::new();
    for place in &cx.places.found {
        let Some((body, at)) = cx.place_code(&place.place) else {
            let why = "its code wasn't found".to_string();
            out.not_read.push(NotRead { rule: RULE, site: Site::from_place(&place.place), why });
            continue;
        };
        places.push((place.kind, read_body(cx, body, at)));
    }
    rule.read_reached(places.iter().map(|(_, events)| events));
    rule.find_reach(out);
    let mut out_of_sight = BTreeSet::new();
    for events in places.iter().map(|(_, events)| events).chain(rule.events.values()) {
        rule.say(events, out, &mut out_of_sight);
    }
    out.out_of_sight += out_of_sight.len();
    for (kind, events) in &places {
        for e in events {
            let (site, around, to) = match e {
                Event::Waits { site, around, .. } => (site, *around, None),
                Event::Calls { site, to } => (site, None, Some(*to)),
                _ => continue,
            };
            let Some(hit) = rule.hit(e) else { continue };
            if is_open(cx, site, around, out) {
                let more = to.map_or_else(String::new, |to| rule.more(to, &hit));
                out.findings.push(Finding { rule: RULE, site: site.clone(), message: message(cx, *kind, &hit) + &more });
            }
        }
    }
}

/// Whether no mark says that the call at `site` is right on purpose: one there or, for a call that waits, one on the
/// `fn` item `around` it. A mark without a reason leaves a finding that asks for one, and nothing else is said.
fn is_open(cx: &Context<'_>, site: &Site, around: Option<usize>, out: &mut Report) -> bool {
    let on_fn = || {
        let place = &cx.tree.functions.get(around?)?.place;
        Some((cx.marks.at_lines(RULE, place.file, cx.index.head(place)?)?, Site::from_place(place)))
    };
    match cx.marks.at(RULE, site).map(|said| (said, site.clone())).or_else(on_fn) {
        Some((Said::Silenced, _)) => false,
        Some((Said::NoReason, site)) => {
            out.findings.push(Finding { rule: RULE, site, message: marks::no_reason(RULE) });
            false
        }
        None => true,
    }
}

fn message(cx: &Context<'_>, kind: Kind, hit: &Hit) -> String {
    let what = match hit.via.as_slice() {
        [] => format!("`{}`", hit.what),
        [first, rest @ ..] => {
            let then = rest.iter().fold(String::new(), |then, f| then + ", which calls `" + f + "`");
            format!("`{first}`{then}, which calls `{}` ({}),", hit.what, hit.at.show(cx.tree))
        }
    };
    format!("{what} waits in {}: run it on a thread and bring the answer back through `poll`", where_(kind))
}

impl Rule<'_, '_> {
    /// Reads each function that `places` may reach, once.
    fn read_reached<'e>(&mut self, places: impl Iterator<Item = &'e Vec<Event>>) {
        let mut todo = Vec::new();
        places.for_each(|events| self.targets(events, &mut todo));
        while let Some(f) = todo.pop() {
            if self.events.contains_key(&f) {
                continue;
            }
            let events = self.cx.code(f).map_or_else(Vec::new, |(body, at)| read_body(self.cx, body, at));
            self.targets(&events, &mut todo);
            self.events.insert(f, events);
        }
    }

    /// Adds the functions `events` may call to `out`, those of one list only once.
    fn targets(&mut self, events: &[Event], out: &mut Vec<usize>) {
        for e in events {
            match e {
                Event::Calls { to, .. } => out.push(*to),
                Event::Unsure { candidates, .. } => {
                    if self.lists.insert(*candidates) {
                        out.extend(self.cx.candidates(*candidates).iter().filter(|&&f| runs_here(self.cx, f)));
                    }
                }
                Event::Kept { events, .. } => self.targets(events, out),
                Event::Waits { .. } | Event::NotRead { .. } | Event::OutOfSight(_) => {}
            }
        }
    }

    /// Finds which functions reach a call that waits, from those calls back to their callers. A cycle needs no care: a
    /// function is done when the first way is found.
    fn find_reach(&mut self, out: &mut Report) {
        let cx = self.cx;
        // A call that is right on purpose is so wherever it is reached from.
        let mut open = |site: &Site, around: Option<usize>| is_open(cx, site, around, out);
        let mut callers: HashMap<usize, Vec<(usize, &Site)>> = HashMap::new();
        // The callers in `callers` whose call has no mark.
        let mut open_callers: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut done = VecDeque::new();
        for (&f, events) in &self.events {
            for e in events {
                match e {
                    Event::Calls { site, to } => callers.entry(*to).or_default().push((f, site)),
                    Event::Waits { site, what, around } if open(site, *around) => {
                        self.open_waits.entry(f).or_default().push((what.clone(), site.clone()));
                        if let Entry::Vacant(e) = self.reach.entry(f) {
                            e.insert(Reach { site: site.clone(), by: By::Call(what.clone()) });
                            done.push_back(f);
                        }
                    }
                    _ => {}
                }
            }
        }
        while let Some(to) = done.pop_front() {
            for &(f, site) in callers.get(&to).into_iter().flatten() {
                if !open(site, None) {
                    continue;
                }
                open_callers.entry(to).or_default().push(f);
                if let Entry::Vacant(e) = self.reach.entry(f) {
                    e.insert(Reach { site: site.clone(), by: By::Function(to) });
                    done.push_back(f);
                }
            }
        }
        self.find_reached(&open_callers);
        // Only functions that run where they are called were read, so no other is in `reach`.
        let first = |list: &List| Some((*list, *cx.candidates(*list).iter().find(|f| self.reach.contains_key(f))?));
        self.first = self.lists.iter().filter_map(first).collect();
    }

    /// Finds which calls that wait each function reaches, from each function that has some back to its callers.
    fn find_reached(&mut self, open_callers: &HashMap<usize, Vec<usize>>) {
        let mut waiting: Vec<usize> = self.open_waits.keys().copied().collect();
        waiting.sort_unstable();
        for from in waiting {
            let mut todo = vec![from];
            while let Some(f) = todo.pop() {
                self.cx.budget.tick();
                let reached = self.reached.entry(f).or_default();
                // All that a full one reaches went on to its callers, so they are full too.
                if reached.last() != Some(&from) && reached.len() < COUNTED {
                    reached.push(from);
                    todo.extend(open_callers.get(&f).into_iter().flatten());
                }
            }
        }
    }

    /// What a finding says of the calls that wait which the function `to` reaches without a mark, beside `hit`.
    fn more(&self, to: usize, hit: &Hit) -> String {
        let reached = self.reached.get(&to).map_or(&[][..], Vec::as_slice);
        let waits = || reached.iter().filter_map(|f| self.open_waits.get(f)).flatten();
        let more = waits().count().saturating_sub(1);
        if more == 0 {
            return String::new();
        }
        let others = waits().filter(|(_, at)| *at != hit.at).take(NAMED);
        let named: Vec<String> = others.map(|(what, at)| format!("`{what}` ({})", at.show(self.cx.tree))).collect();
        let at_least = if reached.len() < COUNTED { "" } else { "at least " };
        let calls = if more == 1 { "call that waits" } else { "calls that wait" };
        let rest = match more - named.len() {
            0 => String::new(),
            n => format!(" and {at_least}{n} not named here"),
        };
        format!("; and {at_least}{more} more {calls}: {}{rest}", named.join(", "))
    }

    /// The call that waits that `e` is or reaches, if any.
    fn hit(&self, e: &Event) -> Option<Hit> {
        let mut to = match e {
            Event::Waits { site, what, .. } => return Some(Hit { what: what.clone(), at: site.clone(), via: Vec::new() }),
            Event::Calls { to, .. } => *to,
            Event::Unsure { candidates, .. } => *self.first.get(candidates)?,
            Event::Kept { events, .. } => return events.iter().find_map(|e| self.hit(e)),
            Event::NotRead { .. } | Event::OutOfSight(_) => return None,
        };
        let mut via = Vec::new();
        loop {
            self.cx.budget.tick();
            let reach = self.reach.get(&to)?;
            via.push(self.cx.tree.functions.get(to).map_or_else(String::new, crate::places::function_name));
            match &reach.by {
                By::Call(what) => return Some(Hit { what: what.clone(), at: reach.site.clone(), via }),
                By::Function(next) => to = *next,
            }
        }
    }

    /// Says what `events` leave unread.
    fn say(&self, events: &[Event], out: &mut Report, out_of_sight: &mut BTreeSet<Site>) {
        let tree = self.cx.tree;
        for e in events {
            let (site, why) = match (e, self.hit(e)) {
                (Event::Unsure { site, written, why, .. }, Some(hit)) => {
                    let name = hit.via.first().map_or("", String::as_str);
                    let at = hit.at.show(tree);
                    (site, format!("`{written}` isn't followed: {why}; `{name}` reaches `{}` ({at})", hit.what))
                }
                (Event::Kept { site, given, .. }, Some(hit)) => {
                    let at = hit.at.show(tree);
                    (site, format!("{given} reaches `{}` ({at}), and when it runs can't be seen", hit.what))
                }
                (Event::NotRead { site, why }, _) => (site, why.clone()),
                (Event::OutOfSight(site), _) => {
                    out_of_sight.insert(site.clone());
                    continue;
                }
                _ => continue,
            };
            out.not_read.push(NotRead { rule: RULE, site: site.clone(), why });
        }
    }
}

/// What `body` does.
fn read_body(cx: &Context<'_>, body: Body<'_>, at: Stands) -> Vec<Event> {
    let mut w = Walker { cx, at, generics: body.generics(), names: Scopes::new(), awaited: HashSet::new(), events: Vec::new() };
    for (name, ty) in body.params() {
        if let Some(name) = name {
            let known = ty.and_then(|t| w.of_type(t));
            w.names.bind(name, known);
        }
    }
    match body {
        Body::Fn(_, block) => w.visit_block(block),
        Body::Closure(c) => w.visit_expr(&c.body),
    }
    w.events
}

/// What is known of a variable.
#[derive(Clone, Debug)]
enum Holds {
    /// A value of this type, or a pointer to one.
    Type(TypeId),
    /// A `std::process::Command`.
    Command,
}

struct Walker<'c, 'a> {
    cx: &'c Context<'a>,
    at: Stands,
    /// The type parameters: one could be any type.
    generics: Vec<String>,
    /// The variables and parameters in scope.
    names: Scopes<Holds>,
    /// Method calls that are awaited: their future waits elsewhere.
    awaited: HashSet<(usize, usize)>,
    events: Vec<Event>,
}

/// Whether the tree's function `f` is read where it is called. A place is checked as itself; an `async fn` runs
/// where it is awaited, as an `async` block does.
fn runs_here(cx: &Context<'_>, f: usize) -> bool {
    let Some(function) = cx.tree.functions.get(f) else { return false };
    let place = &function.place;
    let is_async = match cx.index.body(place) {
        Some(Body::Fn(sig, _)) => sig.asyncness.is_some(),
        Some(Body::Closure(c)) => c.asyncness.is_some(),
        None => false,
    };
    !function.test && !is_async && cx.kind((place.file, place.bytes.start, place.bytes.end)).is_none()
}

impl Walker<'_, '_> {
    /// A call at `site` to `callee`, written `written`.
    fn call(&mut self, site: Site, callee: Callee, written: String) {
        match callee {
            Callee::Tree(to) if runs_here(self.cx, to) => self.events.push(Event::Calls { site, to }),
            Callee::Unsure { why, candidates } => self.events.push(Event::Unsure { site, written, why, candidates }),
            Callee::OutOfSight => self.events.push(Event::OutOfSight(site)),
            Callee::Tree(_) | Callee::Known => {}
        }
    }

    /// A call at `site` of the function `path` names.
    fn call_path(&mut self, path: &syn::Path, site: Site) {
        let written = names(path);
        if let Some(what) =
            self.cx.index.full_path(self.at.module, &written).map(|f| f.join("::")).filter(|f| BLOCKING.contains(&f.as_str()))
        {
            self.events.push(Event::Waits { site, what, around: self.at.around });
            return;
        }
        let callee = self.cx.callee_beside(self.at, path, &self.names);
        self.call(site, callee, written.join("::"));
    }

    /// The argument `i` of `of` given to `called`. `method` says that `called` is a method.
    fn arg(&mut self, arg: &Expr, called: Option<&str>, method: bool, (i, of): (usize, usize)) {
        match peel(arg) {
            Expr::Closure(c) => self.closure(c, called),
            // A function given by its name.
            Expr::Path(p) if method && called.is_some_and(|m| is_called(m, i, of)) => {
                self.call_path(&p.path, Site::of(self.at.file, p.span()));
            }
            Expr::Path(p) if called.is_some_and(|n| !ELSEWHERE.contains(&n) && !INLINE.contains(&n)) => {
                self.kept_by_name(&p.path, called.unwrap_or_default());
            }
            e => self.visit_expr(e),
        }
    }

    /// The function `path` names, if it is one that can be told, given to `called`, which may call it at any time.
    fn kept_by_name(&mut self, path: &syn::Path, called: &str) {
        let site = Site::of(self.at.file, path.span());
        let before = std::mem::take(&mut self.events);
        self.call_path(path, site.clone());
        let mut events = std::mem::replace(&mut self.events, before);
        events.retain(|e| matches!(e, Event::Waits { .. } | Event::Calls { .. }));
        if !events.is_empty() {
            let given = format!("`{}`, given to `{called}`,", names(path).join("::"));
            self.events.push(Event::Kept { site, given, events });
        }
    }

    /// A closure written here, given to `called` if to anything.
    fn closure(&mut self, c: &ExprClosure, called: Option<&str>) {
        let cx = self.cx;
        if c.asyncness.is_some()
            || called.is_some_and(|n| ELSEWHERE.contains(&n))
            || cx.index.is_body(self.at.file, c.span()).and_then(|k| cx.kind(k)).is_some()
        {
            return;
        }
        let before = std::mem::take(&mut self.events);
        self.names.enter();
        c.inputs.iter().for_each(|p| self.bind(p, None));
        self.visit_expr(&c.body);
        self.names.leave();
        let events = std::mem::replace(&mut self.events, before);
        if called.is_some_and(|n| INLINE.contains(&n)) {
            self.events.extend(events);
        } else {
            let given = called.map_or_else(|| "a closure".to_string(), |n| format!("a closure given to `{n}`"));
            self.events.push(Event::Kept { site: Site::of(self.at.file, c.span()), given, events });
        }
    }

    /// What is known of a value of the type `ty`.
    fn of_type(&self, ty: &syn::Type) -> Option<Holds> {
        self.cx.written_type(self.at, &self.generics, ty).map(Holds::Type)
    }

    /// What is known of the value of `e`.
    fn holds(&self, e: &Expr) -> Option<Holds> {
        match peel(e) {
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.holds(&u.expr),
            Expr::Path(p) if p.path.is_ident("self") => self.cx.owner(self.at).map(Holds::Type),
            Expr::Path(p) => p.path.get_ident().and_then(|i| self.names.get(&i.to_string())).cloned(),
            Expr::Struct(s) if s.path.is_ident("Self") => self.cx.owner(self.at).map(Holds::Type),
            Expr::Struct(s) => Some(Holds::Type(self.cx.type_id(self.at.module, &names(&s.path)))),
            e => self.is_command(e).then_some(Holds::Command),
        }
    }

    /// Binds the names of `pat`, which hide any before them, to `value` if there is one.
    fn bind(&mut self, pat: &Pat, value: Option<&Expr>) {
        let known = match pat {
            Pat::Type(t) => self.of_type(&t.ty),
            p if pat_name(p).is_some() => value.and_then(|v| self.holds(v)),
            _ => None,
        };
        for name in pat_names(pat) {
            self.names.bind(name, known.clone());
        }
    }

    /// Whether `e` is a `std::process::Command`: `Command::new(..).arg(..)`, or a variable that holds one.
    fn is_command(&self, e: &Expr) -> bool {
        match peel(e) {
            Expr::MethodCall(m) => self.is_command(&m.receiver),
            Expr::Call(c) => match &*c.func {
                Expr::Path(p) => {
                    self.cx.index.full_path(self.at.module, &names(&p.path)).is_some_and(|f| f == ["std", "process", "Command", "new"])
                }
                _ => false,
            },
            Expr::Path(p) => p.path.get_ident().is_some_and(|i| matches!(self.names.get(&i.to_string()), Some(Holds::Command))),
            _ => false,
        }
    }

    fn in_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.names.enter();
        f(self);
        self.names.leave();
    }
}

/// `e` without parentheses, `&` and `&mut` around it.
fn peel(e: &Expr) -> &Expr {
    match e {
        Expr::Paren(p) => peel(&p.expr),
        Expr::Group(g) => peel(&g.expr),
        Expr::Reference(r) => peel(&r.expr),
        e => e,
    }
}

fn key(span: proc_macro2::Span) -> (usize, usize) {
    let r = span.byte_range();
    (r.start, r.end)
}

impl<'ast> Visit<'ast> for Walker<'_, '_> {
    /// Everything a body does is in one: here the rule asks whether it may go on.
    fn visit_expr(&mut self, e: &'ast Expr) {
        self.cx.budget.tick();
        visit::visit_expr(self, e);
    }

    /// An item inside a body is a function of its own.
    fn visit_item(&mut self, _: &'ast syn::Item) {}

    /// An `async` block runs where it is awaited.
    fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}

    fn visit_expr_closure(&mut self, c: &'ast ExprClosure) {
        self.closure(c, None);
    }

    fn visit_block(&mut self, b: &'ast syn::Block) {
        self.in_scope(|w| visit::visit_block(w, b));
    }

    fn visit_arm(&mut self, a: &'ast syn::Arm) {
        self.in_scope(|w| {
            w.bind(&a.pat, None);
            visit::visit_arm(w, a);
        });
    }

    fn visit_expr_if(&mut self, i: &'ast syn::ExprIf) {
        self.in_scope(|w| {
            w.visit_expr(&i.cond);
            w.visit_block(&i.then_branch);
        });
        if let Some((_, other)) = &i.else_branch {
            self.visit_expr(other);
        }
    }

    fn visit_expr_while(&mut self, l: &'ast syn::ExprWhile) {
        self.in_scope(|w| visit::visit_expr_while(w, l));
    }

    fn visit_expr_for_loop(&mut self, l: &'ast syn::ExprForLoop) {
        self.visit_expr(&l.expr);
        self.in_scope(|w| {
            w.bind(&l.pat, None);
            w.visit_block(&l.body);
        });
    }

    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.visit_expr(&l.expr);
        self.bind(&l.pat, Some(&l.expr));
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let Some(init) = &l.init {
            match peel(&init.expr) {
                // A closure held by a variable is a function of the tree's: followed where it is called by its name.
                Expr::Closure(c) if self.cx.index.is_body(self.at.file, c.span()).is_some() && pat_name(&l.pat).is_some() => {}
                e => self.visit_expr(e),
            }
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind(&l.pat, l.init.as_ref().map(|i| &*i.expr));
    }

    fn visit_expr_await(&mut self, a: &'ast syn::ExprAwait) {
        if let Expr::MethodCall(m) = peel(&a.base) {
            self.awaited.insert(key(m.method.span()));
        }
        visit::visit_expr_await(self, a);
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(args) = self.cx.index.macro_args(self.at.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        let called = called_name(&c.func);
        for (i, arg) in c.args.iter().enumerate() {
            self.arg(arg, called.as_deref(), false, (i, c.args.len()));
        }
        match &*c.func {
            Expr::Path(p) => self.call_path(&p.path, Site::of(self.at.file, c.func.span())),
            func => self.visit_expr(func),
        }
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        let name = m.method.to_string();
        for (i, arg) in m.args.iter().enumerate() {
            self.arg(arg, Some(&name), true, (i, m.args.len()));
        }
        let site = Site::of(self.at.file, m.method.span());
        let waits = match (name.as_str(), m.args.len()) {
            ("recv", 0) => Some("Receiver::recv"),
            ("recv_timeout", 1) => Some("Receiver::recv_timeout"),
            ("join", 0) => Some("JoinHandle::join"),
            ("output", 0) if self.is_command(&m.receiver) => Some("std::process::Command::output"),
            ("status", 0) if self.is_command(&m.receiver) => Some("std::process::Command::status"),
            _ => None,
        };
        if let Some(what) = waits {
            if self.awaited.contains(&key(m.method.span())) {
                return;
            }
            if self.cx.has_method(&name) && !what.starts_with("std::") {
                let why = format!("`.{name}()` may wait, and the tree has a method `{name}` too, so which this is can't be told");
                self.events.push(Event::NotRead { site, why });
                return;
            }
            self.events.push(Event::Waits { site, what: what.to_string(), around: self.at.around });
            return;
        }
        // Only a name's type is known: a field's isn't looked up.
        let of_type = match &*m.receiver {
            e @ Expr::Path(_) => self.holds(e),
            _ => None,
        };
        let callee = match of_type {
            Some(Holds::Command) => Callee::Known,
            Some(Holds::Type(t)) => self.cx.method_callee(Some(&t), &name),
            None => self.cx.method_callee(None, &name),
        };
        self.call(site, callee, format!(".{name}()"));
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::check_text;
    use crate::marks;

    fn found(text: &str) -> (Vec<String>, Vec<String>) {
        let (report, _) = check_text(text);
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

    #[test]
    fn a_call_that_waits_in_each_kind_of_place_is_found() {
        let (findings, not_read) = found(concat!(
            "use std::fs;\nuse std::thread::sleep as nap;\n",
            "fn view(s: &S) -> El { let t = fs::read_to_string(\"a\"); row().on_press(|s: &mut S| nap(D)) }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.rx.recv().is_ok() }\n",
            "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }).run() }\n",
        ));
        assert_eq!(findings.len(), 3, "{findings:#?}");
        assert!(findings[0].starts_with("3:32 `std::fs::read_to_string` waits in this view"), "{findings:#?}");
        assert!(findings[1].starts_with("3:84 `std::thread::sleep` waits in this handler"), "{findings:#?}");
        assert!(findings[2].starts_with("4:58 `Receiver::recv` waits in this poll hook"), "{findings:#?}");
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    #[test]
    fn a_helper_does_not_hide_it() {
        let (findings, _) = found(concat!(
            "fn view() -> El { row().on_press(|s: &mut S| s.load()) }\n",
            "impl S { fn load(&mut self) { self.text = read_settings(); } }\n",
            "fn read_settings() -> String { std::process::Command::new(\"cat\").arg(\"x\").output().ok(); String::new() }\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(
            findings[0]
                .starts_with("1:48 `S::load`, which calls `read_settings`, which calls `std::process::Command::output` (a.rs:3:75), waits"),
            "{findings:#?}"
        );
    }

    /// The fixes simee made: on a thread, or `try_recv`. Another crate's `fs`, and an awaited `recv`.
    #[test]
    fn work_done_elsewhere_is_not_a_finding() {
        let (findings, not_read) = found(concat!(
            "use tokio::fs;\n",
            "fn view() -> El { row().on_press(|s: &mut S| { std::thread::spawn(|| std::fs::read(\"a\")); s.rx.try_recv(); }) }\n",
            "fn other() -> El { let _ = fs::read(\"a\"); let f = async { rx.recv().await }; row() }\n",
            "fn not_a_place() { std::fs::read(\"a\"); }\n",
            "#[test] fn t() -> El { std::fs::read(\"a\"); row() }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    /// A closure given to a method that keeps it, and a name two functions share: said, not guessed.
    #[test]
    fn what_cannot_be_followed_is_said() {
        let (findings, not_read) = found(concat!(
            "fn view() -> El { row().on_press(|s: &mut S, tx: &mut Tx| tx.later(move |s| std::fs::write(\"a\", \"b\"))) }\n",
            "fn h() -> El { save(); row() }\n",
            "mod a { pub fn save() { std::fs::write(\"a\", \"b\"); } }\n",
            "mod b { pub fn save() {} }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 2, "{not_read:#?}");
        assert!(not_read[0].starts_with("1:68 a closure given to `later` reaches `std::fs::write` (a.rs:1:77)"), "{not_read:?}");
        assert!(not_read[1].starts_with("2:16 `save` isn't followed: 2 functions"), "{not_read:?}");
    }

    #[test]
    fn a_mark_silences_one_site_and_one_in_a_helper_silences_every_path() {
        let (findings, _) = found(concat!(
            "fn view() -> El {\n",
            "    // render-ok(blocking-in-frame): a 1 KB file, read once\n",
            "    let t = std::fs::read(\"a\");\n",
            "    let u = std::fs::read(\"b\"); // render-ok(blocking-in-frame)\n",
            "    helper();\n",
            "    row()\n",
            "}\n",
            "fn helper() { std::fs::read(\"c\"); } // render-ok(blocking-in-frame): on purpose\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(findings[0].starts_with("4:13 `render-ok(blocking-in-frame)` needs a reason"), "{findings:#?}");
    }

    /// Above its attributes, between them, in its docs or on its line: a mark on a `fn` holds for every call that waits in
    /// its body, closures and all.
    #[test]
    fn a_mark_on_a_fn_silences_every_wait_in_it() {
        let body = "{\n    std::fs::read(\"a\");\n    let w = || std::fs::read(\"b\");\n    w();\n    xs.for_each(|x| nap(x));\n}\n";
        let mark = "// render-ok(blocking-in-frame): only when traced";
        for head in [
            format!("{mark}\nfn helper() "),
            format!("{mark}\n// and more words\n/// Docs.\n#[inline]\npub(crate) fn helper() "),
            format!("/// Docs.\n#[inline]\n{mark}\nfn helper() "),
            format!("/{mark}\n/** More. */\nfn helper() "),
            format!("#[inline]\nfn helper() // {mark}\n"),
        ] {
            let text = format!("use std::thread::sleep as nap;\nfn view() -> El {{ helper(); row() }}\n{head}{body}");
            // A mark that silences nothing is a finding too.
            let (report, _) = check_text(&text);
            assert!(report.findings.is_empty(), "{text}: {:#?}", report.findings);
        }
        // A method, and a view itself.
        let (report, _) = check_text(&format!(
            "impl S {{\n{mark}\nfn go(&self) {{\n self.rx.recv();\n}}\n}}\n{mark}\nfn view(s: &S) -> El {{\n std::fs::read(\"a\");\n s.go();\n row()\n}}\n"
        ));
        assert!(report.findings.is_empty(), "{:#?}", report.findings);
    }

    /// It holds for no function it calls, nor for a `fn` inside it, and a blank line parts it from the `fn`.
    #[test]
    fn a_mark_on_a_fn_holds_for_nothing_else() {
        let mark = "// render-ok(blocking-in-frame): on purpose";
        let view = "fn view() -> El { helper(); row() }\n";
        for (text, site) in [
            (format!("{mark}\nfn helper() {{\n load();\n}}\nfn load() {{ std::fs::read(\"a\"); }}\n"), "a.rs:6:13"),
            (format!("{mark}\nfn helper() {{\n fn load() {{ std::fs::read(\"a\"); }}\n load();\n}}\n"), "a.rs:4:14"),
            (format!("{mark}\n\nfn helper() {{\n std::fs::read(\"a\");\n}}\n"), "a.rs:5:2"),
        ] {
            let (report, _) = check_text(&format!("{view}{text}"));
            let said: Vec<_> = report.findings.iter().map(|f| (f.rule, f.message.as_str())).collect();
            assert_eq!(said.len(), 2, "{text}: {said:#?}");
            assert!(said[0].0 == super::RULE && said[0].1.contains(site), "{text}: {said:#?}");
            assert!(said[1].0 == marks::MARK && said[1].1.contains("silences nothing"), "{text}: {said:#?}");
        }
    }

    /// One finding asks for the reason, however many calls wait.
    #[test]
    fn a_mark_on_a_fn_needs_a_reason() {
        let (findings, _) = found(concat!(
            "fn view() -> El { helper(); row() }\n// render-ok(blocking-in-frame)\n",
            "pub fn helper() {\n std::fs::read(\"a\");\n std::fs::read(\"b\");\n}\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(findings[0].starts_with("3:5 `render-ok(blocking-in-frame)` needs a reason"), "{findings:#?}");
    }

    /// Those of the functions it calls too, each once, and none that has a mark.
    #[test]
    fn a_finding_names_every_wait_it_reaches() {
        let (findings, _) = found(concat!(
            "fn view() -> El { helper(); row() }\n",
            "fn helper() { load(); load(); std::fs::read(\"a\"); save(); helper(); }\n",
            "fn load() { std::fs::write(\"a\", \"b\"); }\n",
            "fn save() { std::fs::copy(\"a\", \"b\"); } // render-ok(blocking-in-frame): on purpose\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(findings[0].starts_with("1:19 `helper`, which calls `std::fs::read` (a.rs:2:31), waits"), "{findings:#?}");
        assert!(findings[0].ends_with("`poll`; and 1 more call that waits: `std::fs::write` (a.rs:3:13)"), "{findings:#?}");

        let many = "std::fs::read(\"a\"); ".repeat(super::NAMED + 3);
        let (findings, _) = found(&format!("fn view() -> El {{ helper(); row() }}\nfn helper() {{ {many}}}\n"));
        assert!(findings[0].contains("; and 22 more calls that wait: "), "{findings:#?}");
        assert!(findings[0].ends_with(" and 2 not named here"), "{findings:#?}");
        assert_eq!(findings[0].matches("std::fs::read").count(), super::NAMED + 1, "{findings:#?}");
    }

    /// Each function of a cycle reaches what the others do. From [`super::COUNTED`] functions on, the count is a bound.
    #[test]
    fn the_count_holds_round_a_cycle_and_has_an_end() {
        for (n, count) in [(8, "; and 7 more calls"), (super::COUNTED + 50, "; and at least 99 more calls")] {
            let mut text = String::new();
            for i in 0..n {
                let next = (i + 1) % n;
                text.push_str(&format!("fn f{i}() {{ f{next}(); std::fs::read(\"a\"); }}\nfn v{i}() -> El {{ f{i}(); row() }}\n"));
            }
            let (findings, _) = found(&text);
            assert_eq!(findings.len(), n);
            assert!(findings.iter().all(|f| f.contains(count)), "{findings:#?}");
        }
    }

    /// Calling an `async fn` only makes its future: the runtime it is given to runs it.
    #[test]
    fn an_async_fn_is_not_run_by_its_call() {
        let (findings, not_read) = found(concat!(
            "async fn load() -> String { std::fs::read_to_string(\"a\").unwrap() }\n",
            "fn view() -> El { row().on_press(|s: &mut S| { rt().spawn(load()); let f = load(); }) }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    /// A closure's parameter, a `let` and a parameter that has a function's name hide what had the name before.
    #[test]
    fn a_name_bound_again_is_another() {
        let of = concat!(
            "impl State { fn label(&self) -> u8 { std::fs::read(\"a\"); 1 } }\n",
            "impl Row { fn label(&self) -> u8 { 1 } }\n",
            "fn load() { std::fs::read(\"a\"); }\n",
        );
        for (body, findings_, not_read_) in [
            ("fn v(s: &State) -> El { s.rows.iter().map(|s| s.label()).sum(); row() }", 0, 1),
            ("fn v(s: &State) -> El { let s = Row { n: 1 }; s.label(); row() }", 0, 0),
            ("fn v(s: &State) -> El { let s: &Row = first(); s.label(); row() }", 0, 0),
            ("fn v(s: &State) -> El { for s in rows() { s.label(); } row() }", 0, 1),
            ("fn v(s: &State) -> El { if let Some(s) = first() { s.label(); } row() }", 0, 1),
            ("fn v(load: impl Fn()) -> El { load(); row() }", 0, 0),
            // The name is the state's again after the block, and `&*s` is still the state.
            ("fn v(s: &State) -> El { { let s = Row { n: 1 }; } s.label(); row() }", 1, 0),
            ("fn v(s: &State) -> El { let s = &*s; s.label(); row() }", 1, 0),
        ] {
            let (findings, not_read) = found(&format!("{of}{body}\n"));
            assert_eq!((findings.len(), not_read.len()), (findings_, not_read_), "{body}: {findings:#?} {not_read:#?}");
        }
    }

    /// 2 to the 64th ways lead to the call that waits: one is enough, the shortest.
    #[test]
    fn many_ways_to_one_call_are_read_once() {
        let mut text = String::from("fn view() -> El { f0(); row() }\nfn f64() { std::fs::read(\"a\"); }\n");
        for i in 0..64 {
            text.push_str(&format!("fn f{i}() {{ f{0}(); f{0}(); }}\n", i + 1));
        }
        let (findings, _) = found(&text);
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert_eq!(findings[0].matches("which calls").count(), 65, "{findings:#?}");
    }

    /// Whichever function of a cycle is read first, each view that enters it is told.
    #[test]
    fn a_cycle_hides_nothing() {
        let (findings, _) = found(concat!(
            "fn a(n: u8) { b(n); std::thread::sleep(D); }\n",
            "fn b(n: u8) { if n > 0 { a(n - 1); } }\n",
            "fn view_a() -> El { a(1); row() }\n",
            "fn view_b() -> El { b(1); row() }\n",
        ));
        assert_eq!(findings.len(), 2, "{findings:#?}");
        assert!(findings[1].starts_with("4:21 `b`, which calls `a`, which calls `std::thread::sleep`"), "{findings:#?}");
    }

    #[test]
    fn a_function_given_by_its_name_is_called() {
        let (findings, not_read) = found(concat!(
            "fn load(p: &str) -> String { std::fs::read_to_string(p).unwrap() }\n",
            "fn view() -> El { paths().map(load); path().and_then(std::fs::read); path().map_or(load, Some); row() }\n",
            "fn other(tx: &mut Tx) -> El { tx.later(load); std::thread::spawn(load); row() }\n",
        ));
        assert_eq!(findings.len(), 2, "{findings:#?}");
        assert!(findings[0].starts_with("2:31 `load`, which calls `std::fs::read_to_string` (a.rs:1:30), waits"), "{findings:#?}");
        assert!(findings[1].starts_with("2:54 `std::fs::read` waits"), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:#?}");
        assert!(not_read[0].starts_with("3:40 `load`, given to `later`, reaches `std::fs::read_to_string`"), "{not_read:#?}");
    }

    /// `(text, findings, not read)`.
    fn each(cases: &[(&str, usize, usize)]) {
        for (text, findings_, not_read_) in cases {
            let (findings, not_read) = found(text);
            assert_eq!((findings.len(), not_read.len()), (*findings_, *not_read_), "{text}: {findings:#?} {not_read:#?}");
        }
    }

    /// Another crate's function or type isn't the tree's of the same name, which waits.
    #[test]
    fn another_crates_name_is_not_the_trees() {
        each(&[
            ("use other::load;\nfn v() -> El { load(); row() }\nmod cli { fn load() { std::fs::read(\"a\"); } }\n", 0, 0),
            ("use other::store;\nfn v() -> El { store::open(); row() }\nmod db { pub fn open() { std::fs::read(\"a\"); } }\n", 0, 0),
            ("fn v() -> El { other::open(); row() }\nfn open() { std::fs::read(\"a\"); }\n", 0, 0),
            ("use other::Store;\nfn v() -> El { Store::open(); row() }\nmod db { fn open() { std::fs::read(\"a\"); } }\n", 0, 0),
            ("fn v() -> El { Store::open(); row() }\nstruct Store;\nfn open() { std::fs::read(\"a\"); }\n", 0, 0),
            (
                "use other::Store;\nfn v(s: &Store) -> El { Store::open(); s.save(); row() }\n\
                 mod db { struct Store; impl Store { fn open() { std::fs::read(\"a\"); } fn save(&self) { std::fs::read(\"a\"); } } }\n",
                0,
                0,
            ),
            // The tree gives that very type a method.
            (
                "use other::Store;\nfn v(s: &Store) -> El { s.save(); row() }\nimpl Save for Store { fn save(&self) { std::fs::read(\"a\"); } }\n",
                0,
                1,
            ),
            ("use rune::*;\nfn v() -> El { load(); row() }\nmod cli { fn load() { std::fs::read(\"a\"); } }\n", 0, 0),
            ("use rune::*;\nuse cli::*;\nfn v() -> El { load(); row() }\nmod cli { fn load() { std::fs::read(\"a\"); } }\n", 0, 0),
            ("fn v() -> El { Store::open(); row() }\nfn open() { std::fs::read(\"a\"); }\n", 0, 0),
            ("use rune::El;\nmod fs { pub fn read(p: &str) {} }\nfn v() -> El { fs::read(\"a\"); row() }\nmod b { use std::fs; }\n", 0, 0),
            // Given by its name.
            ("use other::save;\nfn v() -> El { row().on_press(save) }\nmod cli { fn save(s: &mut S) { std::fs::read(\"a\"); } }\n", 0, 0),
        ]);
    }

    /// Two types of one name, each with its own methods.
    #[test]
    fn two_types_of_one_name_are_told_apart() {
        let two = "mod a { pub struct Store; impl Store { pub fn new() -> Store { Store } pub fn save(&self) { self.flush() } fn flush(&self) { std::fs::read(\"a\"); } } }\n\
                   mod b { pub struct Store; impl Store { pub fn new() -> Store { Self::make() } fn make() -> Store { Store } pub fn save(&self) {} fn flush(&self) {} } }\n";
        each(&[
            (&format!("use a::Store;\nfn v(s: &Store) -> El {{ s.save(); row() }}\n{two}"), 1, 0),
            (&format!("use b::Store;\nfn v(s: &Store) -> El {{ Store::new(); s.save(); row() }}\n{two}"), 0, 0),
            (&format!("fn v(s: &Store) -> El {{ s.save(); row() }}\n{two}"), 0, 1),
        ]);
    }

    /// The tree's own functions are found through its modules and what they hand on.
    #[test]
    fn the_trees_own_functions_are_found_through_its_modules() {
        let db = "mod db { pub use self::file::load; pub mod file { pub fn load() { std::fs::read(\"a\"); } } }\n";
        for (import, call) in [
            ("use db::load;", "load()"),
            ("use crate::db::file::load as get;", "get()"),
            ("use self::db::{self as d};", "d::file::load()"),
            ("use db::*;", "load()"),
            ("", "crate::db::load()"),
            ("", "db::file::load()"),
        ] {
            each(&[(&format!("{import}\nfn v() -> El {{ {call}; row() }}\n{db}"), 1, 0)]);
        }
        each(&[
            (
                "use rune::*;\nuse file::*;\nuse db::*;\nfn v() -> El { load(); row() }\nmod db { pub mod file { pub fn load() { std::fs::read(\"a\"); } } }\n",
                1,
                0,
            ),
            ("mod ui { use super::*; fn v() -> El { load(); row() } }\nfn load() { std::fs::read(\"a\"); }\n", 1, 0),
            // No `use` brings it in: said.
            ("fn v() -> El { load(); row() }\nmod cli { pub fn load() { std::fs::read(\"a\"); } }\n", 0, 1),
            (
                "use missing::*;\nuse self::gone::*;\nfn v() -> El { load(); row() }\nmod cli { pub fn load() { std::fs::read(\"a\"); } }\n",
                0,
                1,
            ),
        ]);
    }

    #[test]
    fn an_awaited_recv_does_not_wait_here() {
        each(&[("fn v() -> El { rx.recv().await; h.join().await; row() }\n", 0, 0), ("fn v() -> El { rx.recv(); row() }\n", 1, 0)]);
    }

    /// A type parameter may have the name of a type of the tree's.
    #[test]
    fn a_type_parameter_is_no_type() {
        each(&[
            ("struct T; impl T { fn load(&self) { std::fs::read(\"a\"); } }\nfn v<T: Load>(t: &T) -> El { t.load(); row() }\n", 0, 1),
            ("struct T; impl T { fn load(&self) { std::fs::read(\"a\"); } }\nfn v(t: &T) -> El { t.load(); row() }\n", 1, 0),
        ]);
    }
}
