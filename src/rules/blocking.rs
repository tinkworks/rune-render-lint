//! `blocking-in-frame`: a call that waits on a file, a process, a channel, the network or a clock, in a view, a poll hook
//! or a handler, all of which run on the UI thread while a frame waits. simee#1527 called an API this way when a page
//! opened.
//!
//! The calls are the standard library's, known by their path through the file's `use` items; one of the tree's own
//! functions called there is followed, so that a helper doesn't hide one. What can't be followed is said.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, ExprClosure, Pat};

use super::{Callee, Context, ELSEWHERE, INLINE, List, NotRead, Report, Stands, called_name, is_called, where_};
use crate::cfg::Cfg;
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

/// One way from the function `from` to a call that waits: at `site`, by that call or through another function.
struct Way {
    from: usize,
    site: Site,
    by: By,
    /// The builds that have it: what everything on it stands under.
    under: Cfg,
}

enum By {
    Call(String),
    /// The way on from the function called, by its place in [`Ways::all`].
    Way(usize),
}

/// The ways from the functions of the tree to calls that wait.
#[derive(Default)]
struct Ways {
    all: Vec<Way>,
    /// For each function that has some, those that count: one of the shortest, and more only where another build has one
    /// that these don't cover.
    of: HashMap<usize, Vec<usize>>,
}

impl Ways {
    /// Adds a way, unless no build has it or those of its function cover it.
    fn add(&mut self, way: Way) -> Option<usize> {
        let known = self.of.get(&way.from).map_or(&[][..], Vec::as_slice);
        if known.iter().any(|&w| way.under.implies(&self.all[w].under)) || !way.under.can_hold() {
            return None;
        }
        let id = self.all.len();
        let mut counts: Vec<usize> = known.iter().copied().filter(|&w| !self.all[w].under.implies(&way.under)).collect();
        counts.push(id);
        self.of.insert(way.from, counts);
        self.all.push(way);
        Some(id)
    }

    /// Whether nothing found since covers the way `id`.
    fn counts(&self, id: usize) -> bool {
        self.of(self.all[id].from).contains(&id)
    }

    fn of(&self, f: usize) -> &[usize] {
        self.of.get(&f).map_or(&[], Vec::as_slice)
    }
}

/// A call that waits, as reached from a call site.
struct Hit {
    /// `std::fs::read`.
    what: String,
    /// Where it is called.
    at: Site,
    /// The functions of the tree it is reached through, the first called first. Empty when it is called right there.
    via: Vec<String>,
    under: Cfg,
}

struct Rule<'c, 'a> {
    cx: &'c Context<'a>,
    /// What each function that a place may reach does.
    events: BTreeMap<usize, Vec<Event>>,
    /// The lists of functions that calls may be any of.
    lists: BTreeSet<List>,
    /// The first function of each list that reaches a call that waits, once [`Rule::find_reach`] is done.
    first: HashMap<List, usize>,
    ways: Ways,
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    let mut rule = Rule { cx, events: BTreeMap::new(), lists: BTreeSet::new(), first: HashMap::new(), ways: Ways::default() };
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
            if let Event::Waits { site, .. } | Event::Calls { site, .. } = e {
                for hit in rule.hits(e) {
                    cx.report(out, RULE, site.clone(), hit.under.clone(), message(cx, *kind, &hit));
                }
            }
        }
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
    /// function is done when no way is left that another build has.
    fn find_reach(&mut self, out: &mut Report) {
        let cx = self.cx;
        // A call that is right on purpose is so wherever it is reached from.
        let mut open = |site: &Site| match cx.marks.at(RULE, site) {
            Some(Said::Silenced) => false,
            Some(Said::NoReason) => {
                out.findings.push(super::Finding { rule: RULE, site: site.clone(), under: None, message: marks::no_reason(RULE) });
                false
            }
            None => true,
        };
        let mut callers: HashMap<usize, Vec<(usize, &Site)>> = HashMap::new();
        let mut done = VecDeque::new();
        for (&f, events) in &self.events {
            for e in events {
                match e {
                    Event::Calls { site, to } => callers.entry(*to).or_default().push((f, site)),
                    Event::Waits { site, what } if open(site) => {
                        let by = By::Call(what.clone());
                        done.extend(self.ways.add(Way { from: f, site: site.clone(), by, under: cx.index.cfgs.at(site) }));
                    }
                    _ => {}
                }
            }
        }
        while let Some(way) = done.pop_front() {
            if !self.ways.counts(way) {
                continue;
            }
            let Way { from: to, under, .. } = &self.ways.all[way];
            let (to, under) = (*to, under.clone());
            for &(f, site) in callers.get(&to).into_iter().flatten() {
                cx.budget.tick();
                if open(site) {
                    let under = cx.index.cfgs.at(site).and(&under);
                    done.extend(self.ways.add(Way { from: f, site: site.clone(), by: By::Way(way), under }));
                }
            }
        }
        // Only functions that run where they are called were read, so no other has a way.
        let first = |list: &List| Some((*list, *cx.candidates(*list).iter().find(|&&f| !self.ways.of(f).is_empty())?));
        self.first = self.lists.iter().filter_map(first).collect();
    }

    /// The calls that wait that `e` is or reaches: one, or one for each of the builds that wait in different ways.
    fn hits(&self, e: &Event) -> Vec<Hit> {
        let under = |site: &Site| self.cx.index.cfgs.at(site);
        match e {
            Event::Waits { site, what } => vec![Hit { what: what.clone(), at: site.clone(), via: Vec::new(), under: under(site) }],
            Event::Calls { site, to } => {
                let here = under(site);
                let mut hits: Vec<Hit> = Vec::new();
                for &way in self.ways.of(*to) {
                    let under = here.and(&self.ways.all[way].under);
                    // What this site stands under may leave no difference between two ways.
                    if under.can_hold() && !hits.iter().any(|h| under.implies(&h.under)) {
                        hits.push(self.follow(way, under));
                    }
                }
                hits
            }
            Event::Unsure { candidates, .. } => {
                let way = self.first.get(candidates).and_then(|&f| self.ways.of(f).first());
                way.map(|&w| self.follow(w, self.ways.all[w].under.clone())).into_iter().collect()
            }
            Event::Kept { events, .. } => events.iter().map(|e| self.hits(e)).find(|h| !h.is_empty()).unwrap_or_default(),
            Event::NotRead { .. } | Event::OutOfSight(_) => Vec::new(),
        }
    }

    /// Where `way` leads.
    fn follow(&self, mut way: usize, under: Cfg) -> Hit {
        let mut via = Vec::new();
        loop {
            self.cx.budget.tick();
            let Way { from, site, by, .. } = &self.ways.all[way];
            via.push(self.cx.tree.functions.get(*from).map_or_else(String::new, crate::places::function_name));
            match by {
                By::Call(what) => return Hit { what: what.clone(), at: site.clone(), via, under },
                By::Way(next) => way = *next,
            }
        }
    }

    /// Says what `events` leave unread.
    fn say(&self, events: &[Event], out: &mut Report, out_of_sight: &mut BTreeSet<Site>) {
        let tree = self.cx.tree;
        for e in events {
            let (site, why) = match (e, self.hits(e).into_iter().next()) {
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
            Callee::PerBuild { functions, .. } => {
                let all = self.cx.per_build(functions, &site).into_iter().filter(|(to, _)| runs_here(self.cx, *to));
                self.events.extend(all.map(|(to, _)| Event::Calls { site: site.clone(), to }));
            }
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
            self.events.push(Event::Waits { site, what });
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
            self.events.push(Event::Waits { site, what: what.to_string() });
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

    /// Each finding as `line (cfg)`.
    fn under(text: &str) -> Vec<String> {
        let (report, _) = check_text(text);
        assert!(report.not_read.is_empty(), "{text}: {:#?}", report.not_read);
        let cfg = |f: &super::super::Finding| f.under.as_ref().map_or_else(String::new, |c| format!(" ({c})"));
        report.findings.iter().map(|f| format!("{}{}", f.site.line, cfg(f))).collect()
    }

    const WAIT: &str = "{ std::fs::read(\"a\"); }";

    /// Two functions of one name that no build has both of are followed, and a finding says which build it is in.
    #[test]
    fn a_function_written_once_for_each_build_is_followed() {
        let twin = |a: &str, b: &str| format!("#[cfg(d)] fn t() {a}\n#[cfg(not(d))] fn t() {b}\n");
        assert_eq!(under(&format!("fn v() -> El {{ t(); row() }}\n{}", twin(WAIT, "{}"))), ["1 (d)"]);
        assert_eq!(under(&format!("fn v() -> El {{ t(); row() }}\n{}", twin("{}", WAIT))), ["1 (not(d))"]);
        // Both wait: each is told.
        assert_eq!(under(&format!("fn v() -> El {{ t(); row() }}\n{}", twin(WAIT, WAIT))), ["1 (d)", "1 (not(d))"]);
        // By way of a function, and given by its name.
        assert_eq!(under(&format!("fn v() -> El {{ u(); row() }}\nfn u() {{ t() }}\n{}", twin(WAIT, "{}"))), ["1 (d)"]);
        assert_eq!(under(&format!("fn v() -> El {{ row().on_press(t) }}\n{}", twin(WAIT, "{}"))), ["2 (d)"]);
        // A method, by the `cfg` of its `impl`.
        let methods = format!("struct S;\n#[cfg(d)] impl S {{ fn t(&self) {WAIT} }}\n#[cfg(not(d))] impl S {{ fn t(&self) {{}} }}\n");
        assert_eq!(under(&format!("fn v(s: &S) -> El {{ s.t(); S::t(s); row() }}\n{methods}")), ["1 (d)", "1 (d)"]);
        // Systems.
        let os = format!("#[cfg(target_os = \"macos\")] fn t() {WAIT}\n#[cfg(target_os = \"linux\")] fn t() {{}}\n");
        assert_eq!(under(&format!("fn v() -> El {{ t(); row() }}\n{os}")), ["1 (target_os = \"macos\")"]);
    }

    /// Where one build may have both, or only the name is known, which is called can't be told, as before.
    #[test]
    fn functions_that_one_build_may_have_both_of_are_not_followed() {
        each(&[
            ("fn v() -> El { t(); row() }\n#[cfg(a)] fn t() { std::fs::read(\"a\"); }\n#[cfg(b)] fn t() {}\n", 0, 1),
            ("fn v() -> El { t(); row() }\n#[cfg(a)] fn t() { std::fs::read(\"a\"); }\nfn t() {}\n", 0, 1),
            ("fn v() -> El { t(); row() }\nmod m { #[cfg(a)] fn t() { std::fs::read(\"a\"); }\n#[cfg(not(a))] fn t() {} }\n", 0, 1),
        ]);
    }

    #[test]
    fn what_a_wait_stands_under_is_said() {
        for (text, expected) in [
            ("fn v() -> El { #[cfg(d)] std::fs::read(\"a\"); row() }\n", vec!["1 (d)"]),
            ("#[cfg(a)]\nmod m { fn v() -> El { #[cfg(d)] { std::fs::read(\"a\"); } row() } }\n", vec!["2 (all(a, d))"]),
            ("#[cfg(d)] fn v() -> El { #[cfg(d)] t(); row() }\n#[cfg(d)] fn t() { std::fs::read(\"a\"); }\n", vec!["1 (d)"]),
            ("fn v() -> El { #[cfg(not(test))] std::fs::read(\"a\"); row() }\n", vec!["1"]),
            ("fn v() -> El { #[cfg(test)] std::fs::read(\"a\"); row() }\n", vec!["1"]),
            // What every build does is said, also when a build's own way there comes first.
            ("fn v() -> El { t(); row() }\nfn t() { #[cfg(d)] std::fs::read(\"a\"); u() }\nfn u() { std::fs::read(\"a\"); }\n", vec!["1"]),
            // No build goes this way, and another does go the longer one.
            (
                "fn v() -> El { #[cfg(d)] t(); row() }\nfn t() { #[cfg(not(d))] std::fs::read(\"a\"); #[cfg(e)] u() }\nfn u() { std::fs::read(\"a\"); }\n",
                vec!["1 (all(d, e))"],
            ),
            ("fn v() -> El { #[cfg(d)] t(); row() }\nfn t() { #[cfg(not(d))] std::fs::read(\"a\"); }\n", vec![]),
        ] {
            assert_eq!(under(text), expected, "{text}");
        }
    }
}
