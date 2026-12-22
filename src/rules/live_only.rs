//! `live-only-queues-work`: a handler that calls `Tx::live_only` and changes state that `poll` reads, without asking for
//! a poll. Rune runs `poll` again after an ordinary handler, but not after a live-only one: `Tx::request_poll` "Ask[s]
//! for `poll` to run again for work queued in state", from "a handler—including a `Tx::live_only` handler"
//! (anomalyco/rune `crates/rune-el/src/el/tx.rs`). Without it the work waits for the next event, as in simee#41.
//!
//! A handler asks with `request_poll`, `wake_after` or `wake_at`, on any receiver. State is the handler's first
//! parameter (`self` for a method); a change is an assignment to one of its fields, or a `push`, `insert`, `extend` or
//! `append` on one. What `poll` reads is every field of its first parameter it names. The tree's own functions the state
//! or the `Tx` are handed to are followed, in the handler and in `poll`.

use std::collections::{BTreeSet, HashMap, HashSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, ExprClosure};

use super::{Callee, Context, INLINE, NotRead, Report};
use crate::places::Kind;
use crate::syntax::{Body, Site, names, pat_name, type_name};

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

/// How deep calls are followed.
const DEPTH: usize = 8;

/// What a body does with the state and the `Tx` it is given.
#[derive(Clone, Debug, Default)]
struct Uses {
    /// The state's fields it names.
    reads: BTreeSet<String>,
    /// The state's fields a function it may call names: one of several of a name.
    maybe_reads: BTreeSet<String>,
    /// The state's fields it changes, each where, in the body read first.
    changes: Vec<(String, Site)>,
    /// The state's fields a method out of sight is called on, which may change them, each where and why.
    maybe: Vec<(String, Site, String)>,
    /// Where it calls `live_only`, in the body read first.
    live_only: Vec<Site>,
    /// Whether it asks for a poll.
    asks: bool,
    /// Where it hands the state to code out of sight, and why that can't be followed.
    state_out: Vec<(Site, String)>,
    /// Where it hands a `Tx` to code out of sight.
    tx_out: Vec<(Site, String)>,
}

impl Uses {
    /// Adds what a call at `site` does.
    fn add_call(&mut self, site: &Site, other: Uses) {
        self.reads.extend(other.reads);
        self.maybe_reads.extend(other.maybe_reads);
        self.changes.extend(other.changes.into_iter().map(|(f, _)| (f, site.clone())));
        self.maybe.extend(other.maybe.into_iter().map(|(f, _, why)| (f, site.clone(), why)));
        self.live_only.extend(other.live_only.into_iter().map(|_| site.clone()));
        self.asks |= other.asks;
        self.state_out.extend(other.state_out.into_iter().map(|(_, why)| (site.clone(), why)));
        self.tx_out.extend(other.tx_out.into_iter().map(|(_, why)| (site.clone(), why)));
    }
}

/// A name in a body that stands for the state, or for one of its fields.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Root {
    State,
    Field(String),
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    // What every poll hook reads, and why that may not be all of it.
    let mut reads = BTreeSet::new();
    let mut maybe_reads = BTreeSet::new();
    let mut unread: Vec<String> = cx
        .places
        .out_of_sight
        .iter()
        .filter(|o| o.kind == Kind::Poll)
        .map(|o| format!("the poll hook `{}` at {} is out of sight", o.written, Site::from_place(&o.place).show(cx.tree)))
        .collect();
    let polls: Vec<_> = cx.places.found.iter().filter(|p| p.kind == Kind::Poll).collect();
    for p in &polls {
        let Some(body) = cx.index.body(&p.place) else {
            unread.push(format!("the code of the poll hook at {} wasn't found", Site::from_place(&p.place).show(cx.tree)));
            continue;
        };
        let uses = read_body(cx, p.place.file, body, cx.around(&p.place), &[(0, Root::State)], &mut Vec::new());
        reads.extend(uses.reads);
        maybe_reads.extend(uses.maybe_reads);
        let handed = uses.state_out.into_iter().map(|(site, why)| format!("`poll` hands its state on at {}: {why}", site.show(cx.tree)));
        unread.extend(handed);
    }
    if polls.is_empty() && unread.is_empty() {
        // No poll hook: no work waits for one.
        return;
    }
    for h in cx.places.found.iter().filter(|p| p.kind == Kind::Handler) {
        let Some(body) = cx.index.body(&h.place) else { continue };
        let uses = read_body(cx, h.place.file, body, cx.around(&h.place), &[(0, Root::State)], &mut Vec::new());
        let Some(live_only) = uses.live_only.first() else { continue };
        if uses.asks {
            continue;
        }
        let why = |why: String| NotRead { rule: RULE, site: live_only.clone(), why };
        let read = |f: &String| reads.contains(f);
        if let Some((field, at)) = uses.changes.iter().find(|(f, _)| read(f)) {
            if let Some((handed, how)) = uses.tx_out.first() {
                let at = handed.show(cx.tree);
                out.not_read.push(why(format!(
                    "this live-only handler changes `{field}`, which `poll` reads, and hands its `Tx` on at {at}, which may ask for a poll: {how}"
                )));
            } else {
                let message = format!(
                    "this handler calls `live_only` and changes `{field}` ({}), which `poll` reads, but doesn't ask for a poll: \
                     the work waits for the next event; call `tx.request_poll()` beside `tx.live_only()`",
                    at.show(cx.tree)
                );
                cx.report(out, RULE, live_only.clone(), message);
            }
        } else if let Some((field, at)) = uses.changes.iter().find(|(f, _)| maybe_reads.contains(f)) {
            out.not_read.push(why(format!(
                "this live-only handler changes `{field}` ({}), which a function `poll` may call reads; which it calls can't be told",
                at.show(cx.tree)
            )));
        } else if let Some((field, at, how)) = uses.maybe.iter().find(|(f, _, _)| read(f)) {
            out.not_read
                .push(why(format!("this live-only handler may change `{field}` at {}, which `poll` reads: {how}", at.show(cx.tree))));
        } else if let (Some((field, at)), Some(poll)) = (uses.changes.first(), unread.first()) {
            out.not_read.push(why(format!(
                "this live-only handler changes `{field}` ({}), and whether `poll` reads it can't be seen: {poll}",
                at.show(cx.tree)
            )));
        } else if let Some((at, how)) = uses.state_out.first() {
            out.not_read
                .push(why(format!("this live-only handler hands its state on at {}, where it may queue work: {how}", at.show(cx.tree))));
        }
    }
}

/// What `body` does with what its parameters stand for (`roots`, by position; `self` is a method's first) and with its
/// `Tx`. `stack` holds the functions being read, so that a cycle ends.
fn read_body(
    cx: &Context<'_>,
    file: usize,
    body: Body<'_>,
    around: Option<usize>,
    roots: &[(usize, Root)],
    stack: &mut Vec<usize>,
) -> Uses {
    let mut w = Walker {
        cx,
        file,
        around,
        owner: around.and_then(|f| cx.tree.functions.get(f)).and_then(|f| f.owner.clone()),
        roots: HashMap::new(),
        txs: HashSet::new(),
        typed: HashMap::new(),
        uses: Uses::default(),
        stack,
    };
    let generics = body.generics();
    for (i, (name, ty)) in body.params().into_iter().enumerate() {
        let Some(name) = name else { continue };
        if let Some((_, root)) = roots.iter().find(|(at, _)| *at == i) {
            w.roots.insert(name.clone(), root.clone());
        }
        if let Some(ty) = ty.and_then(type_name).filter(|t| !generics.contains(t)) {
            if ty == "Tx" {
                w.txs.insert(name.clone());
            }
            w.typed.insert(name, ty);
        }
    }
    match body {
        Body::Fn(_, block) => w.visit_block(block),
        Body::Closure(c) => w.visit_expr(&c.body),
    }
    w.uses
}

struct Walker<'c, 'a, 's> {
    cx: &'c Context<'a>,
    file: usize,
    around: Option<usize>,
    owner: Option<String>,
    /// The names that stand for the state or one of its fields.
    roots: HashMap<String, Root>,
    /// The names of the `Tx` parameters.
    txs: HashSet<String>,
    typed: HashMap<String, String>,
    uses: Uses,
    stack: &'s mut Vec<usize>,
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

impl Walker<'_, '_, '_> {
    /// What `e` stands for: the state, or the field of it that `e` is or is in (`s.queue`, `s.queue[0].len`, `q` after
    /// `let q = &mut s.queue`).
    fn root(&self, e: &Expr) -> Option<Root> {
        match peel(e) {
            Expr::Path(p) => p.path.get_ident().and_then(|i| self.roots.get(&i.to_string())).cloned(),
            Expr::Field(f) => match self.root(&f.base)? {
                Root::State => match &f.member {
                    syn::Member::Named(n) => Some(Root::Field(n.to_string())),
                    syn::Member::Unnamed(i) => Some(Root::Field(i.index.to_string())),
                },
                field @ Root::Field(_) => Some(field),
            },
            Expr::Index(i) => self.root(&i.expr),
            _ => None,
        }
    }

    fn change(&mut self, e: &Expr, site: Site) {
        if let Some(Root::Field(f)) = self.root(e) {
            self.uses.changes.push((f, site));
        }
    }

    fn is_tx(&self, e: &Expr) -> bool {
        matches!(peel(e), Expr::Path(p) if p.path.get_ident().is_some_and(|i| self.txs.contains(&i.to_string())))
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
            Callee::Tree(f) if self.stack.contains(&f) || self.stack.len() >= DEPTH => return,
            Callee::Tree(f) => {
                let cx = self.cx;
                let Some((function, body)) = cx.tree.functions.get(f).and_then(|g| Some((g, cx.index.body(&g.place)?))) else { return };
                let around = if function.kind == rune_a11y_lint::Kind::Closure { cx.around(&function.place) } else { Some(f) };
                self.stack.push(f);
                let inner = read_body(cx, function.place.file, body, around, &roots, self.stack);
                self.stack.pop();
                self.uses.add_call(&site, inner);
                return;
            }
            Callee::Known => return,
            Callee::Unsure { why, candidates } => {
                let why = format!("`{written}` isn't followed: {why}");
                // Each function it may be: what any of them does may happen.
                let mut any = Uses::default();
                let open: Vec<usize> = candidates.into_iter().filter(|f| !self.stack.contains(f) && self.stack.len() < DEPTH).collect();
                for f in open {
                    let cx = self.cx;
                    let Some((function, body)) = cx.tree.functions.get(f).and_then(|g| Some((g, cx.index.body(&g.place)?))) else {
                        continue;
                    };
                    let around = if function.kind == rune_a11y_lint::Kind::Closure { cx.around(&function.place) } else { Some(f) };
                    self.stack.push(f);
                    let inner = read_body(cx, function.place.file, body, around, &roots, self.stack);
                    self.stack.pop();
                    any.add_call(&site, inner);
                }
                self.uses.maybe_reads.extend(any.reads.into_iter().chain(any.maybe_reads));
                let changed = any.changes.into_iter().map(|(f, _)| f).chain(any.maybe.into_iter().map(|(f, _, _)| f));
                for f in changed.collect::<BTreeSet<_>>() {
                    self.uses.maybe.push((f, site.clone(), why.clone()));
                }
                if !any.state_out.is_empty() {
                    self.uses.state_out.push((site.clone(), why.clone()));
                }
                if hands_tx && (any.asks || !any.tx_out.is_empty()) {
                    self.uses.tx_out.push((site, why));
                }
                return;
            }
            Callee::OutOfSight => format!("`{written}` is out of sight"),
        };
        for (_, root) in roots {
            match root {
                // A field given to code out of sight is read there, and may be changed.
                Root::Field(f) => {
                    self.uses.reads.insert(f.clone());
                    self.uses.maybe.push((f, site.clone(), why.clone()));
                }
                Root::State => self.uses.state_out.push((site.clone(), why.clone())),
            }
        }
        if hands_tx {
            self.uses.tx_out.push((site, why));
        }
    }

    fn arg(&mut self, arg: &Expr, called: &str) {
        match peel(arg) {
            Expr::Closure(c) => self.closure(c, Some(called)),
            e => self.visit_expr(e),
        }
    }

    /// A closure written here, given to `called` if to anything. One that runs then and there is read as part of the
    /// body; a callback kept for later has a state and a `Tx` of its own, and a place is read as itself.
    fn closure(&mut self, c: &ExprClosure, called: Option<&str>) {
        let cx = self.cx;
        let place = cx.index.is_body(self.file, c.span()).and_then(|k| cx.kind(k));
        if called.is_some_and(|n| INLINE.contains(&n)) && place.is_none() {
            self.visit_expr(&c.body);
        }
    }
}

impl<'ast> Visit<'ast> for Walker<'_, '_, '_> {
    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}

    fn visit_expr_closure(&mut self, c: &'ast ExprClosure) {
        self.closure(c, None);
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let Some(init) = &l.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
            // `let q = &mut s.queue;`: `q` is that field.
            if let (Some(name), Some(root)) = (pat_name(&l.pat), self.root(&init.expr)) {
                self.roots.insert(name, root);
            }
        }
    }

    fn visit_expr_for_loop(&mut self, l: &'ast syn::ExprForLoop) {
        self.visit_expr(&l.expr);
        // `for slot in &mut s.slots`: each is in that field.
        if let (Some(name), Some(Root::Field(f))) = (pat_name(&l.pat), self.root(&l.expr)) {
            self.roots.insert(name, Root::Field(f));
        }
        self.visit_block(&l.body);
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(args) = self.cx.index.macro_args(self.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
    }

    fn visit_expr_field(&mut self, f: &'ast syn::ExprField) {
        let field = match (self.root(&f.base), &f.member) {
            (Some(Root::State), syn::Member::Named(n)) => Some(n.to_string()),
            (Some(Root::State), syn::Member::Unnamed(i)) => Some(i.index.to_string()),
            (Some(Root::Field(field)), _) => Some(field),
            (None, _) => None,
        };
        self.uses.reads.extend(field);
        visit::visit_expr_field(self, f);
    }

    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        // A name that stands for a field reads it.
        if let Some(Root::Field(f)) = p.path.get_ident().and_then(|i| self.roots.get(&i.to_string())) {
            self.uses.reads.insert(f.clone());
        }
    }

    fn visit_expr_assign(&mut self, a: &'ast syn::ExprAssign) {
        self.change(&a.left, Site::of(self.file, a.left.span()));
        visit::visit_expr_assign(self, a);
    }

    fn visit_expr_binary(&mut self, b: &'ast syn::ExprBinary) {
        use syn::BinOp as B;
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
        visit::visit_expr_binary(self, b);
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
        let callee = self.cx.path_callee(self.file, &p.path, self.around);
        let all: Vec<&Expr> = c.args.iter().collect();
        self.call(Site::of(self.file, c.func.span()), callee, &all, &names(&p.path).join("::"));
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        let name = m.method.to_string();
        for arg in &m.args {
            self.arg(arg, &name);
        }
        let site = Site::of(self.file, m.method.span());
        if name == "live_only" && m.args.is_empty() {
            self.uses.live_only.push(site);
            return;
        }
        if ASKS.contains(&name.as_str()) {
            self.uses.asks = true;
            return;
        }
        if ADDS.contains(&name.as_str()) {
            self.change(&m.receiver, site);
            return;
        }
        let all: Vec<&Expr> = std::iter::once(&*m.receiver).chain(m.args.iter()).collect();
        let written = format!(".{name}()");
        match self.root(&m.receiver) {
            Some(Root::Field(f)) if READS.contains(&name.as_str()) => {
                self.uses.reads.insert(f);
            }
            // A method of a field, out of sight unless it is the tree's: it reads that field, and may change it.
            Some(Root::Field(f)) => {
                let callee = self.cx.method_callee(&m.receiver, &name, self.owner.as_deref(), &self.typed);
                if matches!(callee, Callee::Tree(_) | Callee::Unsure { .. }) {
                    self.call(site, callee, &all, &written);
                } else {
                    let why = format!("`{written}` isn't followed");
                    self.uses.reads.insert(f.clone());
                    self.uses.maybe.push((f, site.clone(), why.clone()));
                    if all[1..].iter().any(|a| self.is_tx(a)) {
                        self.uses.tx_out.push((site, why));
                    }
                }
            }
            _ => {
                let callee = self.cx.method_callee(&m.receiver, &name, self.owner.as_deref(), &self.typed);
                self.call(site, callee, &all, &written);
            }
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
}
