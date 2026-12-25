//! `pixels-set-in-stream`: Rune's `Pixels::set` in a loop or a poll hook. `set` takes a frame's buffer and drops the one
//! before it, so a stream allocates a whole frame for each one: about 10 MB for a phone's screen (simee#17).
//! `Pixels::replace` gives the old buffer back to be filled again (anomalyco/rune `crates/rune-image/src/pixels/update.rs`).
//!
//! It looks at every function outside tests, not only at the places: a stream is a loop on a thread of its own. A
//! `Pixels` is known by its making (`Pixels::new()`, `Pixels::from_rgba(..)`), a type written `Pixels` (also in an
//! `Arc`, `Rc` or `Box`), a `.clone()` of one, or a struct field whose type is written so. `Pixels` is Rune's when the
//! module's `use` items lead to a `rune` crate, under any name.
//!
//! A `Pixels` made in each round of a loop is no stream. A clone, a borrow or a field is as old as what it is of; the
//! item of a loop is new in each round of that loop. Nor is a set that the loop always leaves after, by `break` or
//! `return`: it runs once (`rounds.rs`).

use rune_a11y_lint::Kind as FnKind;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, Pat};

use super::rounds::{Round, comes_again, is_each};
use super::{Callee, Context, INLINE, NotRead, Report, Stands};
use crate::cfg::Cfg;
use crate::places::Kind;
use crate::scope::Origin;
use crate::syntax::{Body, Scopes, Site, deref_type_path, names, pat_names, unguarded};

pub(crate) const RULE: &str = "pixels-set-in-stream";

/// What a value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Is {
    Pixels,
    Other,
    Unknown,
}

/// When a value was made: in how many loops of the function, and whether that can be seen. When it can't, `depth` is the
/// fewest it can be.
#[derive(Clone, Copy, Debug)]
struct Made {
    depth: usize,
    sure: bool,
}

/// A variable: what it holds, and when that was made.
#[derive(Clone, Copy, Debug)]
struct Var {
    is: Is,
    made: Made,
}

/// The methods that give what they are called on, or what is in it.
const SAME: &[&str] = &[
    "as_deref",
    "as_deref_mut",
    "as_mut",
    "as_ref",
    "borrow",
    "borrow_mut",
    "by_ref",
    "clone",
    "cloned",
    "copied",
    "deref",
    "expect",
    "get",
    "get_mut",
    "iter",
    "iter_mut",
    "lock",
    "unwrap",
    "values",
    "values_mut",
];

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    for f in cx.tree.functions.iter().filter(|f| !f.test && f.kind != FnKind::Closure) {
        let Some((body, at)) = cx.function_at(&f.place).and_then(|f| cx.code(f)) else { continue };
        let mut w = Walker { cx, out: &mut *out, at, names: Scopes::new(), rounds: Vec::new(), in_poll: false };
        w.enter(body, None);
    }
}

struct Walker<'c, 'a, 'o> {
    cx: &'c Context<'a>,
    out: &'o mut Report,
    at: Stands,
    names: Scopes<Var>,
    /// The loops that stand around the code being read, the outermost first.
    rounds: Vec<Round<'a>>,
    /// Whether the code being read runs as part of a poll hook.
    in_poll: bool,
}

impl<'a> Walker<'_, 'a, '_> {
    /// How many loops stand around the code being read.
    fn depth(&self) -> usize {
        self.rounds.len()
    }

    /// Reads a function's or a closure's body, with its parameters. `given` is when what a closure is given was made; a
    /// parameter is older than every loop of its function.
    fn enter(&mut self, body: Body<'a>, given: Option<Made>) {
        let was = self.in_poll;
        let key = match body {
            Body::Fn(sig, block) => (self.at.file, sig.fn_token.span.byte_range().start, block.brace_token.span.close().byte_range().end),
            Body::Closure(c) => {
                let r = c.span().byte_range();
                (self.at.file, r.start, r.end)
            }
        };
        if self.cx.kind(key) == Some(Kind::Poll) {
            self.in_poll = true;
        }
        let made = given.unwrap_or(Made { depth: self.depth(), sure: true });
        self.names.enter();
        match body {
            Body::Fn(..) => {
                for (name, ty) in body.params() {
                    if let Some(name) = name {
                        let is = ty.map_or(Is::Unknown, |t| self.type_is(t));
                        self.names.bind(name, Some(Var { is, made }));
                    }
                }
            }
            Body::Closure(c) => c.inputs.iter().for_each(|p| self.bind(p, None, made)),
        }
        match body {
            Body::Fn(_, block) => self.visit_block(block),
            Body::Closure(c) => self.visit_expr(&c.body),
        }
        self.names.leave();
        self.in_poll = was;
    }

    /// What the type `path`, written in `module`, is. One the tree gives another name can't be told: named, not followed.
    fn path_is(&self, module: usize, path: &[String]) -> Is {
        let modules = &self.cx.index.modules;
        let (mut module, mut path) = (module, path.to_vec());
        // As many steps as a chain of names is ever long.
        for step in 0..16 {
            let is_named = path.last().is_some_and(|l| l == "Pixels");
            let is = |runes: bool| match (is_named, runes) {
                (true, true) if step == 0 => Is::Pixels,
                (true, _) => Is::Unknown,
                (false, _) => Is::Other,
            };
            match modules.origin(module, &path, true) {
                Origin::Foreign(full) => {
                    let named = full.last().is_some_and(|l| l == "Pixels");
                    let runes = full.first().is_some_and(|c| c.starts_with("rune"));
                    return match (named, runes) {
                        (true, true) if step == 0 => Is::Pixels,
                        (true, _) => Is::Unknown,
                        (false, _) => Is::Other,
                    };
                }
                Origin::ForeignGlob(crates) => return is(crates.iter().all(|c| c.starts_with("rune"))),
                Origin::Item(at, name) => match self.cx.index.deref_aliases.get(&(at, name.clone())) {
                    Some(Some(target)) => (module, path) = (at, target.clone()),
                    Some(None) => return Is::Unknown,
                    None => return if name == "Pixels" { Is::Unknown } else { Is::Other },
                },
                Origin::Module(_) | Origin::Missing | Origin::Unknown => return is(false),
            }
        }
        Is::Unknown
    }

    /// What a value of the type `ty` is.
    fn type_is(&self, ty: &syn::Type) -> Is {
        deref_type_path(ty).map_or(Is::Unknown, |path| self.path_is(self.at.module, &path))
    }

    /// What `e` gives.
    fn value_is(&self, e: &Expr) -> Is {
        match e {
            Expr::Paren(p) => self.value_is(&p.expr),
            Expr::Group(g) => self.value_is(&g.expr),
            Expr::Reference(r) => self.value_is(&r.expr),
            Expr::Call(c) => {
                let Expr::Path(p) = &*c.func else { return Is::Unknown };
                let written = names(&p.path);
                match written.as_slice() {
                    [.., of, same] if is_same(of, same) => c.args.first().map_or(Is::Unknown, |a| self.value_is(a)),
                    [type_path @ .., made] if !type_path.is_empty() && self.path_is(self.at.module, type_path) != Is::Other => {
                        if matches!(made.as_str(), "clone" | "new" | "default" | "from_rgba" | "from_rgba_gpu_only" | "from_shared") {
                            self.path_is(self.at.module, type_path)
                        } else {
                            Is::Unknown
                        }
                    }
                    _ => match self.cx.path_callee(self.at.module, &p.path, self.at.around) {
                        Callee::Tree(f) => self.returns(f),
                        Callee::PerBuild { functions, .. } => {
                            let mut all = self.cx.candidates(functions).iter().map(|&f| self.returns(f)).collect::<Vec<_>>();
                            all.dedup();
                            if let [one] = all[..] { one } else { Is::Unknown }
                        }
                        Callee::Known => Is::Other,
                        Callee::Unsure { .. } | Callee::OutOfSight => Is::Unknown,
                    },
                }
            }
            Expr::MethodCall(m) if m.method == "clone" && m.args.is_empty() => self.value_is(&m.receiver),
            Expr::Path(p) => p.path.get_ident().and_then(|i| self.names.get(&i.to_string())).map_or(Is::Unknown, |v| v.is),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.value_is(&u.expr),
            Expr::Field(f) => self.field_is(&f.member),
            Expr::Lit(_)
            | Expr::Struct(_)
            | Expr::Array(_)
            | Expr::Repeat(_)
            | Expr::Tuple(_)
            | Expr::Binary(_)
            | Expr::Range(_)
            | Expr::Closure(_)
            | Expr::Macro(_) => Is::Other,
            _ => Is::Unknown,
        }
    }

    /// What the tree's function `f` returns, by its written return type.
    fn returns(&self, f: usize) -> Is {
        let Some(function) = self.cx.tree.functions.get(f) else { return Is::Unknown };
        match self.cx.index.body(&function.place) {
            Some(Body::Fn(sig, _)) => match &sig.output {
                syn::ReturnType::Default => Is::Other,
                syn::ReturnType::Type(_, ty) => self.type_is(ty),
            },
            _ => Is::Unknown,
        }
    }

    /// What a field of this name is, by the types the tree's structs give it.
    fn field_is(&self, member: &syn::Member) -> Is {
        let syn::Member::Named(name) = member else { return Is::Unknown };
        let Some(types) = self.cx.index.fields.get(&name.to_string()) else { return Is::Unknown };
        // A type that is no path is written as an empty one.
        let mut all = types.iter().map(|(module, path)| if path.is_empty() { Is::Unknown } else { self.path_is(*module, path) });
        let Some(first) = all.next() else { return Is::Unknown };
        if all.all(|is| is == first) { first } else { Is::Unknown }
    }

    /// When the value of `e` was made.
    fn made(&self, e: &Expr) -> Made {
        let now = Made { depth: self.depth(), sure: true };
        match e {
            Expr::Paren(p) => self.made(&p.expr),
            Expr::Group(g) => self.made(&g.expr),
            Expr::Reference(r) => self.made(&r.expr),
            Expr::Unary(u) => self.made(&u.expr),
            Expr::Try(t) => self.made(&t.expr),
            Expr::Field(f) => self.made(&f.base),
            Expr::Index(i) => self.made(&i.expr),
            // A name no binding gives is a constant.
            Expr::Path(p) => {
                p.path.get_ident().and_then(|i| self.names.get(&i.to_string())).map_or(Made { depth: 0, sure: true }, |v| v.made)
            }
            Expr::MethodCall(m) => {
                let of = self.made(&m.receiver);
                Made { sure: of.sure && SAME.contains(&m.method.to_string().as_str()) || of.depth == self.depth(), ..of }
            }
            Expr::Call(c) => {
                let Expr::Path(p) = &*c.func else { return Made { depth: 0, sure: false } };
                match (names(&p.path).as_slice(), c.args.first()) {
                    ([.., of, same], Some(first)) if is_same(of, same) || same == "clone" => self.made(first),
                    _ => match self.cx.path_callee(self.at.module, &p.path, self.at.around) {
                        Callee::Tree(f) if self.gives_reference(f) => Made { depth: 0, sure: false },
                        Callee::PerBuild { functions, .. } if self.cx.candidates(functions).iter().any(|&f| self.gives_reference(f)) => {
                            Made { depth: 0, sure: false }
                        }
                        _ => now,
                    },
                }
            }
            Expr::Lit(_)
            | Expr::Struct(_)
            | Expr::Array(_)
            | Expr::Repeat(_)
            | Expr::Tuple(_)
            | Expr::Binary(_)
            | Expr::Range(_)
            | Expr::Closure(_)
            | Expr::Macro(_) => now,
            _ => Made { depth: 0, sure: false },
        }
    }

    /// When an item of `list` was made, in the body of a loop over it: each round has another, so the item is as old as
    /// the list only when a loop around this one goes over the list again.
    fn item_of(&self, list: Made) -> Made {
        if list.depth + 1 >= self.depth() { Made { depth: self.depth(), sure: true } } else { list }
    }

    /// Whether the tree's function `f` returns a reference, to something made elsewhere.
    fn gives_reference(&self, f: usize) -> bool {
        let body = self.cx.tree.functions.get(f).and_then(|f| self.cx.index.body(&f.place));
        matches!(body, Some(Body::Fn(sig, _)) if matches!(&sig.output, syn::ReturnType::Type(_, ty) if matches!(**ty, syn::Type::Reference(_))))
    }

    /// Binds the names of `pat`, given `value` when it is known, which was made at `made`.
    fn bind(&mut self, pat: &Pat, value: Option<&Expr>, made: Made) {
        match pat {
            Pat::Ident(i) if i.subpat.is_none() => {
                let is = value.map_or(Is::Unknown, |v| self.value_is(v));
                self.names.bind(i.ident.to_string(), Some(Var { is, made }));
            }
            Pat::Type(t) => match &*t.pat {
                Pat::Ident(i) => self.names.bind(i.ident.to_string(), Some(Var { is: self.type_is(&t.ty), made })),
                p => self.bind(p, None, made),
            },
            Pat::Tuple(t) => {
                let values: Option<Vec<&Expr>> = match value {
                    Some(Expr::Tuple(v)) if v.elems.len() == t.elems.len() => Some(v.elems.iter().collect()),
                    _ => None,
                };
                for (i, p) in t.elems.iter().enumerate() {
                    let value = values.as_ref().and_then(|v| v.get(i).copied());
                    let made = value.map_or(made, |v| self.made(v));
                    self.bind(p, value, made);
                }
            }
            Pat::Struct(s) => {
                for f in &s.fields {
                    match &*f.pat {
                        Pat::Ident(i) if i.subpat.is_none() => {
                            let is = self.field_is(&f.member);
                            self.names.bind(i.ident.to_string(), Some(Var { is, made }));
                        }
                        p => self.bind(p, None, made),
                    }
                }
            }
            Pat::Reference(r) => self.bind(&r.pat, None, made),
            Pat::Paren(p) => self.bind(&p.pat, value, made),
            p => {
                // Any other pattern: each name in it holds something that can't be seen.
                for n in pat_names(p) {
                    self.names.bind(n, Some(Var { is: Is::Unknown, made }));
                }
            }
        }
    }

    fn in_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.names.enter();
        f(self);
        self.names.leave();
    }

    fn in_loop(&mut self, round: Round<'a>, f: impl FnOnce(&mut Self)) {
        self.rounds.push(round);
        self.in_scope(f);
        self.rounds.pop();
    }
}

/// Whether the function `of::same` gives its first argument, or another handle on it: `Arc::new(p)`, `Arc::clone(&p)`.
fn is_same(of: &str, same: &str) -> bool {
    matches!(of, "Arc" | "Rc" | "Box") && matches!(same, "new" | "clone")
}

impl<'a> Visit<'a> for Walker<'_, 'a, '_> {
    /// Everything a body does is in one: here the rule asks whether it may go on.
    fn visit_expr(&mut self, e: &'a Expr) {
        self.cx.budget.tick();
        visit::visit_expr(self, e);
    }

    /// An item inside a body is a function of its own, read as one.
    fn visit_item(&mut self, _: &'a syn::Item) {}

    fn visit_block(&mut self, b: &'a syn::Block) {
        self.in_scope(|w| visit::visit_block(w, b));
    }

    fn visit_local(&mut self, l: &'a syn::Local) {
        if let Some(init) = &l.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        let value = l.init.as_ref().map(|i| &*i.expr);
        // `let p;` is given its value later, where that can't be seen.
        let made = value.map_or(Made { depth: self.depth(), sure: true }, |v| self.made(v));
        self.bind(&l.pat, value, made);
    }

    fn visit_expr_loop(&mut self, l: &'a syn::ExprLoop) {
        self.in_loop(Round::Loop(l), |w| w.visit_block(&l.body));
    }

    fn visit_expr_while(&mut self, l: &'a syn::ExprWhile) {
        // `while let` binds in each round.
        self.in_loop(Round::While(l), |w| {
            w.visit_expr(&l.cond);
            w.visit_block(&l.body);
        });
    }

    fn visit_expr_for_loop(&mut self, l: &'a syn::ExprForLoop) {
        self.visit_expr(&l.expr);
        let list = self.made(&l.expr);
        self.in_loop(Round::For(l), |w| {
            let item = w.item_of(list);
            w.bind(&l.pat, None, item);
            w.visit_block(&l.body);
        });
    }

    fn visit_expr_let(&mut self, l: &'a syn::ExprLet) {
        self.visit_expr(&l.expr);
        let made = self.made(&l.expr);
        self.bind(&l.pat, Some(&l.expr), made);
    }

    fn visit_expr_if(&mut self, i: &'a syn::ExprIf) {
        // What `if let` binds is gone after its block.
        self.in_scope(|w| {
            w.visit_expr(&i.cond);
            w.visit_block(&i.then_branch);
        });
        if let Some((_, other)) = &i.else_branch {
            self.visit_expr(other);
        }
    }

    fn visit_expr_match(&mut self, m: &'a syn::ExprMatch) {
        self.visit_expr(&m.expr);
        let made = self.made(&m.expr);
        for a in &m.arms {
            self.in_scope(|w| {
                w.bind(unguarded(&a.pat).0, Some(&m.expr), made);
                visit::visit_arm(w, a);
            });
        }
    }

    fn visit_expr_closure(&mut self, c: &'a syn::ExprClosure) {
        // A closure runs when it is called: what it does in a loop of its own is read, but it isn't part of a poll hook
        // unless the hook is the closure.
        let was = self.in_poll;
        self.in_poll = false;
        self.enter(Body::Closure(c), None);
        self.in_poll = was;
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        if let Some(args) = self.cx.index.macro_args(self.at.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
    }

    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        let method = m.method.to_string();
        let each = is_each(&m.method);
        let inline = INLINE.contains(&method.as_str());
        let of = self.made(&m.receiver);
        for arg in &m.args {
            match arg {
                Expr::Closure(c) if each => self.in_loop(Round::Each(c), |w| {
                    let item = w.item_of(of);
                    w.enter(Body::Closure(c), Some(item));
                }),
                // An iterator's or an `Option`'s closure runs as part of the call: in the poll hook, if the call is.
                Expr::Closure(c) if inline => self.enter(Body::Closure(c), Some(of)),
                arg => self.visit_expr(arg),
            }
        }
        let sets = (m.method == "set" && m.args.len() == 3) || (m.method == "set_gamut" && m.args.len() == 4);
        if !sets {
            return;
        }
        let made = self.made(&m.receiver);
        // The loops inside the one it was made in: the outermost has the others in it.
        let in_loop = self
            .rounds
            .get(made.depth)
            .is_some_and(|round| comes_again(self.cx.index, self.at.file, *round, m.method.span().byte_range().start));
        if !in_loop && !self.in_poll {
            return;
        }
        let site = Site::of(self.at.file, m.method.span());
        let replace = if method == "set" { "replace" } else { "replace_gamut" };
        let around = if in_loop { "in a loop" } else { "in a poll hook, which runs at the start of every frame," };
        let is = self.value_is(&m.receiver);
        // In a poll hook it is set at every frame, however old it is.
        let sure = made.sure || self.in_poll;
        match is {
            Is::Pixels if sure => {
                let message = format!(
                    "`Pixels::{method}` {around} drops the buffer of the frame before and takes a new one each time: \
                     use `Pixels::{replace}` and fill the buffer it gives back"
                );
                self.cx.report(self.out, RULE, site, Cfg::ALWAYS, message);
            }
            Is::Pixels | Is::Unknown => {
                let written = self.cx.tree.files.get(self.at.file).and_then(|f| f.text.get(m.receiver.span().byte_range())).unwrap_or("");
                let unseen = if is == Is::Pixels { "was made before the loop" } else { "is a `Pixels`" };
                let why = format!("`{written}.{method}(..)` {}: whether `{written}` {unseen} can't be seen", around.trim_end_matches(','));
                self.out.not_read.push(NotRead { rule: RULE, site, why });
            }
            Is::Other => {}
        }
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

    /// simee#17, as it was: a clone made before the thread, set in its `while let` loop.
    #[test]
    fn a_set_in_a_stream_is_found() {
        let (findings, not_read) = found(concat!(
            "use rune::{El, Pixels};\n",
            "fn connect(frames: Frames) -> Pixels {\n",
            "    let (pixels, alive) = (Pixels::new(), Arc::new(AtomicBool::new(true)));\n",
            "    let (p, a) = (pixels.clone(), alive.clone());\n",
            "    std::thread::Builder::new().spawn(move || {\n",
            "        while let Ok((header, rgba)) = frames.newest_frame() {\n",
            "            p.set(header.width, header.height, rgba);\n",
            "        }\n",
            "    });\n",
            "    pixels\n",
            "}\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(findings[0].starts_with("7:15 `Pixels::set` in a loop drops the buffer"), "{findings:#?}");
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    #[test]
    fn a_set_in_a_poll_hook_on_a_field_or_for_each_item_is_found() {
        let (findings, _) = found(concat!(
            "use rune::*;\n",
            "struct Screen { pixels: Arc<Pixels> }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { s.screen.pixels.set_gamut(1, 1, s.next(), G); true }\n",
            "fn pump(screen: &Screen, rx: Receiver<Vec<u8>>) { for rgba in rx { screen.pixels.set(1, 1, rgba); } }\n",
            "fn each(p: Pixels, rx: Receiver<Vec<u8>>) { rx.iter().for_each(|rgba| p.set(1, 1, rgba)); }\n",
            "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }).run() }\n",
        ));
        assert_eq!(findings.len(), 3, "{findings:#?}");
        assert!(findings[2].starts_with("5:73 `Pixels::set` in a loop"), "{findings:#?}");
        assert!(
            findings[0].starts_with("3:69 `Pixels::set_gamut` in a poll hook, which runs at the start of every frame, drops"),
            "{findings:#?}"
        );
        assert!(findings[1].starts_with("4:82 `Pixels::set` in a loop"), "{findings:#?}");
    }

    /// The fix simee made, a `Pixels` made in each round, a set once, another type's `set`, and test code.
    #[test]
    fn a_set_that_is_no_stream_is_not_a_finding() {
        let (findings, not_read) = found(concat!(
            "use rune::Pixels;\n",
            "fn fixed(p: &Pixels, frames: Frames) { let mut spare = Vec::new(); loop { spare = p.replace(1, 1, std::mem::take(&mut spare)); } }\n",
            "fn each(frames: Vec<Vec<u8>>) { for f in frames { let p = Pixels::new(); p.set(1, 1, f); } }\n",
            "fn once(p: Pixels, rgba: Vec<u8>) { p.set(1, 1, rgba); }\n",
            "fn grid(g: &mut Grid) { for x in 0..3 { g.set(x, 0, 1); } }\n",
            "#[cfg(test)] mod tests { fn t(p: Pixels) { loop { p.set(1, 1, vec![]); } } }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert!(not_read.is_empty(), "{not_read:?}");
    }

    /// A `Pixels` of the tree's own, a closure's parameter: said, not guessed.
    #[test]
    fn what_cannot_be_told_is_said() {
        let (findings, not_read) =
            found(concat!("use rune::Pixels;\n", "fn pump(rx: Rx) { rx.each(|p| loop { p.set(1, 1, frame()); }); }\n",));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read, ["2:40 `p.set(..)` in a loop: whether `p` is a `Pixels` can't be seen"]);
        let (findings, not_read) = found("use rune::Pixels;\nstruct Pixels;\nfn f(p: Pixels) { loop { p.set(1, 1, v()); } }\n");
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 1, "{not_read:?}");
    }

    #[test]
    fn a_mark_silences_a_set() {
        let (findings, _) = found(concat!(
            "use rune::Pixels;\n",
            "fn f(p: Pixels) {\n",
            "    for frame in frames() {\n",
            "        // render-ok(pixels-set-in-stream): three frames of a splash, each its own size\n",
            "        p.set(1, 1, frame);\n",
            "    }\n",
            "}\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
    }

    /// A field is as old as what it is a field of, and an item of a loop is new in each round of that loop alone.
    #[test]
    fn a_field_is_as_old_as_its_struct() {
        let of = "use rune::Pixels;\nstruct Tile { pixels: Pixels }\n";
        for (body, findings_, not_read_) in [
            (
                "fn f(files: Files) { for (w, h, v) in files { let tile = Tile { pixels: Pixels::new() }; tile.pixels.set(w, h, v); } }",
                0,
                0,
            ),
            ("fn f(tiles: &[Tile]) { for tile in tiles { tile.pixels.set(1, 1, v()); } }", 0, 0),
            ("fn f(tiles: &[Tile]) { tiles.iter().for_each(|tile| tile.pixels.set(1, 1, v())); }", 0, 0),
            ("fn f(tile: Tile) { loop { tile.pixels.set(1, 1, v()); } }", 1, 0),
            ("fn f(tiles: &[Tile]) { loop { for tile in tiles { tile.pixels.set(1, 1, v()); } } }", 1, 0),
            ("fn f(rx: Rx) { loop { for tile in rx.tiles() { tile.pixels.set(1, 1, v()); } } }", 0, 1),
            ("impl S { fn f(&self) { loop { self.tile.pixels.set(1, 1, v()); } } }", 1, 0),
        ] {
            let (findings, not_read) = found(&format!("{of}{body}\n"));
            assert_eq!((findings.len(), not_read.len()), (findings_, not_read_), "{body}: {findings:#?} {not_read:#?}");
        }
    }

    #[test]
    fn a_clone_or_a_borrow_in_the_loop_does_not_hide_the_stream() {
        for made in ["pixels.clone()", "&pixels", "Arc::clone(&pixels)", "Pixels::clone(&pixels)", "&*pixels", "s.pixels.clone()"] {
            let (findings, not_read) = found(&format!(
                "use rune::Pixels;\nstruct S {{ pixels: Pixels }}\n\
                 fn f(pixels: Arc<Pixels>, s: &S) {{ while let Ok(v) = next() {{ let p = {made}; p.set(1, 1, v); }} }}\n"
            ));
            assert_eq!(findings.len(), 1, "{made}: {findings:#?} {not_read:#?}");
        }
        // Where it comes from can't be told: said.
        let (findings, not_read) = found(concat!(
            "use rune::Pixels;\nstruct S { pixels: Pixels }\n",
            "fn f(s: &S) { loop { if let Some(p) = &s.maybe { p.set(1, 1, v()); } let p = s.screen(); p.set(1, 1, v()); } }\n",
        ));
        assert!(findings.is_empty(), "{findings:#?}");
        assert_eq!(not_read.len(), 2, "{not_read:#?}");
    }

    /// `use rune::Pixels as Px;` is Rune's. A `type` of the tree's own is said.
    #[test]
    fn another_name_for_pixels_is_followed_or_said() {
        let loops = "fn f(p: Px) { loop { p.set(1, 1, v()); } }\nfn g() { let p = Px::new(); loop { p.set(1, 1, v()); } }\n";
        let (findings, not_read) = found(&format!("use rune::Pixels as Px;\n{loops}"));
        assert_eq!((findings.len(), not_read.len()), (2, 0), "{findings:#?} {not_read:#?}");
        let (findings, not_read) = found(&format!("use rune::Pixels;\ntype Inner = Pixels;\ntype Px = Arc<Inner>;\n{loops}"));
        assert_eq!((findings.len(), not_read.len()), (0, 2), "{findings:#?} {not_read:#?}");
    }

    /// Waiting for a first frame: the loop is always left after the set, so it runs once.
    #[test]
    fn a_set_the_loop_leaves_after_is_no_stream() {
        for body in [
            "loop { if let Ok(f) = rx.next() { p.set(1, 1, f); break; } }",
            "loop { if let Ok(f) = rx.next() { p.set(1, 1, f); return; } }",
            "loop { if let Ok(f) = rx.next() { return p.set(1, 1, f); } }",
            "loop { let Ok(f) = rx.next() else { continue }; p.set(1, 1, f); log(); break; }",
            "loop { match rx.next() { Ok(f) => p.set(1, 1, f), Err(_) => continue } break; }",
            "loop { match rx.next() { Ok(f) => { p.set(1, 1, f); break } Err(_) => {} } }",
            "while let Ok(f) = rx.next() { p.set(1, 1, f); if f.last { return; } else { break; } }",
            "for f in rx { p.set(1, 1, f); for x in xs { if x.odd() { continue; } x.done(); } break; }",
            "'a: loop { for f in rx.next() { p.set(1, 1, f); break 'a; } }",
            "loop { for f in rx.next() { p.set(1, 1, f); break; } break; }",
            "loop { 'b: { let Ok(f) = rx.next() else { break 'b }; p.set(1, 1, f); return; } }",
            "std::thread::spawn(move || loop { if let Ok(f) = rx.next() { p.set(1, 1, f); return; } });",
            "loop { if let Ok(f) = rx.next() { q.set(1, 1, f); break; } }",
            "loop { p.set(1, 1, v()); loop { select! { _ = ready() => { break; } } } break; }",
            "'a: loop { p.set(1, 1, v()); loop { select! { _ = ready() => { break 'a; } } } }",
            "loop { #[cfg(a)] { p.set(1, 1, v()); break; } }",
            "loop { p.set(1, 1, v()); #[cfg(a)] log(); break; }",
            "loop { p.set(1, 1, v()); #[allow(unreachable_code)] { break; } }",
        ] {
            let (findings, not_read) = found(&format!("use rune::Pixels;\nfn f(p: Pixels, rx: Rx) {{ {body} }}\n"));
            assert_eq!((findings.len(), not_read.len()), (0, 0), "{body}: {findings:#?} {not_read:#?}");
        }
    }

    /// A `break` or `return` that some way round the loop misses, or that leaves less than the loop, hides nothing.
    #[test]
    fn a_set_the_loop_may_come_back_to_is_found() {
        for body in [
            "loop { if let Ok(f) = rx.next() { p.set(1, 1, f); } else { break; } }",
            "loop { p.set(1, 1, v()); if done() { break; } }",
            "loop { p.set(1, 1, v()); if more() { continue; } break; }",
            "loop { p.set(1, 1, v()); let Some(x) = next() else { continue }; break; }",
            "loop { p.set(1, 1, v()); match next() { Some(_) => break, None => {} } }",
            "loop { p.set(1, 1, v()); done() && break; }",
            "loop { p.set(1, 1, v()); for x in xs { break; } }",
            "loop { p.set(1, 1, v()); for x in xs { return; } }",
            "loop { while let Ok(f) = rx.next() { p.set(1, 1, f); break; } }",
            "'a: loop { loop { p.set(1, 1, v()); continue 'a; } }",
            "loop { 'b: { p.set(1, 1, v()); break 'b; } }",
            "loop { p.set(1, 1, v()); let g = || { return; }; }",
            "loop { std::thread::spawn(|| { p.set(1, 1, v()); return; }); }",
            "loop { async { p.set(1, 1, v()); return; }.await; }",
            "loop { p.set(1, 1, v()); select! { _ = a => { continue; } } break; }",
            "loop { p.set(1, 1, v()); loop { select! { _ = ready() => { break; } } } }",
            "'a: loop { p.set(1, 1, v()); loop { select! { _ = x() => { continue 'a; } } } }",
            "loop { 'b: { p.set(1, 1, v()); loop { select! { _ = x() => { break 'b; } } } } }",
            "loop { async { p.set(1, 1, v()); loop { select! { _ = x() => { return; } } } }.await; }",
            "loop { async { p.set(1, 1, v()); loop { select! { r = x() => { r?; } } } }.await; }",
            "loop { async { p.set(1, 1, v()); loop { x()?; } }.await; }",
            "loop { p.set(1, 1, v()); #[cfg(test)] break; }",
            "loop { p.set(1, 1, v()); #[cfg(test)] { break; } }",
            "loop { p.set(1, 1, v()); #[cfg(feature = \"once\")] return; }",
            "loop { p.set(1, 1, v()); #[cfg(a)] break; #[cfg(not(a))] continue; }",
            "loop { p.set(1, 1, v()); #[cfg_attr(a, cfg(b))] break; }",
            "loop { p.set(1, 1, v()); #[cfg(a)] let x = return; }",
            "loop { p.set(1, 1, v()); #[cfg(a)] x = match y() { _ => break }; }",
            "loop { p.set(1, 1, v()); let x = [#[cfg(a)] return]; }",
            "loop { p.set(1, 1, v()); let x = X { #[cfg(a)] x: return }; }",
            "loop { p.set(1, 1, v()); fn g() { return; } }",
            "loop { break; p.set(1, 1, v()); }",
            "rx.iter().for_each(|f| { p.set(1, 1, f); return; });",
            "loop { rx.iter().for_each(|f| p.set(1, 1, f)); break; }",
        ] {
            let (findings, not_read) = found(&format!("use rune::Pixels;\nfn f(p: Pixels, rx: Rx) {{ {body} }}\n"));
            assert_eq!((findings.len(), not_read.len()), (1, 0), "{body}: {findings:#?} {not_read:#?}");
        }
        // A poll hook runs again, whether or not a loop in it does.
        let (findings, _) = found(concat!(
            "use rune::*;\nstruct S { pixels: Pixels }\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { loop { s.pixels.set(1, 1, v()); break; } true }\n",
            "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }).run() }\n",
        ));
        assert_eq!(findings.len(), 1, "{findings:#?}");
        assert!(findings[0].contains("in a poll hook"), "{findings:#?}");
    }

    #[test]
    fn a_test_module_says_nothing_of_the_file_around_it() {
        let (findings, not_read) =
            found("use rune::*;\nfn f(p: Pixels) { loop { p.set(1, 1, v()); } }\n#[cfg(test)] mod tests { use super::*; }\n");
        assert_eq!((findings.len(), not_read.len()), (1, 0), "{findings:#?} {not_read:#?}");
    }
}
