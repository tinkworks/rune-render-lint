//! `pixels-set-in-stream`: Rune's `Pixels::set` in a loop or a poll hook. `set` takes a frame's buffer and drops the one
//! before it, so a stream allocates a whole frame for each one: about 10 MB for a phone's screen (simee#17).
//! `Pixels::replace` gives the old buffer back to be filled again (anomalyco/rune `crates/rune-image/src/pixels/update.rs`).
//!
//! It looks at every function outside tests, not only at the places: a stream is a loop on a thread of its own. A
//! `Pixels` is known by its making (`Pixels::new()`, `Pixels::from_rgba(..)`), a type written `Pixels` (also in an
//! `Arc`, `Rc` or `Box`), a `.clone()` of one, or a struct field whose type is written so. `Pixels` is Rune's when the
//! file brings it in from a `rune` crate, under any name, and the tree has no type of that name.
//!
//! A `Pixels` made in each round of a loop is no stream. A clone, a borrow or a field is as old as what it is of; the
//! item of a loop is new in each round of that loop.

use std::collections::HashSet;

use rune_a11y_lint::Kind as FnKind;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, Pat};

use super::{Callee, Context, INLINE, NotRead, Report};
use crate::places::Kind;
use crate::syntax::{Body, Scopes, Site, deref_type_name, names, pat_names, unguarded};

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
        let Some(body) = cx.index.body(&f.place) else { continue };
        let file = f.place.file;
        let mut w = Walker { cx, out: &mut *out, file, names: Scopes::new(), depth: 0, in_poll: false };
        w.enter(body, None);
    }
}

struct Walker<'c, 'a, 'o> {
    cx: &'c Context<'a>,
    out: &'o mut Report,
    file: usize,
    names: Scopes<Var>,
    /// How many loops stand around the code being read.
    depth: usize,
    /// Whether the code being read runs as part of a poll hook.
    in_poll: bool,
}

impl Walker<'_, '_, '_> {
    /// Reads a function's or a closure's body, with its parameters. `given` is when what a closure is given was made; a
    /// parameter is older than every loop of its function.
    fn enter(&mut self, body: Body<'_>, given: Option<Made>) {
        let was = self.in_poll;
        let key = match body {
            Body::Fn(sig, block) => (self.file, sig.fn_token.span.byte_range().start, block.brace_token.span.close().byte_range().end),
            Body::Closure(c) => {
                let r = c.span().byte_range();
                (self.file, r.start, r.end)
            }
        };
        if self.cx.kind(key) == Some(Kind::Poll) {
            self.in_poll = true;
        }
        let made = given.unwrap_or(Made { depth: self.depth, sure: true });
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

    /// What a type of the name `name`, written in `file`, is.
    fn name_is(&self, file: usize, name: &str) -> Is {
        let index = self.cx.index;
        if index.types.contains(name) {
            // A type of the tree's own: another name for a `Pixels` is one that can't be told, whoever's it is.
            return if name == "Pixels" || self.stands_for_pixels(name) { Is::Unknown } else { Is::Other };
        }
        let last = |p: &Vec<String>| p.last().is_some_and(|l| l == "Pixels" || self.stands_for_pixels(l));
        let paths = index.use_paths(file, name);
        if paths.is_empty() {
            return match name {
                "Pixels" if index.globs_only_from(file, "rune") => Is::Pixels,
                "Pixels" => Is::Unknown,
                _ => Is::Other,
            };
        }
        let runes = |p: &Vec<String>| {
            p.first().is_some_and(|c| c.starts_with("rune")) && p.last().is_some_and(|l| l == "Pixels") && !index.types.contains("Pixels")
        };
        if paths.iter().all(runes) {
            Is::Pixels
        } else if paths.iter().any(last) {
            Is::Unknown
        } else {
            Is::Other
        }
    }

    /// Whether `name` is a `type` of the tree's that stands for something called `Pixels`, or brought in as one.
    fn stands_for_pixels(&self, name: &str) -> bool {
        let index = self.cx.index;
        let (mut todo, mut seen) = (vec![name.to_string()], HashSet::new());
        while let Some(name) = todo.pop() {
            for (file, target) in index.aliases.get(&name).into_iter().flatten() {
                let real = index.use_paths(*file, target).iter().filter_map(|p| p.last()).chain([target]);
                for name in real {
                    if name == "Pixels" {
                        return true;
                    }
                    if seen.insert(name.clone()) {
                        todo.push(name.clone());
                    }
                }
            }
        }
        false
    }

    /// What a value of the type `ty` is.
    fn type_is(&self, ty: &syn::Type) -> Is {
        deref_type_name(ty).map_or(Is::Unknown, |name| self.name_is(self.file, &name))
    }

    /// What the type a path names is: `Pixels`, `rune::Pixels`.
    fn path_is(&self, path: &[String]) -> Is {
        match path {
            [one] => self.name_is(self.file, one),
            [.., before, last] if last == "Pixels" => {
                if before.starts_with("rune") && !self.cx.index.types.contains("Pixels") {
                    Is::Pixels
                } else {
                    Is::Unknown
                }
            }
            [.., last] if self.stands_for_pixels(last) => Is::Unknown,
            _ => Is::Other,
        }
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
                    [type_path @ .., made] if !type_path.is_empty() && self.path_is(type_path) != Is::Other => {
                        if matches!(made.as_str(), "clone" | "new" | "default" | "from_rgba" | "from_rgba_gpu_only" | "from_shared") {
                            self.path_is(type_path)
                        } else {
                            Is::Unknown
                        }
                    }
                    _ => match self.cx.path_callee(self.file, &p.path, None) {
                        Callee::Tree(f) => self.returns(f),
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
        // A type with no one name is written "".
        let mut all = types.iter().map(|(file, name)| if name.is_empty() { Is::Unknown } else { self.name_is(*file, name) });
        let Some(first) = all.next() else { return Is::Unknown };
        if all.all(|is| is == first) { first } else { Is::Unknown }
    }

    /// When the value of `e` was made.
    fn made(&self, e: &Expr) -> Made {
        let now = Made { depth: self.depth, sure: true };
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
                Made { sure: of.sure && SAME.contains(&m.method.to_string().as_str()) || of.depth == self.depth, ..of }
            }
            Expr::Call(c) => {
                let Expr::Path(p) = &*c.func else { return Made { depth: 0, sure: false } };
                match (names(&p.path).as_slice(), c.args.first()) {
                    ([.., of, same], Some(first)) if is_same(of, same) || same == "clone" => self.made(first),
                    _ => match self.cx.path_callee(self.file, &p.path, None) {
                        Callee::Tree(f) if self.gives_reference(f) => Made { depth: 0, sure: false },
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
        if list.depth + 1 >= self.depth { Made { depth: self.depth, sure: true } } else { list }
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

    fn in_loop(&mut self, f: impl FnOnce(&mut Self)) {
        self.depth += 1;
        self.in_scope(f);
        self.depth -= 1;
    }
}

/// Whether the function `of::same` gives its first argument, or another handle on it: `Arc::new(p)`, `Arc::clone(&p)`.
fn is_same(of: &str, same: &str) -> bool {
    matches!(of, "Arc" | "Rc" | "Box") && matches!(same, "new" | "clone")
}

impl<'ast> Visit<'ast> for Walker<'_, '_, '_> {
    /// An item inside a body is a function of its own, read as one.
    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_block(&mut self, b: &'ast syn::Block) {
        self.in_scope(|w| visit::visit_block(w, b));
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let Some(init) = &l.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        let value = l.init.as_ref().map(|i| &*i.expr);
        // `let p;` is given its value later, where that can't be seen.
        let made = value.map_or(Made { depth: self.depth, sure: true }, |v| self.made(v));
        self.bind(&l.pat, value, made);
    }

    fn visit_expr_loop(&mut self, l: &'ast syn::ExprLoop) {
        self.in_loop(|w| w.visit_block(&l.body));
    }

    fn visit_expr_while(&mut self, l: &'ast syn::ExprWhile) {
        // `while let` binds in each round.
        self.in_loop(|w| {
            w.visit_expr(&l.cond);
            w.visit_block(&l.body);
        });
    }

    fn visit_expr_for_loop(&mut self, l: &'ast syn::ExprForLoop) {
        self.visit_expr(&l.expr);
        let list = self.made(&l.expr);
        self.in_loop(|w| {
            let item = w.item_of(list);
            w.bind(&l.pat, None, item);
            w.visit_block(&l.body);
        });
    }

    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.visit_expr(&l.expr);
        let made = self.made(&l.expr);
        self.bind(&l.pat, Some(&l.expr), made);
    }

    fn visit_expr_if(&mut self, i: &'ast syn::ExprIf) {
        // What `if let` binds is gone after its block.
        self.in_scope(|w| {
            w.visit_expr(&i.cond);
            w.visit_block(&i.then_branch);
        });
        if let Some((_, other)) = &i.else_branch {
            self.visit_expr(other);
        }
    }

    fn visit_expr_match(&mut self, m: &'ast syn::ExprMatch) {
        self.visit_expr(&m.expr);
        let made = self.made(&m.expr);
        for a in &m.arms {
            self.in_scope(|w| {
                w.bind(unguarded(&a.pat).0, Some(&m.expr), made);
                visit::visit_arm(w, a);
            });
        }
    }

    fn visit_expr_closure(&mut self, c: &'ast syn::ExprClosure) {
        // A closure runs when it is called: what it does in a loop of its own is read, but it isn't part of a poll hook
        // unless the hook is the closure.
        let was = self.in_poll;
        self.in_poll = false;
        self.enter(Body::Closure(c), None);
        self.in_poll = was;
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(args) = self.cx.index.macro_args(self.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        let method = m.method.to_string();
        // Only an iterator has these: its closure runs once for each item, as a loop's body does.
        let each = matches!(method.as_str(), "for_each" | "try_for_each");
        let inline = INLINE.contains(&method.as_str());
        let of = self.made(&m.receiver);
        for arg in &m.args {
            match arg {
                Expr::Closure(c) if each => self.in_loop(|w| {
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
        let in_loop = self.depth > made.depth;
        if !in_loop && !self.in_poll {
            return;
        }
        let site = Site::of(self.file, m.method.span());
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
                self.cx.report(self.out, RULE, site, message);
            }
            Is::Pixels | Is::Unknown => {
                let written = self.cx.tree.files.get(self.file).and_then(|f| f.text.get(m.receiver.span().byte_range())).unwrap_or("");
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

    #[test]
    fn a_test_module_says_nothing_of_the_file_around_it() {
        let (findings, not_read) =
            found("use rune::*;\nfn f(p: Pixels) { loop { p.set(1, 1, v()); } }\n#[cfg(test)] mod tests { use super::*; }\n");
        assert_eq!((findings.len(), not_read.len()), (1, 0), "{findings:#?} {not_read:#?}");
    }
}
