//! `pixels-set-in-stream`: Rune's `Pixels::set` in a loop or a poll hook. `set` takes a frame's buffer and drops the one
//! before it, so a stream allocates a whole frame for each one: about 10 MB for a phone's screen (simee#17).
//! `Pixels::replace` gives the old buffer back to be filled again (anomalyco/rune `crates/rune-image/src/pixels/update.rs`).
//!
//! It looks at every function outside tests, not only at the places: a stream is a loop on a thread of its own. A
//! `Pixels` is known by its making (`Pixels::new()`, `Pixels::from_rgba(..)`), a type written `Pixels` (also in an
//! `Arc`, `Rc` or `Box`), a `.clone()` of one, or a struct field whose type is written so. `Pixels` is Rune's when the
//! file brings it in from a `rune` crate and the tree has no type of that name.

use std::collections::HashMap;

use rune_a11y_lint::Kind as FnKind;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, Pat};

use super::{Callee, Context, INLINE, NotRead, Report};
use crate::places::Kind;
use crate::syntax::{Body, Site, deref_type_name, names};

pub(crate) const RULE: &str = "pixels-set-in-stream";

/// What a value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Is {
    Pixels,
    Other,
    Unknown,
}

/// A variable: what it holds, and in how many loops it was made.
#[derive(Clone, Copy, Debug)]
struct Var {
    is: Is,
    depth: usize,
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    for f in cx.tree.functions.iter().filter(|f| !f.test && f.kind != FnKind::Closure) {
        let Some(body) = cx.index.body(&f.place) else { continue };
        let file = f.place.file;
        let mut w = Walker { cx, out: &mut *out, file, scopes: vec![HashMap::new()], depth: 0, in_poll: false };
        w.enter(body);
    }
}

struct Walker<'c, 'a, 'o> {
    cx: &'c Context<'a>,
    out: &'o mut Report,
    file: usize,
    scopes: Vec<HashMap<String, Var>>,
    /// How many loops stand around the code being read.
    depth: usize,
    /// Whether the code being read runs as part of a poll hook.
    in_poll: bool,
}

impl Walker<'_, '_, '_> {
    /// Reads a function's or a closure's body, with its parameters.
    fn enter(&mut self, body: Body<'_>) {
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
        self.scopes.push(HashMap::new());
        for (name, ty) in body.params() {
            if let Some(name) = name {
                let is = ty.map_or(Is::Unknown, |t| self.type_is(t));
                self.bind(name, is);
            }
        }
        match body {
            Body::Fn(_, block) => self.visit_block(block),
            Body::Closure(c) => self.visit_expr(&c.body),
        }
        self.scopes.pop();
        self.in_poll = was;
    }

    fn bind(&mut self, name: String, is: Is) {
        let depth = self.depth;
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, Var { is, depth });
        }
    }

    fn var(&self, name: &str) -> Option<Var> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }

    /// Whether `Pixels`, written in this file, is Rune's.
    fn runes_pixels(&self) -> bool {
        let index = self.cx.index;
        if index.types.contains("Pixels") {
            return false;
        }
        match index.full_path(self.file, &["Pixels".to_string()]) {
            Some(path) => path.first().is_some_and(|c| c.starts_with("rune")),
            None => index.globs_only_from(self.file, "rune"),
        }
    }

    /// What a value of the type `ty` is.
    fn type_is(&self, ty: &syn::Type) -> Is {
        match deref_type_name(ty) {
            Some(name) if name == "Pixels" => {
                if self.runes_pixels() {
                    Is::Pixels
                } else {
                    Is::Unknown
                }
            }
            Some(_) => Is::Other,
            None => Is::Unknown,
        }
    }

    /// Whether a path names Rune's `Pixels`: `Pixels`, `rune::Pixels`.
    fn names_pixels(&self, path: &[String]) -> bool {
        match path {
            [one] => one == "Pixels" && self.runes_pixels(),
            [.., before, last] => last == "Pixels" && before.starts_with("rune") && !self.cx.index.types.contains("Pixels"),
            [] => false,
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
                    [type_path @ .., made] if self.names_pixels(type_path) => {
                        if matches!(made.as_str(), "new" | "default" | "from_rgba" | "from_rgba_gpu_only" | "from_shared") {
                            Is::Pixels
                        } else {
                            Is::Unknown
                        }
                    }
                    [.., wrapper, new] if matches!(wrapper.as_str(), "Arc" | "Rc" | "Box") && new == "new" => {
                        c.args.first().map_or(Is::Unknown, |a| self.value_is(a))
                    }
                    _ => match self.cx.path_callee(self.file, &p.path, None) {
                        Callee::Tree(f) => self.returns(f),
                        Callee::Known => Is::Other,
                        Callee::Unsure { .. } | Callee::OutOfSight => Is::Unknown,
                    },
                }
            }
            Expr::MethodCall(m) if m.method == "clone" && m.args.is_empty() => self.value_is(&m.receiver),
            Expr::Path(p) => p.path.get_ident().and_then(|i| self.var(&i.to_string())).map_or(Is::Unknown, |v| v.is),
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
        if types.len() == 1 && types.contains("Pixels") {
            if self.runes_pixels() { Is::Pixels } else { Is::Unknown }
        } else if types.contains("Pixels") || types.contains("") {
            Is::Unknown
        } else {
            Is::Other
        }
    }

    /// What `e`, a method's receiver, is, and how many loops stood around where it was made.
    fn receiver(&self, e: &Expr) -> Var {
        match e {
            Expr::Paren(p) => self.receiver(&p.expr),
            Expr::Group(g) => self.receiver(&g.expr),
            Expr::Reference(r) => self.receiver(&r.expr),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.receiver(&u.expr),
            Expr::Path(p) => p.path.get_ident().and_then(|i| self.var(&i.to_string())).unwrap_or(Var { is: Is::Unknown, depth: 0 }),
            // A field outlives the loops of a function.
            Expr::Field(f) => Var { is: self.field_is(&f.member), depth: 0 },
            Expr::MethodCall(m) if m.method == "clone" && m.args.is_empty() => self.receiver(&m.receiver),
            _ => Var { is: Is::Unknown, depth: 0 },
        }
    }

    /// Binds the names of `pat`, given `value` when it is known.
    fn bind_pat(&mut self, pat: &Pat, value: Option<&Expr>) {
        match pat {
            Pat::Ident(i) if i.subpat.is_none() => {
                let is = value.map_or(Is::Unknown, |v| self.value_is(v));
                self.bind(i.ident.to_string(), is);
            }
            Pat::Type(t) => {
                let is = self.type_is(&t.ty);
                match &*t.pat {
                    Pat::Ident(i) => self.bind(i.ident.to_string(), is),
                    p => self.bind_pat(p, None),
                }
            }
            Pat::Tuple(t) => {
                let values: Option<Vec<&Expr>> = match value {
                    Some(Expr::Tuple(v)) if v.elems.len() == t.elems.len() => Some(v.elems.iter().collect()),
                    _ => None,
                };
                for (i, p) in t.elems.iter().enumerate() {
                    self.bind_pat(p, values.as_ref().and_then(|v| v.get(i).copied()));
                }
            }
            Pat::Reference(r) => self.bind_pat(&r.pat, None),
            Pat::Paren(p) => self.bind_pat(&p.pat, value),
            p => {
                // Any other pattern: each name in it holds something that can't be seen.
                let mut names = Names(Vec::new());
                names.visit_pat(p);
                for n in names.0 {
                    self.bind(n, Is::Unknown);
                }
            }
        }
    }

    fn in_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.scopes.push(HashMap::new());
        f(self);
        self.scopes.pop();
    }

    fn in_loop(&mut self, f: impl FnOnce(&mut Self)) {
        self.depth += 1;
        self.in_scope(f);
        self.depth -= 1;
    }
}

/// The names a pattern binds.
struct Names(Vec<String>);

impl Visit<'_> for Names {
    fn visit_pat_ident(&mut self, i: &syn::PatIdent) {
        self.0.push(i.ident.to_string());
        visit::visit_pat_ident(self, i);
    }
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
        self.bind_pat(&l.pat, l.init.as_ref().map(|i| &*i.expr));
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
        self.in_loop(|w| {
            w.bind_pat(&l.pat, None);
            w.visit_block(&l.body);
        });
    }

    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.visit_expr(&l.expr);
        self.bind_pat(&l.pat, None);
    }

    fn visit_arm(&mut self, a: &'ast syn::Arm) {
        self.in_scope(|w| {
            w.bind_pat(&a.pat, None);
            visit::visit_arm(w, a);
        });
    }

    fn visit_expr_closure(&mut self, c: &'ast syn::ExprClosure) {
        // A closure runs when it is called: what it does in a loop of its own is read, but it isn't part of a poll hook
        // unless the hook is the closure.
        let was = self.in_poll;
        self.in_poll = false;
        self.enter(Body::Closure(c));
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
        for arg in &m.args {
            match arg {
                Expr::Closure(c) if each => self.in_loop(|w| w.enter(Body::Closure(c))),
                // An iterator's or an `Option`'s closure runs as part of the call: in the poll hook, if the call is.
                Expr::Closure(c) if inline => self.enter(Body::Closure(c)),
                arg => self.visit_expr(arg),
            }
        }
        let sets = (m.method == "set" && m.args.len() == 3) || (m.method == "set_gamut" && m.args.len() == 4);
        if !sets {
            return;
        }
        let var = self.receiver(&m.receiver);
        let in_loop = self.depth > var.depth;
        if !in_loop && !self.in_poll {
            return;
        }
        let site = Site::of(self.file, m.method.span());
        let replace = if method == "set" { "replace" } else { "replace_gamut" };
        let around = if in_loop { "in a loop" } else { "in a poll hook, which runs at the start of every frame," };
        match var.is {
            Is::Pixels => {
                let message = format!(
                    "`Pixels::{method}` {around} drops the buffer of the frame before and takes a new one each time: \
                     use `Pixels::{replace}` and fill the buffer it gives back"
                );
                self.cx.report(self.out, RULE, site, message);
            }
            Is::Unknown => {
                let written = self.cx.tree.files.get(self.file).and_then(|f| f.text.get(m.receiver.span().byte_range())).unwrap_or("");
                let why =
                    format!("`{written}.{method}(..)` {}: whether `{written}` is a `Pixels` can't be seen", around.trim_end_matches(','));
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
}
