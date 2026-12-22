//! `blocking-in-frame`: a call that waits on a file, a process, a channel, the network or a clock, in a view, a poll hook
//! or a handler, all of which run on the UI thread while a frame waits. simee#1527 called an API this way when a page
//! opened.
//!
//! The calls are the standard library's, known by their path through the file's `use` items; one of the tree's own
//! functions called there is followed, so that a helper doesn't hide one. What can't be followed is said.

use std::collections::{BTreeSet, HashMap, HashSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, ExprClosure};

use super::{Callee, Context, ELSEWHERE, INLINE, NotRead, Report, called_name, where_};
use crate::marks::{self, Said};
use crate::places::Kind;
use crate::syntax::{Body, Site, names, pat_name, type_name};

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

/// A call that waits, and how it is reached from a call site.
#[derive(Clone, Debug)]
struct Hit {
    /// `std::fs::read`.
    what: String,
    /// Where it is called.
    at: Site,
    /// The functions of the tree it is reached through, the first called first. Empty when it is called right there.
    via: Vec<String>,
}

struct Rule<'c, 'a> {
    cx: &'c Context<'a>,
    /// What each function of the tree reaches; `None` while it is being read, so that a cycle ends.
    memo: HashMap<usize, Option<Vec<Hit>>>,
    not_read: Vec<NotRead>,
    /// Findings at a mark without a reason, in a function the places call.
    findings: Vec<super::Finding>,
    out_of_sight: BTreeSet<Site>,
}

pub(super) fn check(cx: &Context<'_>, out: &mut Report) {
    let mut rule = Rule { cx, memo: HashMap::new(), not_read: Vec::new(), findings: Vec::new(), out_of_sight: BTreeSet::new() };
    for place in &cx.places.found {
        let Some(body) = cx.index.body(&place.place) else {
            let why = "its code wasn't found".to_string();
            rule.not_read.push(NotRead { rule: RULE, site: Site::from_place(&place.place), why });
            continue;
        };
        let around = cx.around(&place.place);
        let mut seen = HashSet::new();
        for (site, hit) in rule.walk(place.place.file, body, around) {
            if seen.insert(site.clone()) {
                cx.report(out, RULE, site, message(cx, place.kind, &hit));
            }
        }
    }
    out.findings.append(&mut rule.findings);
    out.not_read.append(&mut rule.not_read);
    out.out_of_sight += rule.out_of_sight.len();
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
    /// The calls of `body` that reach a call that waits, each with the first it reaches.
    fn walk(&mut self, file: usize, body: Body<'_>, around: Option<usize>) -> Vec<(Site, Hit)> {
        let cx = self.cx;
        let owner = around.and_then(|f| cx.tree.functions.get(f)).and_then(|f| f.owner.clone());
        let generics = body.generics();
        let typed = (body.params().into_iter())
            .filter_map(|(name, ty)| Some((name?, type_name(ty?)?)))
            .filter(|(_, ty)| !generics.contains(ty))
            .collect();
        let mut w = Walker {
            rule: self,
            file,
            around,
            owner,
            typed,
            commands: HashSet::new(),
            awaited: HashSet::new(),
            probe: false,
            calls: Vec::new(),
        };
        match body {
            Body::Fn(_, block) => w.visit_block(block),
            Body::Closure(c) => w.visit_expr(&c.body),
        }
        w.calls
    }

    /// What the function `f` of the tree reaches.
    fn follow(&mut self, f: usize) -> Vec<Hit> {
        match self.memo.get(&f) {
            Some(Some(hits)) => return hits.clone(),
            Some(None) => return Vec::new(),
            None => {}
        }
        self.memo.insert(f, None);
        let cx = self.cx;
        let mut hits = Vec::new();
        if let Some((function, body)) = cx.tree.functions.get(f).and_then(|g| Some((g, cx.index.body(&g.place)?))) {
            let around = if function.kind == rune_a11y_lint::Kind::Closure { cx.around(&function.place) } else { Some(f) };
            for (site, hit) in self.walk(function.place.file, body, around) {
                // A call that is right on purpose is so wherever it is reached from.
                match cx.marks.at(RULE, &site) {
                    Some(Said::Silenced) => {}
                    Some(Said::NoReason) => self.findings.push(super::Finding { rule: RULE, site, message: marks::no_reason(RULE) }),
                    None => hits.push(hit),
                }
            }
        }
        self.memo.insert(f, Some(hits.clone()));
        hits
    }
}

struct Walker<'r, 'c, 'a> {
    rule: &'r mut Rule<'c, 'a>,
    file: usize,
    around: Option<usize>,
    /// The type of the `impl` around, for `self`.
    owner: Option<String>,
    /// The type written for each parameter that has one.
    typed: HashMap<String, String>,
    /// Variables that hold a `std::process::Command`.
    commands: HashSet<String>,
    /// Method calls that are awaited: their future waits elsewhere.
    awaited: HashSet<(usize, usize)>,
    /// Whether this looks inside a closure that may run later: then only its calls that wait are wanted.
    probe: bool,
    calls: Vec<(Site, Hit)>,
}

impl Walker<'_, '_, '_> {
    fn not_read(&mut self, site: Site, why: String) {
        if !self.probe {
            self.rule.not_read.push(NotRead { rule: RULE, site, why });
        }
    }

    /// A call of the tree's function `f` at `site`, named `name` there.
    fn call_tree(&mut self, f: usize, site: Site) {
        let cx = self.rule.cx;
        let Some(function) = cx.tree.functions.get(f) else { return };
        // A place is checked as itself.
        let key = (function.place.file, function.place.bytes.start, function.place.bytes.end);
        if function.test || cx.kind(key).is_some() {
            return;
        }
        let name = crate::places::function_name(function);
        for hit in self.rule.follow(f) {
            let via = std::iter::once(name.clone()).chain(hit.via).collect();
            self.calls.push((site.clone(), Hit { what: hit.what, at: hit.at, via }));
        }
    }

    /// A call at `site` that may be any of `candidates`: said when one of them reaches a call that waits, which then
    /// may or may not be reached.
    fn unsure(&mut self, site: Site, written: &str, why: &str, candidates: &[usize]) {
        let cx = self.rule.cx;
        for &f in candidates {
            let Some(function) = cx.tree.functions.get(f) else { continue };
            if function.test || cx.kind((function.place.file, function.place.bytes.start, function.place.bytes.end)).is_some() {
                continue;
            }
            if let Some(hit) = self.rule.follow(f).into_iter().next() {
                let name = crate::places::function_name(function);
                let at = hit.at.show(cx.tree);
                self.not_read(site, format!("`{written}` isn't followed: {why}; `{name}` reaches `{}` ({at})", hit.what));
                return;
            }
        }
    }

    fn arg(&mut self, arg: &Expr, called: Option<&str>) {
        match peel(arg) {
            Expr::Closure(c) => self.closure(c, called),
            e => self.visit_expr(e),
        }
    }

    /// A closure written here, given to `called` if to anything.
    fn closure(&mut self, c: &ExprClosure, called: Option<&str>) {
        let cx = self.rule.cx;
        if c.asyncness.is_some() || cx.index.is_body(self.file, c.span()).and_then(|k| cx.kind(k)).is_some() {
            return;
        }
        match called {
            Some(name) if INLINE.contains(&name) => self.visit_expr(&c.body),
            Some(name) if ELSEWHERE.contains(&name) => {}
            _ => {
                let mut probe = Walker {
                    rule: &mut *self.rule,
                    file: self.file,
                    around: self.around,
                    owner: self.owner.clone(),
                    typed: self.typed.clone(),
                    commands: self.commands.clone(),
                    awaited: HashSet::new(),
                    probe: true,
                    calls: Vec::new(),
                };
                probe.visit_expr(&c.body);
                if let Some((_, hit)) = probe.calls.into_iter().next() {
                    let given = called.map_or_else(String::new, |n| format!(" given to `{n}`"));
                    let at = hit.at.show(cx.tree);
                    let why = format!("a closure{given} reaches `{}` ({at}), and when it runs can't be seen", hit.what);
                    self.not_read(Site::of(self.file, c.span()), why);
                }
            }
        }
    }

    /// Whether `e` is a `std::process::Command`: `Command::new(..).arg(..)`, or a variable that holds one.
    fn is_command(&self, e: &Expr) -> bool {
        match peel(e) {
            Expr::MethodCall(m) => self.is_command(&m.receiver),
            Expr::Call(c) => match &*c.func {
                Expr::Path(p) => {
                    self.rule.cx.index.full_path(self.file, &names(&p.path)).is_some_and(|f| f == ["std", "process", "Command", "new"])
                }
                _ => false,
            },
            Expr::Path(p) => p.path.get_ident().is_some_and(|i| self.commands.contains(&i.to_string())),
            _ => false,
        }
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

impl<'ast> Visit<'ast> for Walker<'_, '_, '_> {
    /// An item inside a body is a function of its own.
    fn visit_item(&mut self, _: &'ast syn::Item) {}

    /// An `async` block runs where it is awaited.
    fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}

    fn visit_expr_closure(&mut self, c: &'ast ExprClosure) {
        self.closure(c, None);
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        let Some(init) = &l.init else { return };
        if let Some(name) = pat_name(&l.pat).filter(|_| self.is_command(&init.expr)) {
            self.commands.insert(name);
        }
        match peel(&init.expr) {
            // A closure held by a variable is a function of the tree's: followed where it is called by its name.
            Expr::Closure(c) if self.rule.cx.index.is_body(self.file, c.span()).is_some() && pat_name(&l.pat).is_some() => {}
            e => self.visit_expr(e),
        }
        if let Some((_, diverge)) = &init.diverge {
            self.visit_expr(diverge);
        }
    }

    fn visit_expr_await(&mut self, a: &'ast syn::ExprAwait) {
        if let Expr::MethodCall(m) = peel(&a.base) {
            self.awaited.insert(key(m.method.span()));
        }
        visit::visit_expr_await(self, a);
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(args) = self.rule.cx.index.macro_args(self.file, m) {
            args.iter().for_each(|e| self.visit_expr(e));
        }
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        let called = called_name(&c.func);
        for arg in &c.args {
            self.arg(arg, called.as_deref());
        }
        let Expr::Path(p) = &*c.func else {
            self.visit_expr(&c.func);
            return;
        };
        let cx = self.rule.cx;
        let site = Site::of(self.file, c.func.span());
        let written = names(&p.path);
        if let Some(full) = cx.index.full_path(self.file, &written).map(|f| f.join("::")).filter(|f| BLOCKING.contains(&f.as_str())) {
            self.calls.push((site.clone(), Hit { what: full, at: site, via: Vec::new() }));
            return;
        }
        match cx.path_callee(self.file, &p.path, self.around) {
            Callee::Tree(f) => self.call_tree(f, site),
            Callee::Unsure { why, candidates } => self.unsure(site, &written.join("::"), &why, &candidates),
            Callee::OutOfSight => {
                if !self.probe {
                    self.rule.out_of_sight.insert(site);
                }
            }
            Callee::Known => {}
        }
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        let name = m.method.to_string();
        for arg in &m.args {
            self.arg(arg, Some(&name));
        }
        let cx = self.rule.cx;
        let site = Site::of(self.file, m.method.span());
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
            if cx.has_method(&name) && !what.starts_with("std::") {
                let why = format!("`.{name}()` may wait, and the tree has a method `{name}` too, so which this is can't be told");
                self.not_read(site, why);
                return;
            }
            self.calls.push((site.clone(), Hit { what: what.to_string(), at: site, via: Vec::new() }));
            return;
        }
        match cx.method_callee(&m.receiver, &name, self.owner.as_deref(), &self.typed) {
            Callee::Tree(f) => self.call_tree(f, site),
            Callee::Unsure { why, candidates } => self.unsure(site, &format!(".{name}()"), &why, &candidates),
            Callee::Known | Callee::OutOfSight => {}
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
}
