//! The rules expected to have few false positives, so that a finding may fail a build. Each reports only what it can
//! follow; where it can't, it says so in [`Report::not_read`] or counts it, and never passes the site in silence.

mod blocking;
mod live_only;
mod pixels;

use std::collections::HashMap;

use rune_a11y_lint::{Function, Kind as FnKind, Place, Tree};
use syn::Expr;

use crate::marks::{self, MARK, Marks, Said};
use crate::places::{self, Kind, Places};
use crate::syntax::{Body, Index, Scopes, Site, names};

pub(crate) use blocking::RULE as BLOCKING;
pub(crate) use live_only::RULE as LIVE_ONLY;
pub(crate) use pixels::RULE as PIXELS;

/// One mistake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Finding {
    pub(crate) rule: &'static str,
    pub(crate) site: Site,
    pub(crate) message: String,
}

/// A site a rule couldn't follow, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NotRead {
    pub(crate) rule: &'static str,
    pub(crate) site: Site,
    pub(crate) why: String,
}

/// What the rules found, and what they couldn't follow.
#[derive(Debug, Default)]
pub(crate) struct Report {
    /// By file, line and column.
    pub(crate) findings: Vec<Finding>,
    /// By file, line and column.
    pub(crate) not_read: Vec<NotRead>,
    /// Calls `blocking-in-frame` can't follow, each once: a function of another crate, a parameter.
    pub(crate) out_of_sight: usize,
}

/// A tree, its bodies, its places and its marks: what every rule asks of.
pub(crate) struct Context<'a> {
    pub(crate) tree: &'a Tree,
    pub(crate) index: &'a Index<'a>,
    pub(crate) places: &'a Places,
    pub(crate) marks: &'a Marks,
    /// Each place's kind by its bytes. A function that is a view and a handler is a view.
    kinds: HashMap<(usize, usize, usize), Kind>,
    /// Each function of the tree by its bytes: an index into [`Tree::functions`].
    functions: HashMap<(usize, usize, usize), usize>,
    /// Every function of the tree, by its name.
    named: HashMap<&'a str, Vec<&'a Function>>,
    /// The tree's methods outside tests, by their names.
    methods: HashMap<&'a str, Vec<usize>>,
}

/// What a call calls, as far as can be seen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Callee {
    /// A function or method of the tree, or a closure held by a variable: an index into [`Tree::functions`].
    Tree(usize),
    /// Code that isn't the tree's, whose name says what it does: the standard library's, Rune's, a type's own
    /// constructor.
    Known,
    /// A name the tree's own functions have, which can't be told apart: `why` says how, and `candidates` are the
    /// functions of the tree it may be.
    Unsure { why: String, candidates: Vec<usize> },
    /// Code out of sight: another crate's function, a parameter.
    OutOfSight,
}

/// The language's own types.
const PRIMITIVES: &[&str] =
    &["bool", "char", "f32", "f64", "i8", "i16", "i32", "i64", "i128", "isize", "str", "u8", "u16", "u32", "u64", "u128", "usize"];

/// Names that are in every module without a `use`.
const PRELUDE: &[&str] = &["Box", "Err", "None", "Ok", "Option", "Result", "Some", "String", "Vec", "drop"];

impl<'a> Context<'a> {
    pub(crate) fn new(tree: &'a Tree, index: &'a Index<'a>, places: &'a Places, marks: &'a Marks) -> Context<'a> {
        let key = |p: &Place| (p.file, p.bytes.start, p.bytes.end);
        let mut kinds = HashMap::new();
        for f in &places.found {
            kinds.entry(key(&f.place)).or_insert(f.kind);
        }
        let functions = tree.functions.iter().enumerate().map(|(i, f)| (key(&f.place), i)).collect();
        let mut methods: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, f) in tree.functions.iter().enumerate().filter(|(_, f)| f.kind == FnKind::Method && !f.test) {
            methods.entry(&f.name).or_default().push(i);
        }
        let mut named: HashMap<&str, Vec<&Function>> = HashMap::new();
        for f in &tree.functions {
            named.entry(&f.name).or_default().push(f);
        }
        Context { tree, index, places, marks, kinds, functions, named, methods }
    }

    /// The kind of the place that begins and ends at these bytes.
    pub(crate) fn kind(&self, key: (usize, usize, usize)) -> Option<Kind> {
        self.kinds.get(&key).copied()
    }

    /// The function of the tree at `place`.
    pub(crate) fn function_at(&self, place: &Place) -> Option<usize> {
        self.functions.get(&(place.file, place.bytes.start, place.bytes.end)).copied()
    }

    /// The code of the tree's function `f`, with its file and the function around it: itself, unless it is a closure.
    pub(crate) fn code(&self, f: usize) -> Option<(usize, Body<'a>, Option<usize>)> {
        let function = self.tree.functions.get(f)?;
        let body = self.index.body(&function.place)?;
        let around = if function.kind == FnKind::Closure { self.around(&function.place) } else { Some(f) };
        Some((function.place.file, body, around))
    }

    /// What the call of the path `path` calls, where the names `bound` knows are variables: one that holds no closure
    /// of the tree's hides a function of its name.
    pub(crate) fn callee_beside<T>(&self, file: usize, path: &syn::Path, around: Option<usize>, bound: &Scopes<T>) -> Callee {
        let callee = self.path_callee(file, path, around);
        if path.get_ident().is_none_or(|i| !bound.is_bound(&i.to_string())) {
            return callee;
        }
        match callee {
            Callee::Tree(f) if self.tree.functions.get(f).is_some_and(|f| f.kind == FnKind::Closure) => callee,
            _ => Callee::OutOfSight,
        }
    }

    /// The function the code at `place` stands in: the innermost that isn't a closure. A function stands in itself.
    pub(crate) fn around(&self, place: &Place) -> Option<usize> {
        let tree = self.tree;
        let inside = |f: &&Function| f.kind != FnKind::Closure && f.place.file == place.file && places::contains(&f.place, place);
        let best = tree.functions.iter().filter(inside).min_by_key(|f| f.place.bytes.len())?;
        self.function_at(&best.place)
    }

    /// Whether the tree has a method of this name outside tests.
    pub(crate) fn has_method(&self, name: &str) -> bool {
        self.methods.contains_key(name)
    }

    /// Adds a finding unless a mark silences it. A mark without a reason leaves a finding that asks for one.
    pub(crate) fn report(&self, out: &mut Report, rule: &'static str, site: Site, message: String) {
        match self.marks.at(rule, &site) {
            Some(Said::Silenced) => {}
            Some(Said::NoReason) => out.findings.push(Finding { rule, site, message: marks::no_reason(rule) }),
            None => out.findings.push(Finding { rule, site, message }),
        }
    }

    /// What the call of the path `path`, written in `file` inside the function `around`, calls.
    pub(crate) fn path_callee(&self, file: usize, path: &syn::Path, around: Option<usize>) -> Callee {
        let tree = self.tree;
        let written = names(path);
        let Some(last) = written.last() else { return Callee::OutOfSight };
        let named = self.named.get(last.as_str()).map_or(&[][..], Vec::as_slice);
        let path: Vec<&str> = written.iter().map(String::as_str).collect();
        if let Some(f) = places::resolve_among(named, &path, around.and_then(|f| tree.functions.get(f))) {
            return self.function_at(&f.place).map_or(Callee::OutOfSight, Callee::Tree);
        }
        let qualifier = written.len().checked_sub(2).and_then(|i| written.get(i));
        let fits: Vec<usize> = (named.iter().filter(|f| !f.test))
            .filter(|f| match qualifier {
                None => f.kind == FnKind::Function,
                Some(q) => f.owner.as_ref() == Some(q) || (f.owner.is_none() && f.kind == FnKind::Function),
            })
            .filter_map(|f| self.function_at(&f.place))
            .collect();
        if fits.len() > 1 {
            let why =
                format!("{} functions of the tree are called `{}`, and which this calls can't be told", fits.len(), written.join("::"));
            return Callee::Unsure { why, candidates: fits };
        }
        if let Some(full) = self.index.full_path(file, &written) {
            let first = full.first().map_or("", String::as_str);
            return if matches!(first, "std" | "core" | "alloc" | "crate" | "self" | "super") || first.starts_with("rune") {
                Callee::Known
            } else {
                Callee::OutOfSight
            };
        }
        let first = written.first().map_or("", String::as_str);
        // A type of the tree's own, of the prelude or of the language: a constructor, or a function it has or derives.
        // A path from a Rune crate, written in full: `rune::row()`.
        if self.index.types.contains(first)
            || PRELUDE.contains(&first)
            || PRIMITIVES.contains(&first)
            || (written.len() > 1 && first.starts_with("rune"))
        {
            return Callee::Known;
        }
        // `row()` after `use rune::*;`, when no other crate's names come in that way.
        if written.len() == 1 && self.index.globs_only_from(file, "rune") {
            return Callee::Known;
        }
        Callee::OutOfSight
    }

    /// What `x.method(..)` calls, when `x` is of the type `of_type`, if that is known.
    pub(crate) fn method_callee(&self, of_type: Option<String>, method: &str) -> Callee {
        let Some(named) = self.methods.get(method) else { return Callee::Known };
        let named = named.clone();
        let Some(of_type) = of_type else {
            let why = format!("the tree has a method `{method}`, and what this one is called on can't be seen");
            return Callee::Unsure { why, candidates: named };
        };
        // A type that isn't the tree's, such as `str`: its own method.
        if !self.index.types.contains(&of_type) {
            return Callee::Known;
        }
        let fits: Vec<usize> =
            named.iter().copied().filter(|&i| self.tree.functions.get(i).is_some_and(|f| f.owner.as_deref() == Some(&of_type))).collect();
        match fits.as_slice() {
            [one] => Callee::Tree(*one),
            [] => Callee::Unsure {
                why: format!("`{of_type}` has no method `{method}` in the tree: a trait's, out of sight"),
                candidates: named,
            },
            more => Callee::Unsure {
                why: format!("{} methods `{of_type}::{method}`, and which this calls can't be told", more.len()),
                candidates: fits.clone(),
            },
        }
    }
}

/// Runs every rule on `tree`.
pub(crate) fn check(tree: &Tree, index: &Index<'_>, places: &Places, marks: &Marks) -> Report {
    let cx = Context::new(tree, index, places, marks);
    let mut out = Report::default();
    pixels::check(&cx, &mut out);
    blocking::check(&cx, &mut out);
    live_only::check(&cx, &mut out);
    // Only once every rule has asked can a mark be known to silence nothing.
    for m in marks.unused() {
        out.findings.push(Finding { rule: MARK, site: m.site.clone(), message: marks::unused_message(m) });
    }
    out.findings.sort_by(|a, b| (&a.site, a.rule).cmp(&(&b.site, b.rule)));
    out.findings.dedup_by(|a, b| a.site == b.site && a.rule == b.rule);
    out.not_read.sort_by(|a, b| (&a.site, a.rule, &a.why).cmp(&(&b.site, b.rule, &b.why)));
    out.not_read.dedup();
    out
}

/// What a place is, in a message: "this handler".
pub(crate) fn where_(kind: Kind) -> &'static str {
    match kind {
        Kind::View => "this view, which runs whenever the view is built",
        Kind::Poll => "this poll hook, which runs at the start of every frame",
        Kind::Handler => "this handler, which runs on the UI thread",
    }
}

/// The methods whose closure runs then and there, as part of the call: an iterator's, an `Option`'s.
pub(crate) const INLINE: &[&str] = &[
    "all",
    "and_then",
    "any",
    "filter",
    "filter_map",
    "find",
    "find_map",
    "flat_map",
    "fold",
    "for_each",
    "get_or_insert_with",
    "inspect",
    "is_none_or",
    "is_ok_and",
    "is_some_and",
    "map",
    "map_err",
    "map_or",
    "map_or_else",
    "max_by",
    "max_by_key",
    "min_by",
    "min_by_key",
    "or_else",
    "or_insert_with",
    "partition",
    "position",
    "retain",
    "scan",
    "skip_while",
    "sort_by",
    "sort_by_key",
    "sort_unstable_by",
    "sort_unstable_by_key",
    "take_while",
    "then",
    "try_for_each",
    "unwrap_or_else",
];

/// The calls whose closure runs on another thread.
pub(crate) const ELSEWHERE: &[&str] = &["spawn", "spawn_blocking", "spawn_scoped"];

/// Whether the argument `i` of `of` that a method in [`INLINE`] is given is a function it calls: the last one is, and
/// `map_or_else` takes two.
pub(crate) fn is_called(method: &str, i: usize, of: usize) -> bool {
    INLINE.contains(&method) && (i + 1 == of || method == "map_or_else")
}

/// The last name of the function `func` a call calls: `spawn` of `std::thread::spawn(..)`.
pub(crate) fn called_name(func: &Expr) -> Option<String> {
    match func {
        Expr::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::path::PathBuf;

    use rune_a11y_lint::{Names, read_files};

    use super::*;

    /// Reads `text` as `a.rs` the way `main` does, and runs every rule.
    pub(crate) fn check_text(text: &str) -> (Report, Tree) {
        let tree = read_files(vec![(PathBuf::from("a.rs"), text.to_string())], &Names::default()).expect("it parses");
        let tree = places::with_handlers(tree, std::path::Path::new(""), &Names::default()).expect("it parses");
        let places = places::find(&tree);
        let parsed = crate::syntax::parse(&tree).expect("it parses");
        let index = Index::new(&parsed);
        let marks = Marks::find(&tree);
        let report = check(&tree, &index, &places, &marks);
        (report, tree)
    }

    #[test]
    fn a_mark_that_silences_nothing_is_a_finding() {
        let (report, _) = check_text(concat!(
            "fn view() -> El {\n",
            "    row() // render-ok(blocking-in-frame): nothing waits here\n",
            "}\n",
            "// render-ok(blocking): no such rule\n",
            "fn f() {}\n",
        ));
        let found: Vec<String> =
            report.findings.iter().map(|f| format!("{}:{} {}: {}", f.site.line, f.site.column, f.rule, f.message)).collect();
        assert_eq!(found.len(), 2, "{found:#?}");
        assert!(found[0].starts_with("2:14 render-ok: `render-ok(blocking-in-frame)` silences nothing"), "{found:#?}");
        assert!(found[1].starts_with("4:4 render-ok: `render-ok(blocking)` names no rule"), "{found:#?}");
    }
}
