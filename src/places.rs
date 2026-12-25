//! The places every rule looks in: the functions that return `El`, the `poll` hooks and the handlers, found in what
//! rune-a11y-lint's reader read.
//!
//! What they are comes from Rune's own source, at the commit tinkworks/mek's `app` crate uses
//! (anomalyco/rune `85ff08c8e227c109537c6e6c2aa177ff53583ddd`):
//!
//! - a **poll hook** is `AppSpec::poll: Option<fn(&mut S, f64, &mut Tx) -> bool>` (`crates/rune-host/src/app/spec.rs`):
//!   "Called at the start of every frame". The reader finds it as a struct field, `poll: Some(poll)`, or an assignment,
//!   `spec.poll = Some(..)`. Rune's other specs name the field the same, so any struct's `poll` is listed. One given
//!   something the reader can't resolve is out of sight;
//! - a **handler** is a callback that an `El` keeps, most of them in its `Handlers` (`crates/rune-el/src/el/handler_set.rs`),
//!   given to one of `El`'s `on_*` methods (`chain_on_*` and `set_on_*` too): `on_press`, `on_hover_change`, `on_key`; or
//!   to one of [`CALLBACKS`], such as `modal`. The callback is the last argument, and a few methods take two
//!   (`on_gesture_arena`, `selection_menu`). What a struct's `on_*` field is given is one too, such as
//!   `AppSpec::on_key`, "Keys unhandled by the focused control". The reader knows names, not types: an `on_*` method
//!   of something else, such as `App::on_visibility`, is listed as well.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::rules::Functions;
use rune_a11y_lint::{ArgKind, Chain, Failure, Given, Kind as FnKind, Names, Place, Returns, Start, Tree, read_files};

/// What a place is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Kind {
    /// A function or method whose return type is written `El`, or a closure held by a variable that gives one.
    View,
    Poll,
    Handler,
}

impl Kind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Kind::View => "view",
            Kind::Poll => "poll",
            Kind::Handler => "handler",
        }
    }
}

/// One place, listed once: a function given as a handler to several methods is one handler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Found {
    pub(crate) kind: Kind,
    /// The function's definition, or the closure.
    pub(crate) place: Place,
    /// The function's name (`State::save` for a method), or `closure`.
    pub(crate) name: String,
    /// What it is given to, in the order first seen: `on_press`, `AppSpec.poll`. Empty for a view.
    pub(crate) given_to: Vec<String>,
}

/// A poll hook or a handler whose code can't be seen: a parameter, a variable that isn't a closure, a function of
/// another crate, a name that more than one function of the tree has, or a call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct OutOfSight {
    pub(crate) kind: Kind,
    pub(crate) place: Place,
    /// The method or the field: `on_press`, `AppSpec.poll`.
    pub(crate) given_to: String,
    /// The value as written, on one line and cut when it is long.
    pub(crate) written: String,
}

/// Everything that was found, and how much was left out and why.
#[derive(Debug, Default)]
pub(crate) struct Places {
    /// By file, then line and column, then kind.
    pub(crate) found: Vec<Found>,
    pub(crate) out_of_sight: Vec<OutOfSight>,
    /// Views, poll hooks and handlers only compiled for tests.
    pub(crate) in_tests: usize,
    /// Functions whose return type holds an `El` but isn't one: `Option<El>`, `Vec<El>`, `impl Into<El>`.
    pub(crate) holding: usize,
}

/// The methods of `El` that take a callback and aren't named `on_*` (`crates/rune-el/src/`: `el/focus/modal.rs`,
/// `el/a11y/actions.rs`, `el/drop.rs`, `el/layout_watch.rs`, `el/text/`, `el/handlers/`, `app_drag/builders.rs`). Left out: the
/// ones that build rows or change how text looks, such as `virtual_rows` and `pill_style`.
const CALLBACKS: &[&str] = &[
    "a11y_action",
    "a11y_action_handler",
    "accepts_drag",
    "accepts_drag_handler",
    "accepts_files",
    "accepts_payload",
    "accepts_payload_handler",
    "chain_scroll_offset",
    "drag_out",
    "drag_out_any",
    "drag_out_handler",
    "drag_preview",
    "drag_preview_handler",
    "draggable",
    "draggable_handler",
    "drop_feedback",
    "field_menu",
    "field_menu_handler",
    "key_layer",
    "key_layer_handler",
    "key_layer_up",
    "key_layer_up_handler",
    "modal",
    "modal_handler",
    "modal_tx",
    "pointer_lock",
    "pointer_lock_handler",
    "selection_copy",
    "selection_copy_html",
    "selection_menu",
    "selection_menu_handler",
    "system_context_menu",
    "system_context_menu_handler",
    "virtual_document_copy",
];

/// Whether `method` takes a handler: Rune's `on_*`, `chain_on_*` and `set_on_*`, and [`CALLBACKS`].
pub(crate) fn takes_handler(method: &str) -> bool {
    named_on(method) || CALLBACKS.contains(&method)
}

/// Whether `name` is `on_*`, `chain_on_*` or `set_on_*`.
fn named_on(name: &str) -> bool {
    ["on_", "chain_on_", "set_on_"].iter().any(|p| name.strip_prefix(p).is_some_and(|rest| !rest.is_empty()))
}

/// The calls of `chain` that take a handler, each with its arguments.
fn handler_calls<'t>(tree: &Tree, chain: &'t Chain) -> impl Iterator<Item = (&'t String, &'t [rune_a11y_lint::Arg])> {
    let start = match &chain.start {
        // The reader knows a method by its name alone. When the app has a method `on_close` that returns an element, a
        // chain on something out of sight begins with that call: `dialog.on_close(|s| ..)`.
        Start::Function { name, function, args } if starts_with_method(tree, name, *function) => Some((name, args.as_slice())),
        _ => None,
    };
    start.into_iter().chain(chain.calls.iter().map(|c| (&c.name, c.args.as_slice()))).filter(|(name, _)| takes_handler(name))
}

/// Whether a chain that starts with a call to `name` starts with a method, not with a function of the app of that name.
fn starts_with_method(tree: &Tree, name: &str, function: Option<usize>) -> bool {
    if let Some(f) = function.and_then(|f| tree.functions.get(f)) {
        return f.kind == FnKind::Method;
    }
    // Several have the name. The reader starts a chain with a method only when each of that name returns an element.
    let mut methods = tree.functions.iter().filter(|f| f.kind == FnKind::Method && f.name == name).peekable();
    methods.peek().is_some() && methods.all(|f| f.returns == Returns::Element)
}

/// `text` on one line, cut when it is long.
fn one_line(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(60) {
        Some((at, _)) => format!("{}...", &line[..at]),
        None => line,
    }
}

/// The names of methods that take a handler, called anywhere in `text`: `.on_press(`.
pub(crate) fn handler_methods(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let ident = |c: char| c == '_' || c.is_ascii_alphanumeric();
    for (dot, _) in text.match_indices('.') {
        let rest = text[dot + 1..].trim_start();
        let name: String = rest.chars().take_while(|c| ident(*c)).collect();
        if takes_handler(&name) && rest[name.len()..].trim_start().starts_with('(') {
            out.insert(name);
        }
    }
    out
}

/// `tree`, read from `root`, read again with the names of the methods it calls that take a handler, when it calls one
/// that `names` leave out: the reader lists a call whose receiver it can't see only for the names it is given
/// ([`Names::shared`]). A prefix would make this one read (tinkworks/rune-a11y-lint#21).
pub(crate) fn with_handlers(tree: Tree, root: &Path, names: &Names) -> Result<Tree, Failure> {
    let mut more: BTreeSet<String> = tree.files.iter().flat_map(|f| handler_methods(&f.text)).collect();
    more.retain(|m| !names.methods.contains(m) && !names.shared.contains(m));
    if more.is_empty() {
        return Ok(tree);
    }
    let mut names = names.clone();
    names.shared.extend(more);
    read_again(tree.files, root, &names)
}

/// Reads `files`, which came from `root`, from their text.
///
/// The reader knows test code by a `tests` directory under the root, so the files are given to it by their paths under
/// `root`, as `read` does, and get their paths back after.
pub(crate) fn read_again(files: Vec<rune_a11y_lint::File>, root: &Path, names: &Names) -> Result<Tree, Failure> {
    let paths: Vec<PathBuf> = files.iter().map(|f| f.path.clone()).collect();
    let under = |p: &Path| p.strip_prefix(root).map_or_else(|_| p.to_path_buf(), Path::to_path_buf);
    let mut again = read_files(files.into_iter().map(|f| (under(&f.path), f.text)).collect(), names)?;
    for (file, path) in again.files.iter_mut().zip(paths) {
        file.path = path;
    }
    Ok(again)
}

/// Lists the places of `tree`. `names` tells which function a name given to a method means: the
/// reader says so only for what a struct's field is given.
pub(crate) fn find(tree: &Tree, names: &Functions<'_>) -> Places {
    let mut places = Places::default();
    for f in &tree.functions {
        match (f.returns, f.test) {
            (Returns::Element, true) => places.in_tests += 1,
            (Returns::Element, false) => add(&mut places.found, Kind::View, f.place.clone(), function_name(f), None),
            (Returns::Holds, false) => places.holding += 1,
            _ => {}
        }
    }
    // A field given `None` or a literal has no code to look at.
    for h in tree.hooks.iter().chain(tree.other_hooks.iter().filter(|h| h.given != Given::NoFunction)) {
        let kind = match h.field.as_str() {
            "poll" => Kind::Poll,
            field if named_on(field) => Kind::Handler,
            _ => continue,
        };
        if h.test {
            places.in_tests += 1;
            continue;
        }
        let given_to = format!("{}.{}", h.owner.as_deref().unwrap_or(""), h.field);
        match (h.given, h.function.and_then(|f| tree.functions.get(f))) {
            (_, Some(f)) => add(&mut places.found, kind, f.place.clone(), function_name(f), Some(given_to)),
            (Given::Closure, None) => add(&mut places.found, kind, h.place.clone(), "closure".into(), Some(given_to)),
            _ => places.out_of_sight.push(OutOfSight { kind, place: h.place.clone(), given_to, written: one_line(tree.text(&h.place)) }),
        }
    }
    for chain in &tree.chains {
        for (method, args) in handler_calls(tree, chain) {
            let Some(last) = args.len().checked_sub(1) else { continue };
            if chain.test {
                places.in_tests += 1;
                continue;
            }
            for (i, arg) in args.iter().enumerate() {
                let resolved =
                    if let ArgKind::Name(written) = &arg.kind { names.resolve(written, &arg.place, chain.function) } else { Vec::new() };
                match (&arg.kind, resolved.as_slice()) {
                    (ArgKind::Closure, _) => {
                        add(&mut places.found, Kind::Handler, arg.place.clone(), "closure".into(), Some(method.clone()));
                    }
                    (_, [_, ..]) => {
                        for f in resolved {
                            add(&mut places.found, Kind::Handler, f.place.clone(), function_name(f), Some(method.clone()));
                        }
                    }
                    // No code: `.draggable(true)` of something that isn't an `El`.
                    (ArgKind::Text(_) | ArgKind::Bool(_) | ArgKind::Number(_), []) => {}
                    // Before the last one stand a distance, a name, a duration.
                    (_, []) if i == last => places.out_of_sight.push(OutOfSight {
                        kind: Kind::Handler,
                        place: arg.place.clone(),
                        given_to: method.clone(),
                        written: one_line(tree.text(&arg.place)),
                    }),
                    _ => {}
                }
            }
        }
    }
    places.found.sort_by_key(|f| (f.place.file, f.place.line, f.place.column, f.kind));
    places.out_of_sight.sort_by_key(|o| (o.place.file, o.place.line, o.place.column));
    places
}

/// Adds a place, or what it is given to when it is already there.
fn add(found: &mut Vec<Found>, kind: Kind, place: Place, name: String, given_to: Option<String>) {
    if let Some(f) = found.iter_mut().find(|f| f.kind == kind && f.place == place) {
        f.given_to.extend(given_to.filter(|g| !f.given_to.contains(g)));
        return;
    }
    found.push(Found { kind, place, name, given_to: given_to.into_iter().collect() });
}

pub(crate) fn function_name(f: &rune_a11y_lint::Function) -> String {
    match &f.owner {
        Some(owner) if f.kind == FnKind::Method => format!("{owner}::{}", f.name),
        _ => f.name.clone(),
    }
}

pub(crate) fn contains(outer: &Place, inner: &Place) -> bool {
    outer.bytes.start <= inner.bytes.start && inner.bytes.end <= outer.bytes.end
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;

    /// Reads `text` as `a.rs` the way `main` does, and lists its places as `line:column kind name (given to)`.
    fn list(text: &str) -> (Vec<String>, Places) {
        let tree = read_files(vec![(PathBuf::from("a.rs"), text.to_string())], &Names::default()).expect("it parses");
        let tree = with_handlers(tree, Path::new(""), &Names::default()).expect("it parses");
        let parsed = crate::syntax::parse(&tree).expect("it parses");
        let index = crate::syntax::Index::new(&tree, &parsed);
        let places = find(&tree, &Functions::new(&tree, &index));
        let lines = places
            .found
            .iter()
            .map(|f| format!("{}:{} {} {} ({})", f.place.line, f.place.column, f.kind.name(), f.name, f.given_to.join(", ")))
            .collect();
        (lines, places)
    }

    #[test]
    fn each_kind_is_listed_once() {
        let (lines, places) = list(concat!(
            "use rune::{El, Tx, row, AppSpec};\n",
            "fn view(s: &S, cx: &mut Cx<S>) -> El { row().on_press(save).on_double_press(save).on_hover(|s: &mut S| s.n += 1) }\n",
            "fn save(s: &mut S) {}\n",
            "fn poll(s: &mut S, now: f64, tx: &mut Tx) -> bool { false }\n",
            "fn main() { let spec = AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }; }\n",
        ));
        assert_eq!(
            lines,
            [
                "2:1 view view ()",
                "2:92 handler closure (on_hover)",
                "3:1 handler save (on_press, on_double_press)",
                "4:1 poll poll (AppSpec.poll)",
            ]
        );
        assert!(places.out_of_sight.is_empty() && places.in_tests == 0 && places.holding == 0);
    }

    #[test]
    fn a_method_is_named_by_its_type_and_found_by_self() {
        let (lines, _) = list(concat!(
            "impl Page {\n",
            "    fn view(&self) -> El { row().on_press(Self::open).on_drag(Page::drag) }\n",
            "    fn open(&mut self) {}\n",
            "    fn drag(&mut self) {}\n",
            "}\n",
            "impl Other { fn open(&mut self) {} }\n",
        ));
        assert_eq!(lines, ["2:5 view Page::view ()", "3:5 handler Page::open (on_press)", "4:5 handler Page::drag (on_drag)"]);
    }

    #[test]
    fn a_closure_held_by_a_variable_is_the_handler_by_its_name() {
        let (lines, _) = list(concat!(
            "fn view() -> El { let go = |s: &mut S| s.go(); row().on_press(go) }\n",
            "fn other() -> El { let go = 1; row() }\n",
        ));
        assert_eq!(lines, ["1:1 view view ()", "1:28 handler go (on_press)", "2:1 view other ()"]);
    }

    /// A parameter, another crate's function, a handle built elsewhere: listed apart, with the place and what is written.
    #[test]
    fn a_handler_out_of_sight_is_counted_not_dropped() {
        let (lines, places) = list(concat!(
            "fn button(e: El, cb: F) -> El { e.on_press(cb).on_hover(other::f).on_action_handler(h.clone()) }\n",
            "fn twice() {}\n",
            "#[cfg(unix)] fn twice() {}\n",
            "fn view() -> El { row().on_press(twice) }\n",
        ));
        assert_eq!(lines, ["1:1 view button ()", "4:1 view view ()"]);
        let out: Vec<String> =
            places.out_of_sight.iter().map(|o| format!("{}:{} {} {}", o.place.line, o.place.column, o.given_to, o.written)).collect();
        assert_eq!(out, ["1:44 on_press cb", "1:57 on_hover other::f", "1:85 on_action_handler h.clone()", "4:34 on_press twice"]);
    }

    /// A handler written once for each build is each version that a build with the call that is given it has.
    #[test]
    fn a_handler_written_once_for_each_build_is_that_of_the_call() {
        let twins = "#[cfg(d)] fn save(s: &mut S) {}\n#[cfg(not(d))] fn save(s: &mut S) {}\n";
        for (view, expected) in [
            ("fn view() -> El { row().on_press(save) }\n", vec!["1:11 handler save (on_press)", "2:16 handler save (on_press)"]),
            ("fn view() -> El { let r = row(); #[cfg(d)] let r = r.on_press(save); r }\n", vec!["1:11 handler save (on_press)"]),
            ("#[cfg(not(d))] fn view() -> El { row().on_press(save) }\n", vec!["2:16 handler save (on_press)"]),
        ] {
            let (lines, places) = list(&format!("{twins}{view}"));
            let handlers: Vec<&String> = lines.iter().filter(|l| l.contains(" handler ")).collect();
            assert_eq!(handlers, expected, "{view}");
            assert!(places.out_of_sight.is_empty(), "{view}: {:?}", places.out_of_sight);
        }
    }

    /// The name of a handler or a poll hook may be another crate's, though the tree has a function of that name.
    #[test]
    fn another_crates_function_is_out_of_sight() {
        let (lines, places) = list(concat!(
            "use other::{poll, save};\n",
            "fn view() -> El { row().on_press(save) }\n",
            "mod m { fn poll(s: &mut S) {} fn save(s: &mut S) {} }\n",
            "fn main() { let _ = AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) }; }\n",
        ));
        assert_eq!(lines, ["2:1 view view ()"]);
        let out: Vec<String> = places.out_of_sight.iter().map(|o| format!("{} {}", o.given_to, o.written)).collect();
        assert_eq!(out, ["on_press save", "AppSpec.poll poll"]);
    }

    /// `El` keeps callbacks that aren't given to an `on_*` method, and a few methods take two.
    #[test]
    fn callbacks_by_another_name_are_listed() {
        let (lines, places) = list(concat!(
            "fn view() -> El { sheet.modal(true, |s: &mut S| s.open = false).key_layer(keys).draggable(true) }\n",
            "fn keys(s: &mut S) {}\n",
            "fn arena() -> El { row().on_gesture_arena(|a| a.tap(), |s, out, tx| {}).on_near_top(NEAR, |s| {}) }\n",
        ));
        assert_eq!(
            lines,
            [
                "1:1 view view ()",
                "1:37 handler closure (modal)",
                "2:1 handler keys (key_layer)",
                "3:1 view arena ()",
                "3:43 handler closure (on_gesture_arena)",
                "3:56 handler closure (on_gesture_arena)",
                "3:91 handler closure (on_near_top)",
            ]
        );
        assert!(places.out_of_sight.is_empty(), "{:?}", places.out_of_sight);
    }

    /// The app has a method `on_close` of its own, and the reader knows methods by name: the closure is still listed.
    #[test]
    fn a_handler_is_listed_when_the_app_has_a_method_of_that_name() {
        let (lines, _) = list(concat!(
            "impl Badge { fn on_close(self, f: fn(&mut S)) -> El { row() } }\n",
            "fn b(d: Dialog) -> El { row().child(d.on_close(|s| s.open = false)) }\n",
        ));
        assert_eq!(lines, ["1:14 view Badge::on_close ()", "2:1 view b ()", "2:48 handler closure (on_close)"]);
    }

    #[test]
    fn a_long_handler_out_of_sight_is_named_on_one_line() {
        let (_, places) =
            list("fn v() -> El { row().on_press(if a {\n    first\n} else {\n    second_and_a_long_name_that_goes_on_and_on\n}) }\n");
        assert_eq!(places.out_of_sight[0].written, "if a { first } else { second_and_a_long_name_that_goes_on_an...");
    }

    /// Calls on something whose type the reader can't see: `App`, `Tx`, a widget.
    #[test]
    fn a_handler_on_a_receiver_out_of_sight_is_listed() {
        let (lines, _) = list(concat!(
            "fn main() { App::new(spec()).on_visibility(|s, shown, tx| {}).run() }\n",
            "fn go(tx: &mut Tx) { tx.on_anim_complete(1, |s, done, tx| {}); }\n",
        ));
        assert_eq!(lines, ["1:44 handler closure (on_visibility)", "2:45 handler closure (on_anim_complete)"]);
    }

    #[test]
    fn hooks_by_assignment_and_on_key_are_listed() {
        let (lines, _) = list(concat!(
            "fn main() {\n",
            "    let mut spec = AppSpec { on_key: Some(|s, k, tx| false), setup: Some(|s, w| {}), ..AppSpec::new(\"t\", (1.0, 1.0), S::default, view) };\n",
            "    spec.poll = Some(|s, now, tx| true);\n",
            "}\n",
        ));
        assert_eq!(lines, ["2:43 handler closure (AppSpec.on_key)", "3:22 poll closure (.poll)"]);
    }

    /// Another crate's function, a parameter, a call: each is said. `None` and a literal hold no code.
    #[test]
    fn a_field_out_of_sight_is_counted_not_dropped() {
        let (lines, places) = list(concat!(
            "fn main(on_key: K) {\n",
            "    let mut spec = AppSpec { poll: Some(other::poll), on_key, on_close: None, on_count: 3, title: name(), ..d() };\n",
            "    spec.poll = Some(make_poll());\n",
            "}\n",
            "#[test] fn t() { let _ = AppSpec { poll: Some(other::poll), ..d() }; }\n",
        ));
        assert!(lines.is_empty(), "{lines:?}");
        let out: Vec<_> = places
            .out_of_sight
            .iter()
            .map(|o| format!("{}:{} {} {} {}", o.place.line, o.place.column, o.kind.name(), o.given_to, o.written))
            .collect();
        assert_eq!(out, ["2:41 poll AppSpec.poll other::poll", "2:55 handler AppSpec.on_key on_key", "3:22 poll .poll make_poll()"]);
        assert_eq!(places.in_tests, 1);
    }

    /// `Option<El>` and `impl Into<El>` hold an element but aren't one: counted, not listed.
    #[test]
    fn a_type_that_holds_an_element_is_counted() {
        let (lines, places) =
            list("fn a() -> impl Into<El> { row() }\nfn b() -> Option<El> { None }\nfn c() -> El { row() }\nfn d() -> u8 { 1 }\n");
        assert_eq!(lines, ["3:1 view c ()"]);
        assert_eq!(places.holding, 2);
    }

    #[test]
    fn test_code_is_counted_not_listed() {
        let (lines, places) = list(concat!(
            "#[cfg(test)]\nmod tests {\n",
            "    fn v() -> El { row().on_press(|s| {}) }\n",
            "    fn p() { let _ = AppSpec { poll: Some(|s, n, tx| false), ..spec() }; }\n",
            "}\n",
            "#[test] fn t() -> El { row() }\n",
        ));
        assert!(lines.is_empty(), "{lines:?}");
        assert_eq!(places.in_tests, 4);
    }

    /// A root under a directory named `tests`, with no `src` between, is no test code: read again, its files keep their
    /// place under the root.
    #[test]
    fn reading_again_keeps_the_root() {
        let root = Path::new("/work/tests/app");
        let text = "fn view() -> El { row().on_hover_change(|s: &mut S, inside| {}) }\n";
        let mut tree = read_files(vec![(PathBuf::from("lib.rs"), text.to_string())], &Names::default()).expect("it parses");
        tree.files[0].path = root.join("lib.rs");
        let tree = with_handlers(tree, root, &Names::default()).expect("it parses");
        assert_eq!(tree.files[0].path, root.join("lib.rs"));
        let parsed = crate::syntax::parse(&tree).expect("it parses");
        let index = crate::syntax::Index::new(&tree, &parsed);
        let places = find(&tree, &Functions::new(&tree, &index));
        assert_eq!(places.found.len(), 2, "{places:?}");
        assert_eq!(places.in_tests, 0);
    }

    #[test]
    fn only_on_methods_take_handlers() {
        for yes in ["on_press", "chain_on_press", "set_on_press", "on_key"] {
            assert!(takes_handler(yes), "{yes}");
        }
        for no in ["on_", "online", "poll", "child", "son_press", "chain_on_"] {
            assert!(!takes_handler(no), "{no}");
        }
        let text = "row()\n    .on_press(a)\n    . on_hover (b)\n.on_drag\n.child(c)\nx.on_wheel(d)";
        assert_eq!(handler_methods(text).into_iter().collect::<Vec<_>>(), ["on_hover", "on_press", "on_wheel"]);
    }
}
