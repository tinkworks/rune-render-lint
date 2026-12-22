//! The places every rule looks in: the functions that return `El`, the `poll` hooks and the handlers, found in what
//! rune-a11y-lint's reader read.
//!
//! What they are comes from Rune's own source, at the commit tinkworks/mek's `app` crate uses
//! (anomalyco/rune `85ff08c8e227c109537c6e6c2aa177ff53583ddd`):
//!
//! - a **poll hook** is `AppSpec::poll: Option<fn(&mut S, f64, &mut Tx) -> bool>` (`crates/rune-host/src/app/spec.rs`):
//!   "Called at the start of every frame". The reader finds it as a struct field, `poll: Some(poll)`, or an assignment,
//!   `spec.poll = Some(..)`. Rune's other specs name the field the same, so any struct's `poll` is listed. One given a
//!   function the reader can't resolve is left out by the reader, without a trace (tinkworks/rune-a11y-lint#20);
//! - a **handler** is a callback that an `El` stores in its `Handlers` (`crates/rune-el/src/el/handler_set.rs`), given to
//!   one of `El`'s `on_*` methods (`chain_on_*` and `set_on_*` too): `on_press`, `on_hover_change`, `on_key`. Each of
//!   those methods takes the callback as its last argument. What a struct's `on_*` field is given is one too, such as
//!   `AppSpec::on_key`, "Keys unhandled by the focused control". The reader knows names, not types: an `on_*` method
//!   of something else, such as `App::on_visibility`, is listed as well.

use std::collections::BTreeSet;

use rune_a11y_lint::{ArgKind, Failure, Kind as FnKind, Names, Place, Returns, Tree, read_files};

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

/// A handler whose code can't be seen: a parameter, a variable that isn't a closure, a function of another crate,
/// or a name that more than one function of the tree has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct OutOfSight {
    pub(crate) place: Place,
    pub(crate) method: String,
    /// The argument as written.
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

/// Whether `method` takes a handler: Rune's `on_*`, `chain_on_*` and `set_on_*`.
pub(crate) fn takes_handler(method: &str) -> bool {
    ["on_", "chain_on_", "set_on_"].iter().any(|p| method.strip_prefix(p).is_some_and(|rest| !rest.is_empty()))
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

/// `tree` read again with the names of the methods it calls that take a handler, when it calls one that `names` leave
/// out: the reader lists a call whose receiver it can't see only for the names it is given ([`Names::shared`]). A prefix
/// would make this one read (tinkworks/rune-a11y-lint#21).
pub(crate) fn with_handlers(tree: Tree, names: &Names) -> Result<Tree, Failure> {
    let mut more: BTreeSet<String> = tree.files.iter().flat_map(|f| handler_methods(&f.text)).collect();
    more.retain(|m| !names.methods.contains(m) && !names.shared.contains(m));
    if more.is_empty() {
        return Ok(tree);
    }
    let mut names = names.clone();
    names.shared.extend(more);
    read_files(tree.files.into_iter().map(|f| (f.path, f.text)).collect(), &names)
}

/// Lists the places of `tree`.
pub(crate) fn find(tree: &Tree) -> Places {
    let mut places = Places::default();
    for f in &tree.functions {
        match (f.returns, f.test) {
            (Returns::Element, true) => places.in_tests += 1,
            (Returns::Element, false) => add(&mut places.found, Kind::View, f.place.clone(), function_name(f), None),
            (Returns::Holds, false) => places.holding += 1,
            _ => {}
        }
    }
    for h in &tree.hooks {
        let kind = match h.field.as_str() {
            "poll" => Kind::Poll,
            field if takes_handler(field) => Kind::Handler,
            _ => continue,
        };
        if h.test {
            places.in_tests += 1;
            continue;
        }
        let given_to = format!("{}.{}", h.owner.as_deref().unwrap_or(""), h.field);
        match h.function.and_then(|f| tree.functions.get(f)) {
            Some(f) => add(&mut places.found, kind, f.place.clone(), function_name(f), Some(given_to)),
            None => add(&mut places.found, kind, h.place.clone(), "closure".into(), Some(given_to)),
        }
    }
    for chain in &tree.chains {
        for call in chain.calls.iter().filter(|c| takes_handler(&c.name)) {
            let Some(arg) = call.args.last() else { continue };
            if chain.test {
                places.in_tests += 1;
                continue;
            }
            let method = Some(call.name.clone());
            match &arg.kind {
                ArgKind::Closure => add(&mut places.found, Kind::Handler, arg.place.clone(), "closure".into(), method),
                ArgKind::Name(written) => match resolve(tree, written, chain.function) {
                    Some(f) => add(&mut places.found, Kind::Handler, f.place.clone(), function_name(f), method),
                    None => places.out_of_sight.push(OutOfSight {
                        place: arg.place.clone(),
                        method: call.name.clone(),
                        written: written.clone(),
                    }),
                },
                _ => places.out_of_sight.push(OutOfSight {
                    place: arg.place.clone(),
                    method: call.name.clone(),
                    written: tree.text(&arg.place).to_string(),
                }),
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

fn function_name(f: &rune_a11y_lint::Function) -> String {
    match &f.owner {
        Some(owner) if f.kind == FnKind::Method => format!("{owner}::{}", f.name),
        _ => f.name.clone(),
    }
}

/// The function of the tree that `written` names, from inside the function `at`: a closure held by a variable of that
/// function, a function by its name or path, or a method by `Self::` or its type. `None` unless exactly one fits. The
/// reader resolves names itself but doesn't say what an argument names (tinkworks/rune-a11y-lint#21).
fn resolve<'t>(tree: &'t Tree, written: &str, at: Option<usize>) -> Option<&'t rune_a11y_lint::Function> {
    let mut path: Vec<&str> = written.split("::").map(str::trim).collect();
    let name = path.pop()?;
    let around = at.and_then(|f| tree.functions.get(f));
    let named = || tree.functions.iter().filter(move |f| f.name == name && !f.test);
    let one = |mut fits: Vec<&'t rune_a11y_lint::Function>| if fits.len() == 1 { fits.pop() } else { None };
    match path.last() {
        None => {
            // A variable shadows a function: a closure held in the function around the call comes first.
            let inside =
                |f: &rune_a11y_lint::Function| around.is_some_and(|a| a.place.file == f.place.file && contains(&a.place, &f.place));
            let closures: Vec<_> = named().filter(|f| f.kind == FnKind::Closure && inside(f)).collect();
            if closures.is_empty() { one(named().filter(|f| f.kind == FnKind::Function).collect()) } else { one(closures) }
        }
        Some(&"Self") => {
            let owner = around.and_then(|a| a.owner.as_deref())?;
            one(named().filter(|f| f.kind != FnKind::Closure && f.owner.as_deref() == Some(owner)).collect())
        }
        Some(qualifier) => {
            let by_type: Vec<_> = named().filter(|f| f.kind != FnKind::Closure && f.owner.as_deref() == Some(*qualifier)).collect();
            if by_type.is_empty() {
                one(named().filter(|f| f.kind == FnKind::Function && f.owner.is_none()).collect())
            } else {
                one(by_type)
            }
        }
    }
}

fn contains(outer: &Place, inner: &Place) -> bool {
    outer.bytes.start <= inner.bytes.start && inner.bytes.end <= outer.bytes.end
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;

    /// Reads `text` as `a.rs` the way `main` does, and lists its places as `line:column kind name (given to)`.
    fn list(text: &str) -> (Vec<String>, Places) {
        let tree = read_files(vec![(PathBuf::from("a.rs"), text.to_string())], &Names::default()).expect("it parses");
        let tree = with_handlers(tree, &Names::default()).expect("it parses");
        let places = find(&tree);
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
            "mod m { fn twice() {} }\n",
            "fn view() -> El { row().on_press(twice) }\n",
        ));
        assert_eq!(lines, ["1:1 view button ()", "4:1 view view ()"]);
        let out: Vec<String> =
            places.out_of_sight.iter().map(|o| format!("{}:{} {} {}", o.place.line, o.place.column, o.method, o.written)).collect();
        assert_eq!(out, ["1:44 on_press cb", "1:57 on_hover other::f", "1:85 on_action_handler h.clone()", "4:34 on_press twice"]);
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
