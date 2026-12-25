//! The rules expected to have few false positives, so that a finding may fail a build. Each reports only what it can
//! follow; where it can't, it says so in [`Report::not_read`] or counts it, and never passes the site in silence.

mod blocking;
mod live_only;
mod pixels;
mod rounds;

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use rune_a11y_lint::{Function, Kind as FnKind, Place, Tree};
use syn::Expr;

use crate::budget::{Budget, Limits, Stopped};
use crate::cfg::Cfg;
use crate::marks::{self, MARK, Marks, Said};
use crate::places::{self, Kind, Places};
use crate::scope::{Origin, Same, TypeId, is_known_crate};
use crate::syntax::{Body, Index, Scopes, Site, deref_type_path, names};

use blocking::RULE as BLOCKING;
use live_only::RULE as LIVE_ONLY;
use pixels::RULE as PIXELS;

/// One mistake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Finding {
    pub(crate) rule: &'static str,
    pub(crate) site: Site,
    /// The builds it is a mistake in, when not in all.
    pub(crate) under: Option<Cfg>,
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
    /// Those of each rule together, by file, line and column; about the marks last.
    pub(crate) findings: Vec<Finding>,
    /// By file, line and column.
    pub(crate) not_read: Vec<NotRead>,
    /// Calls `blocking-in-frame` can't follow, each once: a function of another crate, a parameter.
    pub(crate) out_of_sight: usize,
    /// The marks that silence nothing and aren't findings, because not every file was read.
    pub(crate) unused_marks: usize,
    /// The rules that came to their end.
    pub(crate) checked: Vec<&'static str>,
    /// The rules that didn't, and why. What such a rule found until then is left out: it may not hold.
    pub(crate) stopped: Vec<(&'static str, Stopped)>,
}

/// Which rules to run, and what each may take.
#[derive(Debug)]
pub(crate) struct Plan {
    /// Of [`marks::RULES`], in its order.
    pub(crate) rules: Vec<&'static str>,
    pub(crate) limits: Limits,
    /// Whether the tree has every file: without some, a mark that silences nothing may silence what they lead to, so it
    /// is counted and is no finding.
    pub(crate) whole: bool,
}

/// What is said while the rules run.
pub(crate) enum Progress<'r> {
    /// A rule begins.
    Begins(&'static str),
    /// A rule has ended, or the marks were looked at: all it found.
    Found(&'r [Finding]),
}

/// A tree, its bodies, its places and its marks: what every rule asks of.
pub(crate) struct Context<'a> {
    pub(crate) tree: &'a Tree,
    pub(crate) index: &'a Index<'a>,
    pub(crate) places: &'a Places,
    pub(crate) marks: &'a Marks,
    pub(crate) budget: Budget,
    /// Each place's kind by its bytes. A function that is a view and a handler is a view.
    kinds: HashMap<(usize, usize, usize), Kind>,
    /// Each function of the tree by its bytes: an index into [`Tree::functions`].
    functions: HashMap<(usize, usize, usize), usize>,
    names: Functions<'a>,
    /// The tree's methods outside tests, by their names.
    methods: HashMap<&'a str, List>,
}

/// Functions that a call may be any of, by the number of their list in [`Functions`]: two calls that may be the same
/// functions have the same one, so that what holds of a list is worked out once, however many calls there are.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct List(usize);

/// Where a piece of code stands.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Stands {
    pub(crate) file: usize,
    /// An index into [`crate::scope::Modules::all`].
    pub(crate) module: usize,
    /// The function around it that isn't a closure: itself, when it is one.
    pub(crate) around: Option<usize>,
}

/// What a call calls, as far as can be seen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Callee {
    /// A function or method of the tree, or a closure held by a variable: an index into [`Tree::functions`].
    Tree(usize),
    /// One of these functions of the tree, by the build: no two are compiled together. `why` is for a rule that can't follow
    /// each.
    PerBuild { why: String, functions: List },
    /// Code that isn't the tree's, whose name says what it does: the standard library's, Rune's, a type's own
    /// constructor.
    Known,
    /// A name the tree's own functions have, which can't be told apart: `why` says how, and `candidates` are the
    /// functions of the tree it may be.
    Unsure { why: String, candidates: List },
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
        let names = Functions::new(tree, index);
        let methods = methods.into_iter().map(|(name, all)| (name, names.list(all))).collect();
        Context { tree, index, places, marks, budget: Budget::default(), kinds, functions, names, methods }
    }

    /// The kind of the place that begins and ends at these bytes.
    pub(crate) fn kind(&self, key: (usize, usize, usize)) -> Option<Kind> {
        self.kinds.get(&key).copied()
    }

    /// The function of the tree at `place`.
    pub(crate) fn function_at(&self, place: &Place) -> Option<usize> {
        self.functions.get(&(place.file, place.bytes.start, place.bytes.end)).copied()
    }

    /// The functions of `list`.
    pub(crate) fn candidates(&self, list: List) -> Rc<[usize]> {
        self.names.listed(list)
    }

    /// The functions of `list`, one for each build, that a call at `site` may be, and the builds each is compiled in.
    pub(crate) fn per_build(&self, list: List, site: &Site) -> Vec<(usize, Cfg)> {
        self.names.per_build(list, site)
    }

    /// The code of the tree's function `f`, with where it stands.
    pub(crate) fn code(&self, f: usize) -> Option<(Body<'a>, Stands)> {
        self.budget.tick();
        let function = self.tree.functions.get(f)?;
        let body = self.index.body(&function.place)?;
        let around = if function.kind == FnKind::Closure { self.around(&function.place) } else { Some(f) };
        Some((body, Stands { file: function.place.file, module: self.module(&function.place), around }))
    }

    /// The code of a view, poll hook or handler, and where it stands.
    pub(crate) fn place_code(&self, place: &Place) -> Option<(Body<'a>, Stands)> {
        self.budget.tick();
        Some((self.index.body(place)?, Stands { file: place.file, module: self.module(place), around: self.around(place) }))
    }

    /// The type of the `impl` around the code at `at`, which is what `self` is.
    pub(crate) fn owner(&self, at: Stands) -> Option<TypeId> {
        let owner = at.around.and_then(|f| self.tree.functions.get(f))?.owner.clone()?;
        Some(self.type_id(at.module, &[owner]))
    }

    /// What a value of the type `ty`, written at `at`, is, through `&`, `Arc`, `Rc` and `Box`. `None` for a type parameter
    /// and for a type that is no path.
    pub(crate) fn written_type(&self, at: Stands, generics: &[String], ty: &syn::Type) -> Option<TypeId> {
        let path = deref_type_path(ty).filter(|p| !matches!(p.as_slice(), [one] if generics.contains(one)))?;
        if path == ["Self"] { self.owner(at) } else { Some(self.type_id(at.module, &path)) }
    }

    /// What the call of the path `path` calls, where the names `bound` knows are variables: one that holds no closure
    /// of the tree's hides a function of its name.
    pub(crate) fn callee_beside<T>(&self, at: Stands, path: &syn::Path, bound: &Scopes<T>) -> Callee {
        let callee = self.path_callee(at.module, path, at.around);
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
    /// `under` says which builds have the mistake.
    pub(crate) fn report(&self, out: &mut Report, rule: &'static str, site: Site, under: Cfg, message: String) {
        let under = Some(under).filter(|u| *u != Cfg::ALWAYS);
        match self.marks.at(rule, &site) {
            Some(Said::Silenced) => {}
            Some(Said::NoReason) => out.findings.push(Finding { rule, site, under: None, message: marks::no_reason(rule) }),
            None => out.findings.push(Finding { rule, site, under, message }),
        }
    }

    /// The module the function or closure at `place` is written in.
    pub(crate) fn module(&self, place: &Place) -> usize {
        self.index.modules.at(place.file, place.bytes.start)
    }

    /// What the call of the path `path`, written in `module` inside the function `around`, calls.
    pub(crate) fn path_callee(&self, module: usize, path: &syn::Path, around: Option<usize>) -> Callee {
        self.names.callee(module, &names(path), around)
    }

    /// What the type `path`, written in `module`, is.
    pub(crate) fn type_id(&self, module: usize, path: &[String]) -> TypeId {
        self.index.modules.type_id(&self.index.aliases, module, path)
    }

    /// The type of the field `name` of a value of the type `of`, when `of` is a struct of the tree's.
    pub(crate) fn field_type(&self, of: &TypeId, name: &str) -> Option<TypeId> {
        let TypeId::Own(module, of) = of else { return None };
        let path = self.index.fields_of.get(&(*module, of.clone(), name.to_string()))?.as_ref()?;
        Some(self.type_id(*module, path))
    }

    /// What `x.method(..)` calls, when `x` is of the type `of_type`, if that is known.
    pub(crate) fn method_callee(&self, of_type: Option<&TypeId>, method: &str) -> Callee {
        let Some(&candidates) = self.methods.get(method) else { return Callee::Known };
        let Some(of_type) = of_type else {
            let why = format!("the tree has a method `{method}`, and what this one is called on can't be seen");
            return Callee::Unsure { why, candidates };
        };
        let name = match of_type {
            TypeId::Own(_, name) | TypeId::Named(name) => name.as_str(),
            TypeId::Foreign(path) => path.rsplit("::").next().unwrap_or_default(),
        };
        let (fits, sure) = self.names.owned_by(&self.candidates(candidates), of_type, name);
        match (of_type, fits.as_slice()) {
            (TypeId::Own(..), [one]) if sure => Callee::Tree(*one),
            (TypeId::Own(..), []) => {
                Callee::Unsure { why: format!("`{name}` has no method `{method}` in the tree: a trait's, out of sight"), candidates }
            }
            // A type that isn't the tree's, such as `str`: its own method, unless the tree gives it one.
            (TypeId::Foreign(_), []) => Callee::Known,
            (TypeId::Named(_), []) => {
                Callee::Unsure { why: format!("the tree has a method `{method}`, and what `{name}` is can't be seen"), candidates }
            }
            (_, [_]) => Callee::Unsure {
                why: format!("the tree has a `{name}::{method}`, and whether this is that `{name}` can't be told"),
                candidates: self.names.list(fits),
            },
            (_, more) => {
                let why = format!("{} methods `{name}::{method}`, and which this calls can't be told", more.len());
                let known = sure && matches!(of_type, TypeId::Own(..));
                let functions = self.names.list(fits);
                if known && self.names.are_apart(functions) {
                    Callee::PerBuild { why, functions }
                } else {
                    Callee::Unsure { why, candidates: functions }
                }
            }
        }
    }
}

/// The tree's functions, and which one a path means.
pub(crate) struct Functions<'a> {
    tree: &'a Tree,
    index: &'a Index<'a>,
    /// Each function outside tests, by its name.
    named: HashMap<&'a str, Vec<usize>>,
    /// The module each is written in.
    modules: Vec<usize>,
    lists: RefCell<Lists>,
    /// Whether no build compiles two functions of a list, for those asked about.
    apart: RefCell<HashMap<List, bool>>,
}

/// The lists of functions that calls may be any of, each once.
#[derive(Default)]
struct Lists {
    all: Vec<Rc<[usize]>>,
    known: HashMap<Rc<[usize]>, List>,
}

impl<'a> Functions<'a> {
    pub(crate) fn new(tree: &'a Tree, index: &'a Index<'a>) -> Functions<'a> {
        let mut named: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, f) in tree.functions.iter().enumerate().filter(|(_, f)| !f.test) {
            named.entry(&f.name).or_default().push(i);
        }
        let modules = tree.functions.iter().map(|f| index.modules.at(f.place.file, f.place.bytes.start)).collect();
        Functions { tree, index, named, modules, lists: RefCell::default(), apart: RefCell::default() }
    }

    /// The list of `functions`, which is kept once.
    fn list(&self, functions: Vec<usize>) -> List {
        let mut lists = self.lists.borrow_mut();
        if let Some(&list) = lists.known.get(functions.as_slice()) {
            return list;
        }
        let list = List(lists.all.len());
        let functions: Rc<[usize]> = functions.into();
        lists.all.push(functions.clone());
        lists.known.insert(functions, list);
        list
    }

    fn listed(&self, list: List) -> Rc<[usize]> {
        self.lists.borrow().all.get(list.0).cloned().unwrap_or_default()
    }

    fn get(&self, f: usize) -> Option<&'a Function> {
        self.tree.functions.get(f)
    }

    /// Those of `functions` that an `impl` or a trait called `owner` holds.
    fn owned(&self, functions: &[usize], owner: &str) -> Vec<usize> {
        let owns = |f: &Function| f.kind != FnKind::Closure && f.owner.as_deref() == Some(owner);
        functions.iter().copied().filter(|&f| self.get(f).is_some_and(owns)).collect()
    }

    /// Those of `functions` that an `impl` of the type `of`, called `name`, holds, or may hold; and whether they do. The tree
    /// may have several types of one name.
    fn owned_by(&self, functions: &[usize], of: &TypeId, name: &str) -> (Vec<usize>, bool) {
        let fits = self.owned(functions, name);
        let owner = |f: usize| {
            let module = self.modules.get(f).copied().unwrap_or(0);
            self.index.modules.type_id(&self.index.aliases, module, &[name.to_string()])
        };
        let sure: Vec<usize> = fits.iter().copied().filter(|&f| owner(f).same(of) == Same::Yes).collect();
        if !sure.is_empty() {
            return (sure, true);
        }
        let may_be: Vec<usize> = fits.into_iter().filter(|&f| owner(f).same(of) == Same::Unknown).collect();
        let sure = self.is_one_type(name) || may_be.is_empty();
        (may_be, sure)
    }

    /// Whether the tree has only one type of this name, so that an `impl` of the name is that type's.
    fn is_one_type(&self, name: &str) -> bool {
        self.index.types.get(name).is_some_and(|m| m.len() == 1)
    }

    /// The one function of `fits`, or why it can't be told which.
    fn one_of(&self, fits: Vec<usize>, written: &str) -> Callee {
        match fits.as_slice() {
            [one] => Callee::Tree(*one),
            [] => Callee::OutOfSight,
            _ => {
                let (why, functions) = self.several(fits, written);
                if self.are_apart(functions) { Callee::PerBuild { why, functions } } else { Callee::Unsure { why, candidates: functions } }
            }
        }
    }

    fn several(&self, fits: Vec<usize>, written: &str) -> (String, List) {
        let why = format!("{} functions of the tree are called `{written}`, and which this calls can't be told", fits.len());
        (why, self.list(fits))
    }

    /// The builds that compile the function `f`.
    fn under(&self, f: usize) -> Cfg {
        self.get(f).map_or_default(|f| self.index.cfgs.at(&Site::from_place(&f.place)))
    }

    /// Those of `list`, one for each build, that a build with the code at `site` has, and the builds each is compiled in.
    fn per_build(&self, list: List, site: &Site) -> Vec<(usize, Cfg)> {
        let here = self.index.cfgs.at(site);
        let each = self.listed(list).iter().map(|&f| (f, self.under(f))).collect::<Vec<_>>();
        each.into_iter().filter(|(_, under)| here.and(under).can_hold()).collect()
    }

    /// Whether no build compiles two functions of `list`: a function written once for each.
    fn are_apart(&self, list: List) -> bool {
        if let Some(&known) = self.apart.borrow().get(&list) {
            return known;
        }
        let mut before: Vec<Cfg> = Vec::new();
        let apart = self.listed(list).iter().all(|&f| {
            let under = self.under(f);
            let apart = under != Cfg::ALWAYS && before.iter().all(|b| !b.and(&under).can_hold());
            before.push(under);
            apart
        });
        self.apart.borrow_mut().insert(list, apart);
        apart
    }

    /// The functions of the tree that `written` may mean, when where its name comes from can't be told.
    fn may_be(&self, candidates: Vec<usize>, written: &str) -> Callee {
        if candidates.len() == 1 {
            let why = format!("a function of the tree has this name, and whether `{written}` is that one can't be told");
            return Callee::Unsure { why, candidates: self.list(candidates) };
        }
        if candidates.is_empty() {
            return Callee::OutOfSight;
        }
        let (why, candidates) = self.several(candidates, written);
        Callee::Unsure { why, candidates }
    }

    fn foreign(first: Option<&String>) -> Callee {
        if first.is_some_and(|f| is_known_crate(f)) { Callee::Known } else { Callee::OutOfSight }
    }

    fn foreign_glob(crates: &[String]) -> Callee {
        if crates.iter().all(|c| is_known_crate(c)) { Callee::Known } else { Callee::OutOfSight }
    }

    /// What the path `path`, written in `module` inside the function `around`, means when it is called: a closure held by a
    /// variable of that function, or what the module's names and `use` items lead to.
    pub(crate) fn callee(&self, module: usize, path: &[String], around: Option<usize>) -> Callee {
        let Some((last, of)) = path.split_last() else { return Callee::OutOfSight };
        let written = path.join("::");
        let named = self.named.get(last.as_str()).map_or(&[][..], Vec::as_slice);
        let around = around.and_then(|f| self.get(f));
        if of.is_empty() {
            // A variable shadows a function: a closure held in the function around the call comes first.
            let inside = |f: &Function| {
                f.kind == FnKind::Closure && around.is_some_and(|a| a.place.file == f.place.file && places::contains(&a.place, &f.place))
            };
            let closures: Vec<usize> = named.iter().copied().filter(|&f| self.get(f).is_some_and(inside)).collect();
            if !closures.is_empty() {
                return self.one_of(closures, &written);
            }
        }
        let is_free = |f: &Function| f.kind == FnKind::Function && f.owner.is_none();
        let free = || named.iter().copied().filter(|&f| self.get(f).is_some_and(is_free));
        let in_module = |m: usize| free().filter(|&f| self.modules.get(f) == Some(&m)).collect::<Vec<_>>();
        if of == ["Self"] {
            let Some(owner) = around.and_then(|a| a.owner.as_deref()) else { return Callee::OutOfSight };
            let of = self.index.modules.type_id(&self.index.aliases, module, &[owner.to_string()]);
            let (fits, sure) = self.owned_by(named, &of, owner);
            return match fits.as_slice() {
                [] => Callee::Known,
                [_] if !sure && self.index.types.contains_key(owner) => self.may_be(fits, &written),
                _ => self.one_of(fits, &written),
            };
        }
        let of_type = |name: &str| self.owned(named, name);
        if of.is_empty() {
            return match self.index.modules.origin(module, path, false) {
                Origin::Item(m, name) => match self.in_module_named(m, &name) {
                    // A tuple struct.
                    fits if fits.is_empty() => Callee::Known,
                    fits => self.one_of(fits, &written),
                },
                Origin::Module(_) => Callee::OutOfSight,
                Origin::Foreign(path) => Self::foreign(path.first()),
                Origin::ForeignGlob(crates) => Self::foreign_glob(&crates),
                Origin::Missing if is_everywhere(last) => Callee::Known,
                Origin::Missing | Origin::Unknown => self.may_be(free().collect(), &written),
            };
        }
        // `Type::name` is never a free function.
        let holder = of.last().map_or("", String::as_str);
        match self.index.modules.origin(module, of, true) {
            Origin::Module(m) => match self.index.modules.origin(m, std::slice::from_ref(last), false) {
                Origin::Item(at, name) => match self.in_module_named(at, &name) {
                    fits if fits.is_empty() => Callee::Known,
                    fits => self.one_of(fits, &written),
                },
                Origin::Foreign(path) => Self::foreign(path.first()),
                Origin::ForeignGlob(crates) => Self::foreign_glob(&crates),
                _ => self.may_be(if in_module(m).is_empty() { free().collect() } else { in_module(m) }, &written),
            },
            Origin::Item(..) => match self.index.modules.type_id(&self.index.aliases, module, of) {
                TypeId::Own(m, name) => match self.owned_by(named, &TypeId::Own(m, name.clone()), &name) {
                    // One it derives, or a variant.
                    (fits, _) if fits.is_empty() => Callee::Known,
                    (fits, true) => self.one_of(fits, &written),
                    (fits, false) => self.may_be(fits, &written),
                },
                _ => self.may_be(of_type(holder), &written),
            },
            Origin::Foreign(path) => match self.owned_by(named, &TypeId::Foreign(path.join("::")), holder).0 {
                fits if fits.is_empty() => Self::foreign(path.first()),
                // The tree gives it a method of its own.
                fits => self.may_be(fits, &written),
            },
            Origin::ForeignGlob(crates) => match of_type(holder) {
                fits if fits.is_empty() => Self::foreign_glob(&crates),
                fits => self.may_be(fits, &written),
            },
            Origin::Missing | Origin::Unknown => {
                let mut fits = of_type(holder);
                if fits.is_empty() && !holder.starts_with(char::is_uppercase) && !is_everywhere(holder) {
                    fits = free().collect();
                }
                if fits.is_empty() && is_everywhere(holder) { Callee::Known } else { self.may_be(fits, &written) }
            }
        }
    }

    /// The free functions called `name` that the module `m` defines: more than one when each is for another system.
    fn in_module_named(&self, m: usize, name: &str) -> Vec<usize> {
        let named = self.named.get(name).map_or(&[][..], Vec::as_slice);
        let is_it = |f: &Function| f.kind == FnKind::Function && f.owner.is_none();
        named.iter().copied().filter(|&f| self.modules.get(f) == Some(&m) && self.get(f).is_some_and(is_it)).collect()
    }

    /// The function that `written`, a path at the start of `place`, means, when that can be told: at most one, or, when it is
    /// written once for each build, those that a build with `place` has.
    pub(crate) fn resolve(&self, written: &str, place: &Place, around: Option<usize>) -> Vec<&'a Function> {
        let path: Vec<String> = written.split("::").map(|s| s.trim().to_string()).collect();
        match self.callee(self.index.modules.at(place.file, place.bytes.start), &path, around) {
            Callee::Tree(f) => self.get(f).into_iter().collect(),
            Callee::PerBuild { functions, .. } => {
                self.per_build(functions, &Site::from_place(place)).into_iter().filter_map(|(f, _)| self.get(f)).collect()
            }
            _ => Vec::new(),
        }
    }
}

/// Whether `name` is in every module without a `use`: the language's own types and the prelude.
pub(crate) fn is_everywhere(name: &str) -> bool {
    PRIMITIVES.contains(&name) || PRELUDE.contains(&name)
}

/// Runs the rules of `plan` on `tree`, one after another, and gives `say` what each found as soon as it ends: a rule that
/// takes long, or never ends, holds nothing back that another found.
pub(crate) fn check(
    tree: &Tree,
    index: &Index<'_>,
    places: &Places,
    marks: &Marks,
    plan: &Plan,
    mut say: impl FnMut(Progress<'_>),
) -> Report {
    let cx = Context::new(tree, index, places, marks);
    let mut out = Report::default();
    for &rule in &plan.rules {
        say(Progress::Begins(rule));
        let run = || {
            let mut of_rule = Report::default();
            match rule {
                PIXELS => pixels::check(&cx, &mut of_rule),
                BLOCKING => blocking::check(&cx, &mut of_rule),
                LIVE_ONLY => live_only::check(&cx, &mut of_rule),
                _ => unreachable!("`{rule}` is no rule"),
            }
            of_rule
        };
        match cx.budget.run(plan.limits, run) {
            Ok(mut of_rule) => {
                // A site is said once, or once for each `cfg` when no finding there is for every build.
                of_rule.findings.sort_by(|a, b| (&a.site, &a.under).cmp(&(&b.site, &b.under)));
                of_rule.findings.dedup_by(|a, b| a.site == b.site && (b.under.is_none() || a.under == b.under));
                say(Progress::Found(&of_rule.findings));
                out.checked.push(rule);
                out.findings.append(&mut of_rule.findings);
                out.not_read.append(&mut of_rule.not_read);
                out.out_of_sight += of_rule.out_of_sight;
            }
            Err(why) => out.stopped.push((rule, why)),
        }
    }
    // Only once every rule has asked can a mark be known to silence nothing.
    let mut of_marks = Vec::new();
    for m in marks.unused(&out.checked) {
        if !plan.whole && marks::RULES.contains(&m.rule.as_str()) {
            out.unused_marks += 1;
            continue;
        }
        of_marks.push(Finding { rule: MARK, site: m.site.clone(), under: None, message: marks::unused_message(m) });
    }
    of_marks.sort_by(|a, b| a.site.cmp(&b.site));
    say(Progress::Found(&of_marks));
    out.findings.append(&mut of_marks);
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

    /// Reads `text` as `a.rs` the way `main` does, and gives `look` what the rules are given.
    fn read_text<T>(text: &str, look: impl FnOnce(&Tree, &Index<'_>, &Places, &Marks) -> T) -> (T, Tree) {
        let tree = read_files(vec![(PathBuf::from("a.rs"), text.to_string())], &Names::default()).expect("it parses");
        let tree = places::with_handlers(tree, std::path::Path::new(""), &Names::default()).expect("it parses");
        let parsed = crate::syntax::parse(&tree).expect("it parses");
        let index = Index::new(&tree, &parsed);
        let places = places::find(&tree, &Functions::new(&tree, &index));
        let marks = Marks::find(&tree);
        let seen = look(&tree, &index, &places, &marks);
        (seen, tree)
    }

    /// Reads `text` as `a.rs` the way `main` does, and runs every rule.
    pub(crate) fn check_text(text: &str) -> (Report, Tree) {
        let plan = plan(marks::RULES);
        read_text(text, |tree, index, places, marks| check(tree, index, places, marks, &plan, |_| {}))
    }

    /// `rules` on a whole tree, with more than they need.
    fn plan(rules: &[&'static str]) -> Plan {
        let limits = Limits { time: "60m".parse().expect("a time"), memory: "1000GB".parse().expect("a size") };
        Plan { rules: rules.to_vec(), limits, whole: true }
    }

    /// Reads `text` as `a.rs`, and gives `look` its context.
    pub(crate) fn with_context<T>(text: &str, look: impl FnOnce(&Context<'_>) -> T) -> T {
        read_text(text, |tree, index, places, marks| look(&Context::new(tree, index, places, marks))).0
    }

    /// A list for each call made the memory grow with the square of the methods of one name.
    #[test]
    fn calls_that_may_be_the_same_functions_share_one_list() {
        let text = "struct A;\nimpl A { fn step(&self) {} fn stop(&self) {} }\nstruct B;\nimpl B { fn step(&self) {} }\n";
        with_context(text, |cx| {
            let list = |name: &str| match cx.method_callee(None, name) {
                Callee::Unsure { candidates, .. } => candidates,
                other => panic!("{other:?}"),
            };
            assert_eq!(list("step"), list("step"));
            assert_ne!(list("step"), list("stop"));
            assert_eq!(cx.candidates(list("step")).len(), 2);
            // The same functions found another way are the same list, and the memory they take is one.
            let again = cx.names.list(cx.candidates(list("step")).to_vec());
            assert_eq!(again, list("step"));
            assert!(Rc::ptr_eq(&cx.candidates(again), &cx.candidates(list("step"))));
        });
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

    const TWO_MISTAKES: &str = concat!(
        "fn view() -> El { text(std::fs::read_to_string(\"a\")) }\n",
        "fn pump(p: &Pixels) { loop { p.set(1, 1, frame()); } }\n",
        "fn quiet() {} // render-ok(blocking-in-frame): nothing waits here\n",
        "use rune::Pixels;\n",
    );

    /// What `check` says, in its order.
    fn said(text: &str, plan: &Plan) -> (Vec<String>, Report) {
        let mut said = Vec::new();
        let (report, _) = read_text(text, |tree, index, places, marks| {
            check(tree, index, places, marks, plan, |p| match p {
                Progress::Begins(rule) => said.push(rule.to_string()),
                Progress::Found(all) => said.extend(all.iter().map(|f| format!("{}:{}", f.rule, f.site.line))),
            })
        });
        (said, report)
    }

    #[test]
    fn what_a_rule_found_is_said_before_the_next_begins() {
        let (said, _) = said(TWO_MISTAKES, &plan(marks::RULES));
        assert_eq!(said, [PIXELS, "pixels-set-in-stream:2", BLOCKING, "blocking-in-frame:1", LIVE_ONLY, "render-ok:3"]);
    }

    /// A rule that is over its budget says nothing, the marks for it are left alone, and it isn't among those checked.
    #[test]
    fn a_rule_that_did_not_end_leaves_its_marks_alone() {
        let (left_out, report) = said(TWO_MISTAKES, &plan(&[PIXELS, LIVE_ONLY]));
        assert_eq!(left_out, [PIXELS, "pixels-set-in-stream:2", LIVE_ONLY]);
        assert_eq!((report.checked, report.stopped), (vec![PIXELS, LIVE_ONLY], Vec::new()));

        let mut small = plan(&[BLOCKING]);
        small.limits.memory = "1KB".parse().expect("a size");
        let mut long = TWO_MISTAKES.to_string();
        (0..200).for_each(|i| long.push_str(&format!("fn f{i}() -> El {{ text(std::fs::read(\"a\")) }}\n")));
        let (over, report) = said(&long, &small);
        assert_eq!(over, [BLOCKING]);
        assert!(report.findings.is_empty() && report.checked.is_empty());
        assert_eq!(report.stopped, [(BLOCKING, Stopped::Memory(small.limits.memory))]);
    }
}
