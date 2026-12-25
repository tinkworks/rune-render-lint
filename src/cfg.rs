//! `#[cfg(..)]`: which code only some builds compile, and what is left of a tree in one build.
//!
//! [`Cfg`] is a predicate, [`Cfgs`] says under which one a place in the tree stands, and [`Build`] is what `--cfg`,
//! `--features` and `--release` say. Code a build leaves out is blanked in the text before anything reads it, so nothing
//! moves and no rule has to know. What isn't given and can't be known, such as `unix`, is read, as without a build.

use std::collections::{BTreeSet, HashMap};
use std::ops::Range;

use proc_macro2::Span;
use rune_a11y_lint::{File, Tree};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Attribute, Expr, Ident, Stmt, Token};

use crate::scope::Modules;
use crate::syntax::{Parsed, Site};

/// `unix`, or `feature = "a"`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Atom {
    name: String,
    value: Option<String>,
}

/// The names that have one value at a time.
const ONE_VALUE: &[&str] = &["panic", "target_arch", "target_endian", "target_env", "target_os", "target_pointer_width", "target_vendor"];

impl Atom {
    fn named(name: &str) -> Atom {
        Atom { name: name.to_string(), value: None }
    }

    /// The same said in one way: `windows` is `target_os = "windows"`, and `target_family = "unix"` is `unix`.
    fn plain(&self) -> Atom {
        match (self.name.as_str(), self.value.as_deref()) {
            ("windows", None) | ("target_family", Some("windows")) => Atom { name: "target_os".into(), value: Some("windows".into()) },
            ("target_family", Some("unix")) => Atom::named("unix"),
            _ => self.clone(),
        }
    }

    /// Whether no build has both. Both are [`Atom::plain`].
    fn excludes(&self, other: &Atom) -> bool {
        let windows = |a: &Atom| a.name == "target_os" && a.value.as_deref() == Some("windows");
        let unix = |a: &Atom| a.name == "unix" && a.value.is_none();
        (self.name == other.name && self.value != other.value && ONE_VALUE.contains(&self.name.as_str()))
            || (windows(self) && unix(other))
            || (unix(self) && windows(other))
    }
}

/// A predicate, as in `#[cfg(..)]`. `All` of nothing always holds, `Any` of nothing never does.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Cfg {
    Is(Atom),
    Not(Box<Cfg>),
    All(Vec<Cfg>),
    Any(Vec<Cfg>),
}

impl Default for Cfg {
    fn default() -> Cfg {
        Cfg::ALWAYS
    }
}

impl std::fmt::Display for Cfg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let list = |all: &[Cfg]| all.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
        match self {
            Cfg::Is(Atom { name, value: None }) => f.write_str(name),
            Cfg::Is(Atom { name, value: Some(value) }) => write!(f, "{name} = {value:?}"),
            Cfg::Not(c) => write!(f, "not({c})"),
            Cfg::All(all) => write!(f, "all({})", list(all)),
            Cfg::Any(all) => write!(f, "any({})", list(all)),
        }
    }
}

impl Parse for Cfg {
    fn parse(input: ParseStream<'_>) -> syn::Result<Cfg> {
        let name = Ident::parse_any(input)?.to_string();
        if input.peek(Token![=]) {
            input.parse::<Token![=]>()?;
            return Ok(Cfg::Is(Atom { name, value: Some(input.parse::<syn::LitStr>()?.value()) }));
        }
        if !input.peek(syn::token::Paren) {
            return Ok(match name.as_str() {
                "true" => Cfg::ALWAYS,
                "false" => Cfg::NEVER,
                _ => Cfg::Is(Atom { name, value: None }),
            });
        }
        let inner;
        syn::parenthesized!(inner in input);
        let list = |inner: ParseStream<'_>| Ok(Punctuated::<Cfg, Token![,]>::parse_terminated(inner)?.into_iter().collect());
        match name.as_str() {
            "all" => list(&inner).map(Cfg::All),
            "any" => list(&inner).map(Cfg::Any),
            "not" => {
                let c = inner.parse::<Cfg>()?;
                inner.parse::<Option<Token![,]>>()?;
                Ok(Cfg::Not(Box::new(c)))
            }
            // `version("1.90")`: one thing that holds or doesn't.
            _ => {
                let tokens: proc_macro2::TokenStream = inner.parse()?;
                Ok(Cfg::Is(Atom { name: format!("{name}({tokens})"), value: None }))
            }
        }
    }
}

/// How many names a predicate may have for every way they can hold to be tried.
const NAMES: usize = 16;

/// In which of the ways names can hold the one numbered `i` does, for [`Cfg::table`]. With fewer than six names a word says
/// each way more than once.
fn column(i: usize, words: usize) -> Vec<u64> {
    const IN_WORD: [u64; 6] = [
        0xaaaa_aaaa_aaaa_aaaa,
        0xcccc_cccc_cccc_cccc,
        0xf0f0_f0f0_f0f0_f0f0,
        0xff00_ff00_ff00_ff00,
        0xffff_0000_ffff_0000,
        0xffff_ffff_0000_0000,
    ];
    match IN_WORD.get(i) {
        Some(word) => vec![*word; words],
        None => (0..words).map(|w| if (w >> (i - IN_WORD.len())) & 1 == 1 { u64::MAX } else { 0 }).collect(),
    }
}

impl Cfg {
    pub(crate) const ALWAYS: Cfg = Cfg::All(Vec::new());
    const NEVER: Cfg = Cfg::Any(Vec::new());

    /// Whether it holds, when `known` says what each name is; `None` when that can't be told.
    fn holds(&self, known: &impl Fn(&Atom) -> Option<bool>) -> Option<bool> {
        // `any` holds when one does, `all` doesn't when one doesn't; else what isn't known decides.
        let one = |all: &[Cfg], is: bool| {
            let mut unknown = false;
            for c in all {
                match c.holds(known) {
                    Some(holds) if holds == is => return Some(is),
                    Some(_) => {}
                    None => unknown = true,
                }
            }
            if unknown { None } else { Some(!is) }
        };
        match self {
            Cfg::Is(a) => known(a),
            Cfg::Not(c) => c.holds(known).map(|holds| !holds),
            Cfg::All(all) => one(all, false),
            Cfg::Any(all) => one(all, true),
        }
    }

    fn atoms(&self, out: &mut BTreeSet<Atom>) {
        match self {
            Cfg::Is(a) => {
                out.insert(a.plain());
            }
            Cfg::Not(c) => c.atoms(out),
            Cfg::All(all) | Cfg::Any(all) => all.iter().for_each(|c| c.atoms(out)),
        }
    }

    /// In which of the ways the names in `atoms` can hold it does: a bit for each, 64 in a word.
    fn table(&self, atoms: &[Atom], words: usize) -> Vec<u64> {
        let fold = |all: &[Cfg], from: u64, with: fn(u64, u64) -> u64| {
            let mut out = vec![from; words];
            for c in all {
                out.iter_mut().zip(c.table(atoms, words)).for_each(|(o, w)| *o = with(*o, w));
            }
            out
        };
        match self {
            Cfg::Is(a) => {
                let a = a.plain();
                atoms.iter().position(|b| *b == a).map_or_else(|| vec![0; words], |i| column(i, words))
            }
            Cfg::Not(c) => c.table(atoms, words).into_iter().map(|w| !w).collect(),
            Cfg::All(all) => fold(all, u64::MAX, |a, b| a & b),
            Cfg::Any(all) => fold(all, 0, |a, b| a | b),
        }
    }

    /// Whether some build has it. Also `true` when it has too many names to tell.
    pub(crate) fn can_hold(&self) -> bool {
        if *self == Cfg::ALWAYS {
            return true;
        }
        let mut atoms = BTreeSet::new();
        self.atoms(&mut atoms);
        if atoms.len() > NAMES {
            return true;
        }
        let atoms: Vec<Atom> = atoms.into_iter().collect();
        let words = (1_usize << atoms.len()).div_ceil(64);
        let mut table = self.table(&atoms, words);
        for (i, a) in atoms.iter().enumerate() {
            for (j, _) in atoms.iter().enumerate().skip(i + 1).filter(|(_, b)| a.excludes(b)) {
                let both = column(i, words).into_iter().zip(column(j, words)).map(|(a, b)| a & b);
                table.iter_mut().zip(both).for_each(|(t, both)| *t &= !both);
            }
        }
        table.iter().any(|w| *w != 0)
    }

    /// Whether every build that has this one has `other` too. `false` when that can't be told.
    pub(crate) fn implies(&self, other: &Cfg) -> bool {
        let parts = |c: &Cfg| if let Cfg::All(parts) = c { parts.clone() } else { vec![c.clone()] };
        if *other == Cfg::ALWAYS || self == other {
            return true;
        }
        // Also with too many names for more: a way round a cycle adds nothing.
        let own = parts(self);
        parts(other).iter().all(|part| own.contains(part)) || !self.and(&Cfg::Not(Box::new(other.clone()))).can_hold()
    }

    /// Both, each part said once.
    pub(crate) fn and(&self, other: &Cfg) -> Cfg {
        let mut all: Vec<Cfg> = Vec::new();
        for c in [self, other] {
            for part in if let Cfg::All(parts) = c { parts.as_slice() } else { std::slice::from_ref(c) } {
                if !all.contains(part) {
                    all.push(part.clone());
                }
            }
        }
        if all.len() == 1 { all.remove(0) } else { Cfg::All(all) }
    }

    /// The parts that both have: every build with either has these. Unlike [`Cfg::or`] it never says more than one of them.
    pub(crate) fn shared(&self, other: &Cfg) -> Cfg {
        let parts = |c: &Cfg| if let Cfg::All(parts) = c { parts.clone() } else { vec![c.clone()] };
        let theirs = parts(other);
        let mut all: Vec<Cfg> = parts(self).into_iter().filter(|part| theirs.contains(part)).collect();
        if all.len() == 1 { all.remove(0) } else { Cfg::All(all) }
    }

    /// The builds that don't have it.
    pub(crate) fn negated(&self) -> Cfg {
        if let Cfg::Not(c) = self { (**c).clone() } else { Cfg::Not(Box::new(self.clone())) }
    }

    /// Either, or [`Cfg::ALWAYS`] when every build has one of them. Also when they have too many names to tell: whoever
    /// adds to a predicate until nothing is new, as round a cycle of calls, would never end if it could still grow.
    pub(crate) fn or(&self, other: &Cfg) -> Cfg {
        if self.implies(other) {
            return other.clone();
        }
        if other.implies(self) {
            return self.clone();
        }
        let either = Cfg::Any(vec![self.clone(), other.clone()]);
        let mut atoms = BTreeSet::new();
        either.atoms(&mut atoms);
        if atoms.len() > NAMES {
            return Cfg::ALWAYS;
        }
        if !either.negated().can_hold() {
            return Cfg::ALWAYS;
        }
        // Said in few words: `a`, or `b` without `a`, is `any(a, b)`.
        let parts = |c: &Cfg| if let Cfg::Any(parts) = c { parts.clone() } else { vec![c.clone()] };
        let mut all = parts(self);
        for part in parts(other) {
            let part = part.beside(&Cfg::Any(all.clone()));
            all.retain(|c| !c.implies(&part));
            all.extend(parts(&part));
        }
        if all.len() == 1 { all.remove(0) } else { Cfg::Any(all) }
    }

    /// This one without the parts that make no difference beside `known`.
    fn beside(self, known: &Cfg) -> Cfg {
        let Cfg::All(mut parts) = self else { return self };
        let mut i = 0;
        while i < parts.len() {
            let part = parts.remove(i);
            // What it would add without that part is known already.
            if !Cfg::All(parts.clone()).and(&part.negated()).implies(known) {
                parts.insert(i, part);
                i += 1;
            }
        }
        if parts.len() == 1 { parts.remove(0) } else { Cfg::All(parts) }
    }

    /// What it says of code that isn't for tests. `None` when only tests have it.
    fn outside_tests(&self) -> Option<Cfg> {
        let test = Atom::named("test");
        let known = |a: &Atom| (*a == test).then_some(false);
        match self.holds(&known) {
            Some(true) => return Some(Cfg::ALWAYS),
            Some(false) => return None,
            None => {}
        }
        // What hangs on `test` alone is settled, and goes.
        let left = |all: &[Cfg]| all.iter().filter(|c| c.holds(&known).is_none()).filter_map(Cfg::outside_tests).collect::<Vec<_>>();
        let one = |mut all: Vec<Cfg>, many: fn(Vec<Cfg>) -> Cfg| if all.len() == 1 { all.remove(0) } else { many(all) };
        Some(match self {
            Cfg::Is(_) => self.clone(),
            Cfg::Not(c) => Cfg::Not(Box::new(c.outside_tests().unwrap_or(Cfg::NEVER))),
            Cfg::All(all) => one(left(all), Cfg::All),
            Cfg::Any(all) => one(left(all), Cfg::Any),
        })
    }

    /// What `attrs` say of the code they are on, as [`Cfgs::at`] has it: what only tests compile is read as any other.
    pub(crate) fn on(attrs: &[Attribute]) -> Cfg {
        if attrs.is_empty() { Cfg::ALWAYS } else { Cfg::of(attrs).outside_tests().unwrap_or(Cfg::ALWAYS) }
    }

    /// What `attrs` say together: each `cfg(..)`, and each that a `cfg_attr(..)` adds.
    fn of(attrs: &[Attribute]) -> Cfg {
        let mut all = Cfg::ALWAYS;
        for a in attrs {
            let syn::Meta::List(list) = &a.meta else { continue };
            // One that doesn't parse compiles in no build: it is read as if it weren't there.
            if list.path.is_ident("cfg") {
                let only = |input: ParseStream<'_>| {
                    let c = input.parse::<Cfg>()?;
                    input.parse::<Option<Token![,]>>()?;
                    Ok(c)
                };
                if let Ok(c) = syn::parse::Parser::parse2(only, list.tokens.clone()) {
                    all = all.and(&c);
                }
            } else if list.path.is_ident("cfg_attr") {
                let when = |input: ParseStream<'_>| {
                    let when = input.parse::<Cfg>()?;
                    input.parse::<Token![,]>()?;
                    Ok((when, Punctuated::<syn::Meta, Token![,]>::parse_terminated(input)?))
                };
                let Ok((when, metas)) = syn::parse::Parser::parse2(when, list.tokens.clone()) else { continue };
                for m in metas {
                    if let syn::Meta::List(l) = m
                        && l.path.is_ident("cfg")
                        && let Ok(c) = syn::parse2::<Cfg>(l.tokens)
                    {
                        all = all.and(&Cfg::Any(vec![Cfg::Not(Box::new(when.clone())), c]));
                    }
                }
            }
        }
        all
    }
}

/// The attributes written on `e` itself. `syn` has no function for this.
pub(crate) fn attrs_of(e: &Expr) -> &[Attribute] {
    macro_rules! attrs {
        ($($kind:ident)*) => { match e { $(Expr::$kind(e) => &e.attrs,)* _ => &[] } };
    }
    attrs!(Array Assign Async Await Binary Block Break Call Cast Closure Const Continue Field ForLoop Group If Index Infer
        Let Lit Loop Macro Match MethodCall Paren Path Range RawAddr Reference Repeat Return Struct Try TryBlock Tuple Unary
        Unsafe While Yield)
}

/// The attributes of a statement that is an expression: the parser puts them on what is written first in it, so those of
/// `#[cfg(a)] x = f();` are on `x`.
pub(crate) fn first_attrs(e: &Expr) -> &[Attribute] {
    match e {
        Expr::Assign(a) => first_attrs(&a.left),
        Expr::Binary(b) => first_attrs(&b.left),
        Expr::Cast(c) => first_attrs(&c.expr),
        e => attrs_of(e),
    }
}

fn item_attrs(i: &syn::Item) -> &[Attribute] {
    macro_rules! attrs {
        ($($kind:ident)*) => { match i { $(syn::Item::$kind(i) => &i.attrs,)* _ => &[] } };
    }
    attrs!(Const Enum ExternCrate Fn ForeignMod Impl Macro Mod Static Struct Trait TraitAlias Type Union Use)
}

/// A piece of code under a `#[cfg(..)]`.
#[derive(Clone, Debug)]
struct Gate {
    /// From its first line and column, both 1-based, to right after its last.
    from: (usize, usize),
    to: (usize, usize),
    bytes: Range<usize>,
    /// Without what `test` says. `None` when only tests compile it.
    cfg: Option<Cfg>,
    /// The innermost gate of the file around it.
    outer: Option<usize>,
}

/// Finds the gates of one file.
#[derive(Default)]
struct Find {
    gates: Vec<Gate>,
}

impl Find {
    fn gate(&mut self, attrs: &[Attribute], span: impl FnOnce() -> Span, is_item: bool) {
        let cfg = Cfg::of(attrs);
        if cfg == Cfg::ALWAYS {
            return;
        }
        let cfg = cfg.outside_tests();
        // An item only tests compile is the reader's to leave out, and is counted as test code.
        if cfg == Some(Cfg::ALWAYS) || (is_item && cfg.is_none()) {
            return;
        }
        let span = span();
        let (from, to) = (span.start(), span.end());
        self.gates.push(Gate {
            from: (from.line, from.column + 1),
            to: (to.line, to.column + 1),
            bytes: span.byte_range(),
            cfg,
            outer: None,
        });
    }

    fn each(&mut self, all: &Punctuated<Expr, Token![,]>) {
        for e in all {
            self.gate(first_attrs(e), || e.span(), false);
        }
    }
}

macro_rules! gated {
    ($($visit:ident $of:ident)*) => {
        $(fn $visit(&mut self, x: &'ast syn::$of) {
            self.gate(&x.attrs, || x.span(), false);
            visit::$visit(self, x);
        })*
    };
}

impl<'ast> Visit<'ast> for Find {
    gated!(visit_arm Arm visit_field Field visit_variant Variant visit_field_value FieldValue visit_field_pat FieldPat
        visit_receiver Receiver visit_pat_type PatType);

    fn visit_item(&mut self, i: &'ast syn::Item) {
        self.gate(item_attrs(i), || i.span(), true);
        visit::visit_item(self, i);
    }

    fn visit_impl_item(&mut self, i: &'ast syn::ImplItem) {
        use syn::ImplItem as I;
        let attrs = match i {
            I::Const(syn::ImplItemConst { attrs, .. })
            | I::Fn(syn::ImplItemFn { attrs, .. })
            | I::Type(syn::ImplItemType { attrs, .. })
            | I::Macro(syn::ImplItemMacro { attrs, .. }) => attrs.as_slice(),
            _ => &[],
        };
        self.gate(attrs, || i.span(), true);
        visit::visit_impl_item(self, i);
    }

    fn visit_trait_item(&mut self, i: &'ast syn::TraitItem) {
        use syn::TraitItem as I;
        let attrs = match i {
            I::Const(syn::TraitItemConst { attrs, .. })
            | I::Fn(syn::TraitItemFn { attrs, .. })
            | I::Type(syn::TraitItemType { attrs, .. })
            | I::Macro(syn::TraitItemMacro { attrs, .. }) => attrs.as_slice(),
            _ => &[],
        };
        self.gate(attrs, || i.span(), true);
        visit::visit_trait_item(self, i);
    }

    fn visit_stmt(&mut self, s: &'ast Stmt) {
        match s {
            Stmt::Local(l) => self.gate(&l.attrs, || s.span(), false),
            Stmt::Expr(e, _) => self.gate(first_attrs(e), || s.span(), false),
            Stmt::Macro(m) => self.gate(&m.attrs, || s.span(), false),
            Stmt::Item(_) => {}
        }
        visit::visit_stmt(self, s);
    }

    fn visit_expr_array(&mut self, a: &'ast syn::ExprArray) {
        self.each(&a.elems);
        visit::visit_expr_array(self, a);
    }

    fn visit_expr_tuple(&mut self, t: &'ast syn::ExprTuple) {
        self.each(&t.elems);
        visit::visit_expr_tuple(self, t);
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        self.each(&c.args);
        visit::visit_expr_call(self, c);
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.each(&m.args);
        visit::visit_expr_method_call(self, m);
    }
}

/// The gates of one file, by where they begin, the outer before the inner.
#[derive(Debug, Default)]
struct Gates {
    all: Vec<Gate>,
    /// What the file as a whole stands under: its own `#![cfg(..)]`, and the `mod name;` that leads to it.
    file: Cfg,
}

impl Gates {
    fn new(mut all: Vec<Gate>, file: Cfg) -> Gates {
        all.sort_by_key(|g| (g.from, std::cmp::Reverse(g.to)));
        let mut around: Vec<usize> = Vec::new();
        for i in 0..all.len() {
            while around.last().is_some_and(|&o| all[o].to <= all[i].from) {
                around.pop();
            }
            all[i].outer = around.last().copied();
            around.push(i);
        }
        Gates { all, file }
    }

    /// The gates around a line and column, the outermost first.
    fn around(&self, at: (usize, usize)) -> Vec<&Gate> {
        let mut out = Vec::new();
        let mut next = self.all.partition_point(|g| g.from <= at).checked_sub(1);
        while let Some(gate) = next.and_then(|i| self.all.get(i)) {
            if at < gate.to {
                out.push(gate);
            }
            next = gate.outer;
        }
        out.reverse();
        out
    }
}

/// Under which `cfg` each place of a tree stands.
#[derive(Debug, Default)]
pub(crate) struct Cfgs {
    files: Vec<Gates>,
}

impl Cfgs {
    pub(crate) fn new(parsed: &Parsed, modules: &Modules) -> Cfgs {
        let mut found: Vec<Find> = Vec::new();
        let mut files = Vec::new();
        for file in parsed.files() {
            let mut find = Find::default();
            find.visit_file(file);
            found.push(find);
            files.push(Cfg::of(&file.attrs).outside_tests().unwrap_or(Cfg::ALWAYS));
        }
        for (file, exprs) in parsed.macros() {
            if let Some(find) = found.get_mut(file) {
                exprs.iter().for_each(|e| find.visit_expr(e));
            }
        }
        let mut cfgs = Cfgs { files: found.into_iter().zip(files).map(|(find, file)| Gates::new(find.gates, file)).collect() };
        // The file of a `mod name;` stands under what that line does.
        let mut done = HashMap::new();
        for file in 0..cfgs.files.len() {
            cfgs.whole(file, modules, &mut done);
        }
        for (file, cfg) in done {
            cfgs.files[file].file = cfg;
        }
        cfgs
    }

    /// What the file `file` stands under, through each `mod name;` that leads to it.
    fn whole(&self, file: usize, modules: &Modules, done: &mut HashMap<usize, Cfg>) -> Cfg {
        if let Some(cfg) = done.get(&file) {
            return cfg.clone();
        }
        // Files that lead to each other are in no crate.
        done.insert(file, Cfg::ALWAYS);
        let mut by: Option<Cfg> = None;
        for site in modules.declared_at(file) {
            let one = self.whole(site.file, modules, done).and(&self.inside(site));
            by = Some(by.map_or(one.clone(), |by| by.or(&one)));
        }
        let cfg = by.unwrap_or_default().and(&self.files.get(file).map_or_default(|g| g.file.clone()));
        done.insert(file, cfg.clone());
        cfg
    }

    /// What `site` stands under in its file.
    fn inside(&self, site: &Site) -> Cfg {
        let gates = self.files.get(site.file).map_or_default(|g| g.around((site.line, site.column)));
        gates.into_iter().filter_map(|g| g.cfg.as_ref()).fold(Cfg::ALWAYS, |all, c| all.and(c))
    }

    /// The predicate of the builds that compile the code at `site`, leaving tests aside.
    pub(crate) fn at(&self, site: &Site) -> Cfg {
        let Some(gates) = self.files.get(site.file) else { return Cfg::ALWAYS };
        if gates.all.is_empty() { gates.file.clone() } else { gates.file.and(&self.inside(site)) }
    }
}

/// One build, as far as it is given. Its features are those that are named, and it is a debug build unless said otherwise.
#[derive(Clone, Debug, Default)]
pub(crate) struct Build {
    given: Vec<(Atom, bool)>,
}

/// What is left of a tree in one build.
pub(crate) struct Left {
    pub(crate) files: Vec<File>,
    /// How many pieces of code the build doesn't compile, those only tests do aside.
    pub(crate) out: usize,
    /// How many pieces stand under a `cfg` that isn't told, and were read.
    pub(crate) unsure: usize,
    /// Whether any text changed.
    pub(crate) changed: bool,
}

impl Build {
    /// What `--cfg`, `--features` and `--release` say, or why they can't all hold.
    pub(crate) fn new(cfgs: &[Cfg], features: &[String], release: bool) -> Result<Build, String> {
        let mut given: Vec<(Atom, bool)> = Vec::new();
        for c in cfgs {
            match c {
                Cfg::Is(a) => given.push((a.plain(), true)),
                Cfg::Not(c) if let Cfg::Is(a) = &**c => given.push((a.plain(), false)),
                _ => return Err(format!("--cfg: `{c}` isn't one name: give each its own --cfg, `name`, `name = \"value\"` or `not(..)`")),
            }
        }
        given.extend(features.iter().map(|f| (Atom { name: "feature".into(), value: Some(f.clone()) }, true)));
        if release {
            given.push((Atom::named("debug_assertions"), false));
        }
        for (i, (a, is)) in given.iter().enumerate() {
            if *is && *a == Atom::named("test") {
                return Err("--cfg: code only compiled for tests is never checked".into());
            }
            for (b, other) in &given[..i] {
                if (a == b && is != other) || (*is && *other && a.excludes(b)) {
                    return Err(format!("--cfg, --features and --release: no build has both {} and {}", say(b, *other), say(a, *is)));
                }
            }
        }
        Ok(Build { given })
    }

    /// Whether the build has `a`. `None` for what isn't given and could be either: a system, a name a build script sets.
    fn has(&self, a: &Atom) -> Option<bool> {
        let a = a.plain();
        if let Some((_, is)) = self.given.iter().find(|(b, _)| *b == a) {
            return Some(*is);
        }
        match (a.name.as_str(), &a.value) {
            ("feature", Some(_)) | ("test", None) => Some(false),
            ("debug_assertions", None) => Some(true),
            _ => self.given.iter().any(|(b, is)| *is && a.excludes(b)).then_some(false),
        }
    }

    /// `tree` without the code this build doesn't compile.
    pub(crate) fn leave_out(&self, tree: &Tree, cfgs: &Cfgs) -> Left {
        let mut left = Left { files: tree.files.clone(), out: 0, unsure: 0, changed: false };
        for (file, gates) in left.files.iter_mut().zip(&cfgs.files) {
            let has = |c: &Cfg| c.holds(&|a| self.has(a));
            let whole = has(&gates.file);
            if whole == Some(false) {
                file.text = blank(&file.text, std::slice::from_ref(&(0..file.text.len())));
                (left.out, left.changed) = (left.out + 1, true);
                continue;
            }
            left.unsure += usize::from(whole.is_none());
            let mut out: Vec<Range<usize>> = Vec::new();
            for g in &gates.all {
                // One in a piece that is out already.
                if out.last().is_some_and(|o| g.bytes.start < o.end) {
                    continue;
                }
                match g.cfg.as_ref().map_or(Some(false), has) {
                    Some(true) => {}
                    Some(false) => {
                        left.out += usize::from(g.cfg.is_some());
                        out.push(g.bytes.start..past_comma(&file.text, g.bytes.end));
                    }
                    None => left.unsure += 1,
                }
            }
            if !out.is_empty() {
                file.text = blank(&file.text, &out);
                left.changed = true;
            }
        }
        left
    }
}

fn say(a: &Atom, is: bool) -> String {
    let c = Cfg::Is(a.clone());
    format!("`{}`", if is { c } else { Cfg::Not(Box::new(c)) })
}

/// `text` with a space for each character in `ranges`, which are in order and apart: lines and columns stay as they are.
fn blank(text: &str, ranges: &[Range<usize>]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for r in ranges {
        out.push_str(text.get(at..r.start).unwrap_or_default());
        let gone = text.get(r.clone()).unwrap_or_default();
        out.extend(gone.chars().map(|c| if matches!(c, '\n' | '\r') { c } else { ' ' }));
        at = r.end;
    }
    out.push_str(text.get(at..).unwrap_or_default());
    out
}

/// The end of what ends at `end`, with the comma that follows it in a list.
fn past_comma(text: &str, end: usize) -> usize {
    let mut rest = text.get(end..).unwrap_or_default();
    loop {
        rest = rest.trim_start();
        if let Some(comment) = rest.strip_prefix("//") {
            rest = comment.split_once('\n').map_or("", |(_, rest)| rest);
        } else if rest.starts_with("/*") {
            let mut depth = 0_usize;
            let ends = rest.as_bytes().windows(2).enumerate().scan(0, |next, (i, two)| {
                if i >= *next && matches!(two, b"/*" | b"*/") {
                    depth = if two == b"/*" { depth + 1 } else { depth - 1 };
                    *next = i + 2;
                    return Some((depth == 0).then_some(i + 2));
                }
                Some(None)
            });
            rest = ends.flatten().next().and_then(|e| rest.get(e..)).unwrap_or_default();
        } else {
            return if rest.starts_with(',') { text.len() - rest.len() + 1 } else { end };
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use rune_a11y_lint::{Names, read_files};

    use super::*;

    fn cfg(text: &str) -> Cfg {
        syn::parse_str(text).expect("a predicate")
    }

    fn build(cfgs: &[&str], features: &[&str], release: bool) -> Result<Build, String> {
        let features: Vec<String> = features.iter().map(ToString::to_string).collect();
        Build::new(&cfgs.iter().map(|c| cfg(c)).collect::<Vec<_>>(), &features, release)
    }

    /// Reads `files`, and gives `look` their tree and its gates.
    fn with_files<T>(files: &[(&str, &str)], look: impl FnOnce(&Tree, &Cfgs) -> T) -> T {
        let files = files.iter().map(|(p, t)| (PathBuf::from(p), t.to_string())).collect();
        let tree = read_files(files, &Names::default()).expect("it parses");
        let parsed = crate::syntax::parse(&tree).expect("it parses");
        let index = crate::syntax::Index::new(&tree, &parsed);
        look(&tree, &index.cfgs)
    }

    #[test]
    fn what_no_build_has_is_told() {
        for (a, b, both) in [
            ("a", "not(a)", false),
            ("a", "b", true),
            ("feature = \"a\"", "not(feature = \"a\")", false),
            ("feature = \"a\"", "feature = \"b\"", true),
            ("all(a, b)", "not(any(a, c))", false),
            ("any(a, b)", "not(a)", true),
            ("target_os = \"macos\"", "target_os = \"linux\"", false),
            ("windows", "target_os = \"windows\"", true),
            ("windows", "target_family = \"unix\"", false),
            ("windows", "not(target_os = \"windows\")", false),
            ("any(target_os = \"macos\", target_os = \"linux\")", "not(any(target_os = \"linux\", target_os = \"macos\"))", false),
            ("true", "false", false),
            ("version(\"1.90\")", "not(version(\"1.90\"))", false),
        ] {
            assert_eq!(cfg(a).and(&cfg(b)).can_hold(), both, "{a} and {b}");
        }
        assert!(cfg("all(a, b)").implies(&cfg("a")) && !cfg("a").implies(&cfg("all(a, b)")));
        assert_eq!(cfg("a").or(&cfg("not(a)")), Cfg::ALWAYS);
        assert_eq!(cfg("a").or(&cfg("b")).to_string(), "any(a, b)");
        assert_eq!([cfg("a").negated(), cfg("not(a)").negated()], [cfg("not(a)"), cfg("a")]);
        // A part that makes no difference isn't said.
        for (a, b, either) in [
            ("a", "all(not(a), b)", "any(a, b)"),
            ("any(a, b)", "all(not(a), not(b), c)", "any(a, b, c)"),
            ("all(a, b)", "all(a, not(b))", "a"),
            ("all(a, b)", "all(c, a)", "any(all(a, b), all(c, a))"),
        ] {
            assert_eq!(cfg(a).or(&cfg(b)).to_string(), either, "{a} or {b}");
        }
        // With too many names to tell, it doesn't grow.
        let names = |n: usize| (0..n).map(|i| cfg(&format!("n{i}"))).reduce(|all, c| all.or(&c)).expect("a name");
        assert_ne!(names(NAMES), Cfg::ALWAYS);
        assert_eq!(names(NAMES + 1), Cfg::ALWAYS);
        assert_eq!(cfg("a").and(&cfg("all(a, feature = \"b\")")).to_string(), "all(a, feature = \"b\")");
    }

    /// Each way three names can hold, tried one by one, says the same.
    #[test]
    fn predicates_are_told_as_trying_each_way_tells_them() {
        let names = ["a", "target_os = \"macos\"", "target_os = \"linux\""].map(cfg);
        let mut some: Vec<Cfg> = names.iter().flat_map(|c| [c.clone(), c.negated()]).collect();
        let one = some.clone();
        for a in &one {
            for b in &one {
                some.push(Cfg::All(vec![a.clone(), b.clone()]));
                some.push(Cfg::Any(vec![a.clone(), b.clone()]));
            }
        }
        // No build has both systems.
        let ways: Vec<usize> = (0..8).filter(|way| way & 6 != 6).collect();
        let holds = |c: &Cfg, way: usize| {
            let known = |a: &Atom| names.iter().position(|n| matches!(n, Cfg::Is(b) if b == a)).map(|i| (way >> i) & 1 == 1);
            c.holds(&known).expect("each name is known")
        };
        for a in &some {
            assert_eq!(a.can_hold(), ways.iter().any(|&w| holds(a, w)), "{a}");
            for b in &some {
                assert_eq!(a.implies(b), ways.iter().all(|&w| !holds(a, w) || holds(b, w)), "{a} implies {b}");
                let either = a.or(b);
                assert!(ways.iter().all(|&w| holds(&either, w) == (holds(a, w) || holds(b, w))), "{a} or {b}: {either}");
            }
        }
    }

    #[test]
    fn what_test_says_is_left_aside() {
        for (written, left) in [
            ("test", None),
            ("all(test, a)", None),
            ("not(test)", Some("all()")),
            ("any(test, a)", Some("a")),
            ("all(not(test), a, b)", Some("all(a, b)")),
            ("not(any(test, a))", Some("not(a)")),
        ] {
            assert_eq!(cfg(written).outside_tests().map(|c| c.to_string()).as_deref(), left, "{written}");
        }
    }

    /// A name that isn't given and that Cargo doesn't settle isn't guessed.
    #[test]
    fn a_build_knows_what_it_is_told() {
        let has = |b: &Build, c: &str| cfg(c).holds(&|a| b.has(a));
        let release = build(&["target_os = \"macos\"", "slow", "not(quick)"], &["a"], true).expect("a build");
        for (c, holds) in [
            ("debug_assertions", Some(false)),
            ("feature = \"a\"", Some(true)),
            ("feature = \"b\"", Some(false)),
            ("target_os = \"linux\"", Some(false)),
            ("windows", Some(false)),
            ("unix", None),
            ("slow", Some(true)),
            ("quick", Some(false)),
            ("other", None),
            ("any(other, slow)", Some(true)),
            ("test", Some(false)),
        ] {
            assert_eq!(has(&release, c), holds, "{c}");
        }
        assert_eq!(has(&build(&["slow"], &[], false).expect("a build"), "debug_assertions"), Some(true));
        assert!(build(&["debug_assertions"], &[], true).is_err());
        assert!(build(&["windows", "unix"], &[], false).is_err());
        assert!(build(&["not(feature = \"a\")"], &["a"], false).is_err());
        assert!(build(&["any(a, b)"], &[], false).is_err());
        assert!(build(&["test"], &[], false).is_err());
    }

    /// Whatever goes, what stays has its line and column, and is still Rust.
    #[test]
    fn what_a_build_leaves_out_is_blanked_where_it_stands() {
        for (text, left, out) in [
            ("#[cfg(x)] fn a() {}\nfn b() {}\n", "                   \nfn b() {}\n", 1),
            ("fn a() { /* \u{e9} */ #[cfg(x)] f(\"\u{e9}\u{e9}\"); g() }", "fn a() { /* \u{e9} */                    g() }", 1),
            ("fn a() { #[cfg(x)] y = f(); g() }", "fn a() {                    g() }", 1),
            ("fn a() { [#[cfg(x)] b /* , */ , c] }", "fn a() { [                      c] }", 1),
            ("fn a() { b(c, #[cfg(x)] d) }", "fn a() { b(c,            ) }", 1),
            ("fn a() { match b { #[cfg(x)] 1 => c, _ => d } }", "fn a() { match b {                   _ => d } }", 1),
            ("fn a(#[cfg(x)] b: u8, c: u8) {}", "fn a(                 c: u8) {}", 1),
            ("struct A { #[cfg(x)] b: u8, c: u8 }", "struct A {                  c: u8 }", 1),
            ("fn a() { vec![{ #[cfg(x)] b(); c() }] }", "fn a() { vec![{                c() }] }", 1),
            ("impl A { #[cfg(x)] fn b() {} fn c() {} }", "impl A {                     fn c() {} }", 1),
            // One in another is one piece.
            ("#[cfg(x)] mod a { #[cfg(x)] fn b() {} }", "                                       ", 1),
            ("#[cfg_attr(not(x), cfg(x))] fn a() {}", "                                     ", 1),
            // The reader leaves out tests; a statement of theirs goes, and isn't counted.
            ("#[cfg(test)] fn a() {}", "#[cfg(test)] fn a() {}", 0),
            ("fn a() { #[cfg(test)] b(); }", "fn a() {                   }", 0),
            ("#![cfg(x)]\nfn a() {}", "          \n         ", 1),
        ] {
            let after = with_files(&[("a.rs", text)], |tree, cfgs| build(&["not(x)"], &[], false).expect("a build").leave_out(tree, cfgs));
            assert_eq!((after.files[0].text.as_str(), after.out), (left, out), "{text}");
            assert!(syn::parse_file(&after.files[0].text).is_ok(), "{text}");
        }
    }

    /// `#[cfg(x)] mod name;` stands for all of the file, and of those under it, unless something else leads there too.
    #[test]
    fn a_file_stands_under_what_declares_it() {
        let files = [
            (
                "src/lib.rs",
                "#[cfg(x)]\nmod a;\nmod b { #[cfg(y)] pub mod c; }\n#[cfg(x)] #[path = \"d.rs\"] mod d;\n#[path = \"d.rs\"] mod e;\n",
            ),
            ("src/a.rs", "#[cfg(z)] mod deep;\nfn f() {}\n"),
            ("src/a/deep.rs", "fn f() { g(); }\n"),
            ("src/b/c.rs", "#![cfg(z)]\nfn f() {}\n"),
            ("src/d.rs", "fn f() {}\n"),
        ];
        with_files(&files, |tree, cfgs| {
            let at = |file: usize, line| cfgs.at(&Site { file, line, column: 1 }).to_string();
            assert_eq!([at(1, 2), at(2, 1), at(3, 2), at(4, 1)], ["x", "all(x, z)", "all(y, z)", "all()"]);
            let left = build(&["not(x)"], &[], false).expect("a build").leave_out(tree, cfgs);
            let empty: Vec<bool> = left.files.iter().map(|f| f.text.trim().is_empty()).collect();
            assert_eq!(empty, [false, true, true, false, false]);
        });
    }
}
