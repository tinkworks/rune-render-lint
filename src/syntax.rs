//! What the rules read that the reader leaves to its caller: the bodies of functions and closures, each file's `use`
//! items, and the types the tree's structs give their fields. The reader names a body by its place, and says to parse
//! [`Tree::text`] for more; here each file is parsed once and its bodies are found by their bytes.

use std::collections::{HashMap, HashSet};
use std::ops::RangeInclusive;

use crate::cfg::Cfgs;
use crate::scope::{Aliases, Module, Modules, Origin};
use proc_macro2::{Span, TokenStream};
use rune_a11y_lint::{Place, Tree};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, Token};

/// Where a finding is: a file of the tree, a line and a column, both 1-based, the column in characters.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Site {
    pub(crate) file: usize,
    pub(crate) line: usize,
    pub(crate) column: usize,
}

impl Site {
    pub(crate) fn of(file: usize, span: Span) -> Site {
        let at = span.start();
        Site { file, line: at.line, column: at.column + 1 }
    }

    pub(crate) fn from_place(p: &Place) -> Site {
        Site { file: p.file, line: p.line, column: p.column }
    }

    /// `file:line:column`.
    pub(crate) fn show(&self, tree: &Tree) -> String {
        let path = tree.files.get(self.file).map_or_else(String::new, |f| f.path.display().to_string());
        format!("{path}:{}:{}", self.line, self.column)
    }
}

/// The code of a function or a closure.
#[derive(Clone, Copy)]
pub(crate) enum Body<'a> {
    Fn(&'a syn::Signature, &'a syn::Block),
    Closure(&'a syn::ExprClosure),
}

impl<'a> Body<'a> {
    /// The names of its type parameters: a parameter of one of these types could be anything.
    pub(crate) fn generics(&self) -> Vec<String> {
        match self {
            Body::Fn(sig, _) => sig.generics.type_params().map(|p| p.ident.to_string()).collect(),
            Body::Closure(_) => Vec::new(),
        }
    }

    /// Its parameters, `self` as `self`, each with its type as written when it has one.
    pub(crate) fn params(&self) -> Vec<(Option<String>, Option<&'a syn::Type>)> {
        match self {
            Body::Fn(sig, _) => sig
                .inputs
                .iter()
                .map(|i| match i {
                    syn::FnArg::Receiver(_) => (Some("self".to_string()), None),
                    syn::FnArg::Typed(t) => (pat_name(&t.pat), Some(&*t.ty)),
                })
                .collect(),
            Body::Closure(c) => c
                .inputs
                .iter()
                .map(|p| match p {
                    syn::Pat::Type(t) => (pat_name(&t.pat), Some(&*t.ty)),
                    p => (pat_name(p), None),
                })
                .collect(),
        }
    }
}

/// The name a pattern binds when it is one name: `s`, `mut s`, `&mut s`.
pub(crate) fn pat_name(p: &syn::Pat) -> Option<String> {
    match p {
        syn::Pat::Ident(i) if i.subpat.is_none() => Some(i.ident.to_string()),
        syn::Pat::Reference(r) => pat_name(&r.pat),
        syn::Pat::Type(t) => pat_name(&t.pat),
        syn::Pat::Paren(p) => pat_name(&p.pat),
        _ => None,
    }
}

/// The pattern of a `match` arm without its guard, and the guard.
pub(crate) fn unguarded(p: &syn::Pat) -> (&syn::Pat, Option<&Expr>) {
    if let syn::Pat::Guard(g) = p { (&g.pat, Some(&g.guard)) } else { (p, None) }
}

/// Every name a pattern binds.
pub(crate) fn pat_names(p: &syn::Pat) -> Vec<String> {
    struct Names(Vec<String>);
    impl Visit<'_> for Names {
        fn visit_pat_ident(&mut self, i: &syn::PatIdent) {
            self.0.push(i.ident.to_string());
            visit::visit_pat_ident(self, i);
        }
        /// A pattern may hold a constant's block or a range: no names in those.
        fn visit_expr(&mut self, _: &Expr) {}
    }
    let mut names = Names(Vec::new());
    names.visit_pat(p);
    names.0
}

/// What is known of each name in a body, block by block: a name bound again hides the one before it, also when nothing
/// is known of the new one.
#[derive(Clone, Debug)]
pub(crate) struct Scopes<T>(Vec<HashMap<String, Option<T>>>);

impl<T> Scopes<T> {
    pub(crate) fn new() -> Scopes<T> {
        Scopes(vec![HashMap::new()])
    }

    pub(crate) fn enter(&mut self) {
        self.0.push(HashMap::new());
    }

    pub(crate) fn leave(&mut self) {
        self.0.pop();
    }

    pub(crate) fn bind(&mut self, name: String, known: Option<T>) {
        if let Some(scope) = self.0.last_mut() {
            scope.insert(name, known);
        }
    }

    /// Whether the body binds this name, known or not.
    pub(crate) fn is_bound(&self, name: &str) -> bool {
        self.0.iter().any(|s| s.contains_key(name))
    }

    /// What is known of the binding of this name that is in sight.
    pub(crate) fn get(&self, name: &str) -> Option<&T> {
        self.0.iter().rev().find_map(|s| s.get(name))?.as_ref()
    }
}

/// The last name of a type as written, through references and parentheses: `&mut State` is `State`, `rune::Tx` is `Tx`.
pub(crate) fn type_name(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        syn::Type::Reference(r) => type_name(&r.elem),
        syn::Type::Paren(p) => type_name(&p.elem),
        syn::Type::Group(g) => type_name(&g.elem),
        _ => None,
    }
}

/// The path of a type as written, through references and parentheses.
pub(crate) fn type_path(ty: &syn::Type) -> Option<&syn::Path> {
    if let syn::Type::Path(p) = peel_type(ty) { Some(&p.path) } else { None }
}

/// The path of a type as written, or of what it points to when it is an `Arc`, `Rc` or `Box`: `Arc<rune::Pixels>` is
/// `rune::Pixels`.
pub(crate) fn deref_type_path(ty: &syn::Type) -> Option<Vec<String>> {
    let path = type_path(ty)?;
    let last = path.segments.last()?;
    if matches!(last.ident.to_string().as_str(), "Arc" | "Rc" | "Box")
        && let syn::PathArguments::AngleBracketed(a) = &last.arguments
        && let Some(syn::GenericArgument::Type(inner)) = a.args.first()
    {
        return deref_type_path(inner);
    }
    Some(names(path))
}

fn peel_type(ty: &syn::Type) -> &syn::Type {
    match ty {
        syn::Type::Reference(r) => peel_type(&r.elem),
        syn::Type::Paren(p) => peel_type(&p.elem),
        syn::Type::Group(g) => peel_type(&g.elem),
        ty => ty,
    }
}

/// Every file parsed, and the arguments of each macro that are expressions, parsed too.
pub(crate) struct Parsed {
    files: Vec<syn::File>,
    macros: Vec<(usize, std::ops::Range<usize>, Punctuated<Expr, Token![,]>)>,
}

/// Parses every file of `tree`. The reader parsed each already, so a failure here is one this tool can't read past.
pub(crate) fn parse(tree: &Tree) -> Result<Parsed, String> {
    let mut parsed = Parsed { files: Vec::new(), macros: Vec::new() };
    // One thread: what the parser makes holds spans that only the thread that made them can place.
    for (i, file) in tree.files.iter().map(parse_one).enumerate() {
        let (file, macros) = file?;
        parsed.files.push(file);
        parsed.macros.extend(macros.into_iter().map(|(range, exprs)| (i, range, exprs)));
    }
    Ok(parsed)
}

impl Parsed {
    /// By file.
    pub(crate) fn files(&self) -> &[syn::File] {
        &self.files
    }

    /// The arguments of each macro that are expressions, with its file.
    pub(crate) fn macros(&self) -> impl Iterator<Item = (usize, &Punctuated<Expr, Token![,]>)> {
        self.macros.iter().map(|(file, _, exprs)| (*file, exprs))
    }
}

type MacroArgs = Vec<(std::ops::Range<usize>, Punctuated<Expr, Token![,]>)>;

fn parse_one(f: &rune_a11y_lint::File) -> Result<(syn::File, MacroArgs), String> {
    // A shebang is no token. As a comment of the same length it moves nothing, as in the reader.
    let shebang = f.text.strip_prefix("#!").filter(|rest| !rest.trim_start().starts_with('[')).map(|rest| format!("//{rest}"));
    let file = syn::parse_file(shebang.as_deref().unwrap_or(&f.text)).map_err(|e| {
        let at = e.span().start();
        format!("{}:{}:{}: {e}", f.path.display(), at.line, at.column + 1)
    })?;
    let mut found = MacroBodies { todo: Vec::new() };
    found.visit_file(&file);
    let mut macros = Vec::new();
    while let Some(tokens) = found.todo.pop() {
        let Some((range, exprs)) = macro_args(tokens) else { continue };
        exprs.iter().for_each(|e| found.visit_expr(e));
        macros.push((range, exprs));
    }
    Ok((file, macros))
}

/// Enough for code nested as deep as the reader lets through. Only what is used takes memory.
const STACK: usize = 1 << 28;

/// `work` on each file of `tree`, in their order, on as many threads as there are cores. What it gives back can't hold
/// a span: a span is placed by the thread that made it.
pub(crate) fn per_file<T: Send>(tree: &Tree, work: impl Fn(&rune_a11y_lint::File) -> T + Sync) -> Vec<T> {
    let cores = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
    let chunk = tree.files.len().div_ceil(cores).max(1);
    let work = &work;
    std::thread::scope(|s| {
        let threads: Vec<_> = (tree.files.chunks(chunk))
            .map(|files| std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, move || files.iter().map(work).collect::<Vec<T>>()))
            .collect();
        let mut out = Vec::new();
        for t in threads {
            // A thread that can't start, or panics, is the rules' own panic: `main` says nothing was checked.
            match t.map(std::thread::ScopedJoinHandle::join) {
                Ok(Ok(done)) => out.extend(done),
                _ => panic!("a thread to read files on failed"),
            }
        }
        out
    })
}

/// The arguments of a macro, when they are expressions: `format!("{}", a)`, `vec![a, b]`.
fn macro_args(tokens: TokenStream) -> Option<(std::ops::Range<usize>, Punctuated<Expr, Token![,]>)> {
    use syn::parse::Parser;
    let range = token_range(&tokens)?;
    let exprs = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(tokens).ok()?;
    Some((range, exprs))
}

/// From the first token's start to the last one's end.
fn token_range(tokens: &TokenStream) -> Option<std::ops::Range<usize>> {
    let mut all = tokens.clone().into_iter();
    let start = all.next()?.span().byte_range();
    let end = all.last().map_or(start.end, |t| t.span().byte_range().end);
    Some(start.start..end)
}

struct MacroBodies {
    todo: Vec<TokenStream>,
}

impl Visit<'_> for MacroBodies {
    fn visit_macro(&mut self, m: &syn::Macro) {
        self.todo.push(m.tokens.clone());
    }
}

/// The bodies of a tree, by their places, and what is known of its names.
pub(crate) struct Index<'a> {
    bodies: HashMap<(usize, usize, usize), Body<'a>>,
    /// For each `fn` item with a body, the lines from its first, a doc comment's or an attribute's, to that of its `fn`.
    heads: HashMap<(usize, usize, usize), RangeInclusive<usize>>,
    macros: HashMap<(usize, usize, usize), &'a Punctuated<Expr, Token![,]>>,
    /// Under which `cfg` each place stands.
    pub(crate) cfgs: Cfgs,
    /// The tree's modules, and where each name in one comes from.
    pub(crate) modules: Modules,
    /// The modules that declare a struct, enum, union, trait or type alias of each name: more than once when it is there
    /// for several systems.
    pub(crate) types: HashMap<String, Vec<usize>>,
    pub(crate) traits: HashSet<String>,
    /// The types with an `impl` that is no trait's, each with its module.
    implemented: Vec<(usize, String)>,
    /// For each name of a field of the tree's structs, the path of each type it is given, through `Arc`, `Rc` and `Box`,
    /// and the module that says so; empty for a type that is no path.
    pub(crate) fields: HashMap<String, HashSet<(usize, Vec<String>)>>,
    /// For each field of a struct of the tree's, by its module, the struct's name and its own, the path of its type, through
    /// `Arc`, `Rc` and `Box`: `None` for a type parameter, a type that is no path, and a struct declared twice.
    pub(crate) fields_of: HashMap<(usize, String, String), Option<Vec<String>>>,
    /// What each `type A = B;` stands for, when that is a path without arguments.
    pub(crate) aliases: Aliases,
    /// The same, through `Arc`, `Rc` and `Box`, whatever its arguments.
    pub(crate) deref_aliases: Aliases,
}

impl<'a> Index<'a> {
    pub(crate) fn new(tree: &Tree, parsed: &'a Parsed) -> Index<'a> {
        let mut index = Index {
            bodies: HashMap::new(),
            heads: HashMap::new(),
            macros: HashMap::new(),
            cfgs: Cfgs::default(),
            modules: Modules::new(tree),
            types: HashMap::new(),
            traits: HashSet::new(),
            implemented: Vec::new(),
            fields: HashMap::new(),
            fields_of: HashMap::new(),
            aliases: Aliases::new(),
            deref_aliases: Aliases::new(),
        };
        for (i, file) in parsed.files.iter().enumerate() {
            let len = tree.files.get(i).map_or(0, |f| f.text.len());
            let module = index.modules.add(i, 0..len, None);
            Collect { file: i, index: &mut index, module, in_tests: false }.visit_file(file);
        }
        index.modules.link();
        index.cfgs = Cfgs::new(parsed, &index.modules);
        // An `impl` of a type's own stands in the type's crate: when nothing in sight declares it, a macro does.
        for (module, name) in std::mem::take(&mut index.implemented) {
            if index.modules.origin(module, std::slice::from_ref(&name), true) == Origin::Missing {
                index.types.entry(name.clone()).or_default().push(module);
                index.modules.declare(module, name);
            }
        }
        for (file, range, exprs) in &parsed.macros {
            index.macros.insert((*file, range.start, range.end), exprs);
            let module = index.modules.at(*file, range.start);
            let mut c = Collect { file: *file, index: &mut index, module, in_tests: false };
            exprs.iter().for_each(|e| c.visit_expr(e));
        }
        index
    }

    /// The function or closure whose place is `place`.
    pub(crate) fn body(&self, place: &Place) -> Option<Body<'a>> {
        self.bodies.get(&(place.file, place.bytes.start, place.bytes.end)).copied()
    }

    /// The lines, 1-based, from the first of the `fn` item whose place is `place`, its doc comments and attributes
    /// included, to that of its `fn`. `None` for a closure.
    pub(crate) fn head(&self, place: &Place) -> Option<&RangeInclusive<usize>> {
        self.heads.get(&(place.file, place.bytes.start, place.bytes.end))
    }

    /// Whether a function or closure begins and ends at these bytes.
    pub(crate) fn is_body(&self, file: usize, span: Span) -> Option<(usize, usize, usize)> {
        let r = span.byte_range();
        self.bodies.contains_key(&(file, r.start, r.end)).then_some((file, r.start, r.end))
    }

    /// The arguments of the macro `m` of `file`, when they are expressions.
    pub(crate) fn macro_args(&self, file: usize, m: &syn::Macro) -> Option<&'a Punctuated<Expr, Token![,]>> {
        let range = token_range(&m.tokens)?;
        self.macros.get(&(file, range.start, range.end)).copied()
    }

    /// The full path in another crate that a path written in `module` stands for, through its `use` items: `fs::read` is
    /// `std::fs::read` after `use std::fs;`. `None` when it is the tree's, or can't be told.
    pub(crate) fn full_path(&self, module: usize, path: &[String]) -> Option<Vec<String>> {
        self.modules.foreign_path(module, path)
    }
}

struct Collect<'i, 'a> {
    file: usize,
    index: &'i mut Index<'a>,
    module: usize,
    /// Whether this is in a `#[cfg(test)]` module: its `use` items say nothing of the code that is checked.
    in_tests: bool,
}

impl Collect<'_, '_> {
    fn use_tree(&mut self, prefix: &mut Vec<String>, tree: &syn::UseTree, private: bool) {
        match tree {
            syn::UseTree::Path(p) => {
                prefix.push(p.ident.to_string());
                self.use_tree(prefix, &p.tree, private);
                prefix.pop();
            }
            syn::UseTree::Name(n) if n.ident == "self" => self.add_use(prefix.last().cloned(), prefix.clone(), private),
            syn::UseTree::Name(n) => self.add_use(Some(n.ident.to_string()), with(prefix, n.ident.to_string()), private),
            syn::UseTree::Rename(r) if r.ident == "self" => self.add_use(Some(r.rename.to_string()), prefix.clone(), private),
            syn::UseTree::Rename(r) => self.add_use(Some(r.rename.to_string()), with(prefix, r.ident.to_string()), private),
            syn::UseTree::Glob(_) => self.here().globs.push(prefix.clone()),
            syn::UseTree::Group(g) => g.items.iter().for_each(|t| self.use_tree(prefix, t, private)),
        }
    }

    fn here(&mut self) -> &mut Module {
        &mut self.index.modules.all[self.module]
    }

    /// Adds a type this module declares.
    fn add_type(&mut self, name: String, vis: &syn::Visibility) {
        if !self.in_tests {
            self.index.types.entry(name.clone()).or_default().push(self.module);
        }
        self.hide(&name, vis);
        self.here().types.insert(name);
    }

    fn hide(&mut self, name: &str, vis: &syn::Visibility) {
        if matches!(vis, syn::Visibility::Inherited) {
            self.here().private.insert(name.to_string());
        }
    }

    fn add_use(&mut self, name: Option<String>, path: Vec<String>, private: bool) {
        let Some(name) = name.filter(|n| n != "_") else { return };
        if private {
            self.here().private.insert(name.clone());
        }
        let paths = self.here().uses.entry(name).or_default();
        if !paths.contains(&path) {
            paths.push(path);
        }
    }
}

/// The lines from the first of the `fn` item at `item` to that of its `fn`.
fn head(item: Span, sig: &syn::Signature) -> RangeInclusive<usize> {
    item.start().line..=sig.fn_token.span.start().line
}

fn with(prefix: &[String], last: String) -> Vec<String> {
    prefix.iter().cloned().chain([last]).collect()
}

impl<'a> Visit<'a> for Collect<'_, 'a> {
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        let was = self.in_tests;
        self.in_tests |= m.attrs.iter().any(|a| a.path().is_ident("cfg") && a.parse_args::<syn::Path>().is_ok_and(|p| p.is_ident("test")));
        let name = m.ident.to_string();
        self.hide(&name, &m.vis);
        if m.content.is_some() {
            let outer = self.module;
            self.module = self.index.modules.add(self.file, m.span().byte_range(), Some((outer, name)));
            visit::visit_item_mod(self, m);
            self.module = outer;
        } else {
            let path = m.attrs.iter().filter(|a| a.path().is_ident("path")).find_map(|a| match &a.meta {
                syn::Meta::NameValue(syn::MetaNameValue { value: Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }), .. }) => {
                    Some(s.value())
                }
                _ => None,
            });
            let site = Site::of(self.file, m.ident.span());
            self.here().declared.push((name, path, site));
        }
        self.in_tests = was;
    }

    fn visit_item_use(&mut self, u: &'a syn::ItemUse) {
        if self.in_tests {
            return;
        }
        let mut prefix = Vec::new();
        self.use_tree(&mut prefix, &u.tree, matches!(u.vis, syn::Visibility::Inherited));
    }

    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        let key = (self.file, f.sig.fn_token.span.byte_range().start, f.block.brace_token.span.close().byte_range().end);
        self.index.bodies.insert(key, Body::Fn(&f.sig, &f.block));
        self.index.heads.insert(key, head(f.span(), &f.sig));
        let name = f.sig.ident.to_string();
        self.hide(&name, &f.vis);
        self.here().functions.insert(name);
        visit::visit_item_fn(self, f);
    }

    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        let key = (self.file, f.sig.fn_token.span.byte_range().start, f.block.brace_token.span.close().byte_range().end);
        self.index.bodies.insert(key, Body::Fn(&f.sig, &f.block));
        self.index.heads.insert(key, head(f.span(), &f.sig));
        visit::visit_impl_item_fn(self, f);
    }

    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        if let Some(block) = &f.default {
            let key = (self.file, f.sig.fn_token.span.byte_range().start, block.brace_token.span.close().byte_range().end);
            self.index.bodies.insert(key, Body::Fn(&f.sig, block));
            self.index.heads.insert(key, head(f.span(), &f.sig));
        }
        visit::visit_trait_item_fn(self, f);
    }

    fn visit_expr_closure(&mut self, c: &'a syn::ExprClosure) {
        let r = c.span().byte_range();
        self.index.bodies.insert((self.file, r.start, r.end), Body::Closure(c));
        visit::visit_expr_closure(self, c);
    }

    fn visit_item_struct(&mut self, s: &'a syn::ItemStruct) {
        self.add_type(s.ident.to_string(), &s.vis);
        let generics: Vec<String> = s.generics.type_params().map(|p| p.ident.to_string()).collect();
        for (i, f) in s.fields.iter().enumerate() {
            let name = f.ident.as_ref().map_or_else(|| i.to_string(), ToString::to_string);
            let ty = deref_type_path(&f.ty).filter(|p| !matches!(p.as_slice(), [one] if generics.contains(one)));
            self.index.fields_of.entry((self.module, s.ident.to_string(), name)).and_modify(|t| *t = None).or_insert(ty);
            if let Some(name) = &f.ident {
                // A tuple or a function pointer has no path.
                let ty = deref_type_path(&f.ty).unwrap_or_default();
                self.index.fields.entry(name.to_string()).or_default().insert((self.module, ty));
            }
        }
        visit::visit_item_struct(self, s);
    }

    fn visit_item_impl(&mut self, i: &'a syn::ItemImpl) {
        if i.trait_.is_none()
            && let Some(name) = type_path(&i.self_ty).and_then(|p| p.get_ident())
        {
            self.index.implemented.push((self.module, name.to_string()));
        }
        visit::visit_item_impl(self, i);
    }

    fn visit_item_enum(&mut self, e: &'a syn::ItemEnum) {
        self.add_type(e.ident.to_string(), &e.vis);
        visit::visit_item_enum(self, e);
    }

    fn visit_item_union(&mut self, u: &'a syn::ItemUnion) {
        self.add_type(u.ident.to_string(), &u.vis);
        visit::visit_item_union(self, u);
    }

    fn visit_item_trait(&mut self, t: &'a syn::ItemTrait) {
        self.add_type(t.ident.to_string(), &t.vis);
        self.index.traits.insert(t.ident.to_string());
        visit::visit_item_trait(self, t);
    }

    fn visit_item_type(&mut self, t: &'a syn::ItemType) {
        self.add_type(t.ident.to_string(), &t.vis);
        let key = (self.module, t.ident.to_string());
        let plain = type_path(&t.ty).filter(|p| p.segments.iter().all(|s| s.arguments.is_empty())).map(names);
        self.index.aliases.insert(key.clone(), plain);
        self.index.deref_aliases.insert(key, deref_type_path(&t.ty));
        visit::visit_item_type(self, t);
    }
}

/// The names of a path: `std::fs::read` is `["std", "fs", "read"]`.
pub(crate) fn names(path: &syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use rune_a11y_lint::{Names, read_files};

    use super::*;

    fn tree(text: &str) -> Tree {
        read_files(vec![(PathBuf::from("a.rs"), text.to_string())], &Names::default()).expect("it parses")
    }

    #[test]
    fn every_function_and_closure_of_the_reader_has_its_body() {
        let tree = tree(concat!(
            "#!/usr/bin/env run\n",
            "pub fn view() -> El { let go = move |s: &mut S| s.go(); row().on_press(|s| s.n += 1).on_drag(go) }\n",
            "impl S { pub(crate) fn open(&mut self) {} }\n",
            "trait T { fn t(&self) -> u8 { 1 } }\n",
            "fn m() -> El { row().children(vec![row().on_press(|s| {})]) }\n",
        ));
        let parsed = parse(&tree).expect("it parses");
        let index = Index::new(&tree, &parsed);
        for f in &tree.functions {
            assert!(index.body(&f.place).is_some(), "{}", f.name);
        }
        for arg in tree.chains.iter().flat_map(|c| &c.calls).flat_map(|c| &c.args) {
            assert!(index.body(&arg.place).is_some() == (arg.kind == rune_a11y_lint::ArgKind::Closure), "{}", tree.text(&arg.place));
        }
    }

    #[test]
    fn a_path_is_followed_through_its_use() {
        let tree = tree(concat!(
            "use std::{fs, thread::sleep as nap};\nuse std::fs::{self as f2, File};\nuse tokio::fs as tfs;\nuse rune::*;\n",
            "mod inner { use other::fs; }\n",
        ));
        let parsed = parse(&tree).expect("it parses");
        let index = Index::new(&tree, &parsed);
        let full = |p: &str| index.full_path(0, &p.split("::").map(String::from).collect::<Vec<_>>()).map(|p| p.join("::"));
        assert_eq!(full("nap"), Some("std::thread::sleep".into()));
        assert_eq!(full("f2::read"), Some("std::fs::read".into()));
        assert_eq!(full("File::open"), Some("std::fs::File::open".into()));
        assert_eq!(full("tfs::read"), Some("tokio::fs::read".into()));
        assert_eq!(full("std::fs::write"), Some("std::fs::write".into()));
        // A module's `use` is its own.
        assert_eq!(full("fs::read"), Some("std::fs::read".into()));
        assert_eq!(index.full_path(1, &["fs".into(), "read".into()]).map(|p| p.join("::")), Some("other::fs::read".into()));
        assert_eq!(full("read"), None);
        assert_eq!(index.modules.origin(0, &["read".into()], false), crate::scope::Origin::ForeignGlob(vec!["rune".into()]));
    }
}
