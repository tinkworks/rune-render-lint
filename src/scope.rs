//! What a name stands for: the tree's modules, their `use` items, and where each leads. A name another crate gives isn't
//! the tree's, though the tree has one like it. What can't be told is [`Origin::Unknown`] or [`Origin::Missing`], never
//! the likeliest.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

use rune_a11y_lint::Tree;

use crate::syntax::Site;

/// A module of the tree: a file, or a `mod name { .. }` in one.
#[derive(Debug)]
pub(crate) struct Module {
    pub(crate) file: usize,
    /// Its bytes in the file.
    pub(crate) range: std::ops::Range<usize>,
    /// `None` for a crate's root, and for a file no `mod name;` of the tree leads to.
    parent: Option<usize>,
    children: HashMap<String, usize>,
    /// Each `mod name;`, with its `#[path = ".."]` and where it stands.
    pub(crate) declared: Vec<(String, Option<String>, Site)>,
    /// Each name a `use` brings in, and the paths it may stand for.
    pub(crate) uses: HashMap<String, Vec<Vec<String>>>,
    /// The paths of its `use ..::*`.
    pub(crate) globs: Vec<Vec<String>>,
    /// Where each of those leads, once [`Modules::link`] ran.
    from: Vec<Origin>,
    pub(crate) functions: HashSet<String>,
    pub(crate) types: HashSet<String>,
    /// The names that are private to it: a `use ..::*` from outside doesn't bring them in.
    pub(crate) private: HashSet<String>,
}

/// Where a name comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Origin {
    Module(usize),
    /// A function or a type a module of the tree defines.
    Item(usize, String),
    /// Another crate's, by its path there: `std::fs::read`.
    Foreign(Vec<String>),
    /// Another crate's, through a `use krate::*`: one of these crates.
    ForeignGlob(Vec<String>),
    /// Nothing in sight gives it: a type parameter, the prelude, what a macro makes.
    Missing,
    /// Several things may, or something out of sight.
    Unknown,
}

/// What was found for a path in a module, and whether something was looked for in it.
type Known = HashMap<(usize, Vec<String>, bool), Origin>;

/// The modules of a tree.
#[derive(Debug, Default)]
pub(crate) struct Modules {
    pub(crate) all: Vec<Module>,
    /// For each file, its module, then those in it.
    files: Vec<Vec<usize>>,
    paths: Vec<PathBuf>,
    /// For each file, every `mod name;` that leads to it.
    declared_at: HashMap<usize, Vec<Site>>,
    known: RefCell<Known>,
}

/// The crates whose code this tool knows by name.
pub(crate) fn is_known_crate(first: &str) -> bool {
    matches!(first, "std" | "core" | "alloc") || first.starts_with("rune")
}

/// `path` without `.` and `..`.
fn plain(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir if out.file_name().is_some() => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// The names being looked up, each in its module, one for the other: a cycle of `use` items ends there.
#[derive(Clone, Debug, Default)]
struct Seen {
    now: HashSet<(usize, String, bool)>,
    steps: usize,
}

/// How many names are looked up for one path before it is said to be unknown: `use` items can branch without end.
const STEPS: usize = 2_000;

/// In how many rounds the paths of all `use ..::*` are followed: one may lead through another.
const ROUNDS: usize = 8;

impl Modules {
    pub(crate) fn new(tree: &Tree) -> Modules {
        Modules { paths: tree.files.iter().map(|f| plain(&f.path)).collect(), ..Modules::default() }
    }

    /// Adds the module of the file `file`, or one in `parent`.
    pub(crate) fn add(&mut self, file: usize, range: std::ops::Range<usize>, parent: Option<(usize, String)>) -> usize {
        let id = self.all.len();
        if self.files.len() <= file {
            self.files.resize_with(file + 1, Vec::new);
        }
        self.files[file].push(id);
        if let Some((parent, name)) = &parent
            && let Some(p) = self.all.get_mut(*parent)
        {
            p.children.insert(name.clone(), id);
        }
        self.all.push(Module {
            file,
            range,
            parent: parent.map(|(p, _)| p),
            children: HashMap::new(),
            declared: Vec::new(),
            uses: HashMap::new(),
            globs: Vec::new(),
            from: Vec::new(),
            functions: HashSet::new(),
            types: HashSet::new(),
            private: HashSet::new(),
        });
        id
    }

    /// Adds a type that the module `m` has though no item says so.
    pub(crate) fn declare(&mut self, m: usize, name: String) {
        self.all[m].types.insert(name);
        self.known.borrow_mut().clear();
    }

    /// Finds the file of each `mod name;`, once every file was added.
    pub(crate) fn link(&mut self) {
        let by_path: HashMap<PathBuf, usize> = self.paths.iter().cloned().enumerate().map(|(i, p)| (p, i)).collect();
        for m in 0..self.all.len() {
            for (name, given, site) in self.all[m].declared.clone() {
                let file = self.places_of(m, &name, given.as_deref()).iter().find_map(|p| by_path.get(p)).copied();
                if let Some(f) = file {
                    self.declared_at.entry(f).or_default().push(site);
                }
                let Some(&child) = file.and_then(|f| self.files.get(f)).and_then(|f| f.first()) else { continue };
                if child != m && self.all[child].parent.is_none() && self.root(m) != child {
                    self.all[child].parent = Some(m);
                    self.all[m].children.insert(name, child);
                }
            }
        }
        for round in 0..ROUNDS {
            let mut changed = false;
            for m in 0..self.all.len() {
                for g in 0..self.all[m].globs.len() {
                    let to = self.import(m, &self.all[m].globs[g], true, &mut Seen::default());
                    let from = &mut self.all[m].from;
                    if from.get(g) != Some(&to) {
                        changed = true;
                        let to = if round + 1 == ROUNDS { Origin::Unknown } else { to };
                        if g < from.len() { from[g] = to } else { from.push(to) }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Where each `mod name;` stands that leads to the file `file`.
    pub(crate) fn declared_at(&self, file: usize) -> &[Site] {
        self.declared_at.get(&file).map_or(&[], Vec::as_slice)
    }

    /// The files that `mod name;` in the module `m` may mean, the likeliest first.
    fn places_of(&self, m: usize, name: &str, given: Option<&str>) -> Vec<PathBuf> {
        let mut inside = Vec::new();
        let mut top = m;
        // The modules written in the file around it are directories.
        while let Some(parent) = self.all[top].parent.filter(|p| self.all[*p].file == self.all[m].file) {
            let name = self.all[parent].children.iter().find(|(_, c)| **c == top).map(|(n, _)| n.clone());
            inside.extend(name);
            top = parent;
        }
        inside.reverse();
        let Some(path) = self.paths.get(self.all[m].file) else { return Vec::new() };
        let dir = path.parent().unwrap_or(Path::new(""));
        let stem = path.file_stem().map_or(Path::new(""), Path::new);
        let owns_dir = matches!(stem.to_str(), Some("lib" | "main" | "mod"));
        // A crate's root may have any name: `src/bin/tool.rs`.
        let bases = if owns_dir { vec![dir.to_path_buf()] } else { vec![dir.join(stem), dir.to_path_buf()] };
        let within = |base: &Path| inside.iter().fold(base.to_path_buf(), |p, i| p.join(i));
        if let Some(given) = given {
            return if inside.is_empty() {
                vec![plain(&dir.join(given))]
            } else {
                bases.iter().map(|b| plain(&within(b).join(given))).collect()
            };
        }
        bases.iter().map(|b| within(b)).flat_map(|b| [b.join(format!("{name}.rs")), b.join(name).join("mod.rs")]).collect()
    }

    /// The module the byte `at` of `file` is in.
    pub(crate) fn at(&self, file: usize, at: usize) -> usize {
        let of_file = self.files.get(file).map_or(&[][..], Vec::as_slice);
        let inside = of_file.iter().copied().filter(|m| self.all[*m].range.contains(&at)).min_by_key(|m| self.all[*m].range.len());
        inside.or(of_file.first().copied()).unwrap_or(0)
    }

    fn root(&self, mut m: usize) -> usize {
        while let Some(parent) = self.all[m].parent {
            m = parent;
        }
        m
    }

    /// Whether `m` is `outer` or stands in it.
    fn is_in(&self, m: usize, outer: usize) -> bool {
        std::iter::successors(Some(m), |m| self.all[*m].parent).any(|m| m == outer)
    }

    /// What `path`, written in the module `m`, stands for. `holds` says that something is looked for in it: it is a
    /// module or a type, not a function.
    pub(crate) fn origin(&self, m: usize, path: &[String], holds: bool) -> Origin {
        let key = (m, path.to_vec(), holds);
        if let Some(known) = self.known.borrow().get(&key) {
            return known.clone();
        }
        let origin = self.find(m, path, holds, &mut Seen::default());
        self.known.borrow_mut().insert(key, origin.clone());
        origin
    }

    fn find(&self, m: usize, path: &[String], holds: bool, seen: &mut Seen) -> Origin {
        let Some((first, rest)) = path.split_first() else { return Origin::Module(m) };
        match first.as_str() {
            "crate" => self.within(self.root(m), rest, holds, seen),
            "self" => self.within(m, rest, holds, seen),
            "super" => match self.all[m].parent {
                Some(parent) if rest.first().is_some_and(|r| r == "super") => self.find(parent, rest, holds, seen),
                Some(parent) => self.within(parent, rest, holds, seen),
                None => Origin::Unknown,
            },
            _ => match self.name(m, first, holds || !rest.is_empty(), seen) {
                // The first name of a longer path that nothing gives is a crate's. So is `std` below a `use rune::*;`, and
                // most likely `other`; either way it isn't the tree's.
                Origin::Missing | Origin::ForeignGlob(_)
                    if (!rest.is_empty() || holds) && !first.starts_with(char::is_uppercase) && !crate::rules::is_everywhere(first) =>
                {
                    self.of_a_crate(m, path, holds, seen)
                }
                found => self.go_on(found, rest, holds, seen),
            },
        }
    }

    /// What `path` stands for in a `use` item, where one name alone may be a crate's: `use rune;`, `use rune::*;`.
    fn import(&self, m: usize, path: &[String], holds: bool, seen: &mut Seen) -> Origin {
        match self.find(m, path, holds, seen) {
            Origin::Missing if path.len() == 1 && !matches!(path[0].as_str(), "crate" | "self" | "super") => {
                self.of_a_crate(m, path, holds, seen)
            }
            found => found,
        }
    }

    /// `path` begins with a crate's name. A library of the tree's may be that crate.
    fn of_a_crate(&self, m: usize, path: &[String], holds: bool, seen: &mut Seen) -> Origin {
        let mine = self.root(m);
        let is_library = |f: usize| self.paths.get(f).is_some_and(|p| p.ends_with("lib.rs"));
        let roots = (0..self.all.len()).filter(|r| *r != mine && self.all[*r].parent.is_none() && is_library(self.all[*r].file));
        if !is_known_crate(&path[0])
            && roots
                .into_iter()
                .any(|r| !matches!(self.within(r, &path[1..], holds, &mut seen.clone()), Origin::Missing | Origin::Foreign(_)))
        {
            return Origin::Unknown;
        }
        Origin::Foreign(path.to_vec())
    }

    fn within(&self, m: usize, path: &[String], holds: bool, seen: &mut Seen) -> Origin {
        let Some((first, rest)) = path.split_first() else { return Origin::Module(m) };
        let found = self.name(m, first, holds || !rest.is_empty(), seen);
        self.go_on(found, rest, holds, seen)
    }

    fn go_on(&self, found: Origin, rest: &[String], holds: bool, seen: &mut Seen) -> Origin {
        if rest.is_empty() {
            return found;
        }
        match found {
            Origin::Module(m) => self.within(m, rest, holds, seen),
            Origin::Foreign(path) => Origin::Foreign(path.iter().chain(rest).cloned().collect()),
            Origin::Item(..) => Origin::Unknown,
            found => found,
        }
    }

    /// What the name `name` stands for in the module `m`.
    fn name(&self, m: usize, name: &str, holds: bool, seen: &mut Seen) -> Origin {
        let key = (m, name.to_string(), holds);
        seen.steps += 1;
        if seen.steps > STEPS {
            return Origin::Unknown;
        }
        if !seen.now.insert(key.clone()) {
            return Origin::Missing;
        }
        let found = self.name_once(m, name, holds, seen);
        seen.now.remove(&key);
        found
    }

    fn name_once(&self, m: usize, name: &str, holds: bool, seen: &mut Seen) -> Origin {
        let module = &self.all[m];
        let mut hits = Vec::new();
        if holds {
            hits.extend(module.children.get(name).map(|c| Origin::Module(*c)));
        }
        if module.types.contains(name) || (!holds && module.functions.contains(name)) {
            hits.push(Origin::Item(m, name.to_string()));
        }
        // A file that wasn't read.
        if holds && hits.is_empty() && module.declared.iter().any(|(n, ..)| n == name) {
            return Origin::Unknown;
        }
        let mut lost = false;
        for path in module.uses.get(name).into_iter().flatten() {
            if !hits.is_empty() && path.first().is_some_and(|f| f == name) {
                // `mod load; use load::load;`: to look something up in, `load` is the module.
                continue;
            }
            match self.import(m, path, holds, seen) {
                Origin::Missing => lost = true,
                found => hits.push(found),
            }
        }
        match one(hits) {
            Some(found) => found,
            None if lost => Origin::Unknown,
            None => self.name_by_glob(m, name, holds, seen),
        }
    }

    fn name_by_glob(&self, m: usize, name: &str, holds: bool, seen: &mut Seen) -> Origin {
        let (mut hits, mut crates, mut unknown) = (Vec::new(), Vec::new(), false);
        for from in &self.all[m].from {
            match from.clone() {
                Origin::Module(from) if from != m => {
                    if self.all[from].private.contains(name) && !self.is_in(m, from) {
                        continue;
                    }
                    match self.name(from, name, holds, seen) {
                        Origin::Missing => {}
                        Origin::Unknown => unknown = true,
                        Origin::ForeignGlob(more) => crates.extend(more),
                        found => hits.push(found),
                    }
                }
                // An enum's variants, itself.
                Origin::Item(..) | Origin::Module(_) => {}
                Origin::Foreign(path) => crates.extend(path.into_iter().next()),
                Origin::ForeignGlob(more) => crates.extend(more),
                Origin::Missing | Origin::Unknown => unknown = true,
            }
        }
        match one(hits) {
            Some(found) => found,
            None if unknown => Origin::Unknown,
            None if crates.is_empty() => Origin::Missing,
            None => Origin::ForeignGlob(crates),
        }
    }

    /// The full path in another crate that `path`, written in the module `m`, stands for: `fs::read` is `std::fs::read`
    /// after `use std::fs;`.
    pub(crate) fn foreign_path(&self, m: usize, path: &[String]) -> Option<Vec<String>> {
        match self.origin(m, path, false) {
            Origin::Foreign(path) => Some(path),
            _ => None,
        }
    }
}

/// The one thing in `hits`, or [`Origin::Unknown`] when they differ. `None` when there is none.
fn one(hits: Vec<Origin>) -> Option<Origin> {
    let mut hits = hits.into_iter();
    let first = hits.next()?;
    Some(if hits.all(|h| h == first) { first } else { Origin::Unknown })
}

/// A type as far as it can be told.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum TypeId {
    /// The tree's own: its module and its name.
    Own(usize, String),
    /// The language's, or another crate's, by its path.
    Foreign(String),
    /// Only its name is known.
    Named(String),
}

/// Whether two types are one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Same {
    Yes,
    No,
    Unknown,
}

impl TypeId {
    /// Whether a value of this type may be one of `other`.
    pub(crate) fn same(&self, other: &TypeId) -> Same {
        let last = |t: &TypeId| match t {
            TypeId::Own(_, name) | TypeId::Named(name) => name.clone(),
            TypeId::Foreign(path) => path.rsplit("::").next().unwrap_or_default().to_string(),
        };
        if self == other {
            return Same::Yes;
        }
        match (self, other) {
            (TypeId::Named(_), _) | (_, TypeId::Named(_)) => Same::Unknown,
            // One crate may hand on another's.
            (TypeId::Foreign(_), TypeId::Foreign(_)) if last(self) == last(other) => Same::Unknown,
            _ => Same::No,
        }
    }
}

/// The other names of types, `type A = B;`: for each module and name, the path it stands for, if it is one.
pub(crate) type Aliases = BTreeMap<(usize, String), Option<Vec<String>>>;

impl Modules {
    /// What the type `path`, written in the module `m`, is, through the tree's `type` items.
    pub(crate) fn type_id(&self, aliases: &Aliases, m: usize, path: &[String]) -> TypeId {
        let written = || TypeId::Named(path.join("::"));
        let (mut m, mut now) = (m, path.to_vec());
        // As many steps as a chain of names is ever long.
        for _ in 0..16 {
            match self.origin(m, &now, true) {
                Origin::Item(at, name) => match aliases.get(&(at, name.clone())) {
                    None => return TypeId::Own(at, name),
                    Some(Some(target)) => (m, now) = (at, target.clone()),
                    Some(None) => return written(),
                },
                Origin::Foreign(path) => return TypeId::Foreign(path.join("::")),
                Origin::Missing if now.len() == 1 && crate::rules::is_everywhere(&now[0]) => return TypeId::Foreign(now[0].clone()),
                _ => return written(),
            }
        }
        written()
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use rune_a11y_lint::{Names, read_files};

    use super::*;
    use crate::syntax::{Index, parse};

    /// What `path` stands for in the first module of the file `at`, called as a function.
    fn origin(files: &[(&str, &str)], at: usize, path: &str) -> Origin {
        let files = files.iter().map(|(path, text)| (PathBuf::from(path), text.to_string())).collect();
        let tree = read_files(files, &Names::default()).expect("it parses");
        let parsed = parse(&tree).expect("it parses");
        let index = Index::new(&tree, &parsed);
        let path: Vec<String> = path.split("::").map(String::from).collect();
        index.modules.origin(index.modules.at(at, 0), &path, false)
    }

    #[test]
    fn a_module_is_found_in_its_file() {
        let files = [
            ("src/main.rs", "mod db;\nmod ui { pub mod row; }\n#[path = \"odd.rs\"]\nmod even;\nmod gone;\nuse db::load;\n"),
            ("src/db.rs", "pub mod file;\npub use file::load;\nuse super::ui::row::draw;\n"),
            ("src/db/file.rs", "pub fn load() {}\n"),
            ("src/ui/row.rs", "pub fn draw() { crate::even::odd() }\n"),
            ("src/odd.rs", "pub fn odd() {}\n"),
        ];
        for (at, path, name) in [(0, "load", "load"), (0, "ui::row::draw", "draw"), (1, "draw", "draw"), (3, "crate::even::odd", "odd")] {
            let found = origin(&files, at, path);
            assert!(matches!(&found, Origin::Item(_, n) if n == name), "{path}: {found:?}");
        }
        // Its file wasn't read, or it isn't there.
        assert_eq!(origin(&files, 0, "gone::load"), Origin::Unknown);
        assert_eq!(origin(&files, 0, "db::nothing"), Origin::Missing);
        assert_eq!(origin(&files, 0, "serde::load"), Origin::Foreign(vec!["serde".into(), "load".into()]));
    }

    /// `use` items that lead to each other, or that branch at each step, end.
    #[test]
    fn use_items_without_end_are_unknown() {
        assert!(!matches!(origin(&[("a.rs", "use b::x;\nmod b { pub use super::x; }\n")], 0, "x"), Origin::Item(..) | Origin::Foreign(_)));
        assert!(!matches!(origin(&[("a.rs", "use b::*;\nmod b { pub use super::*; }\n")], 0, "x"), Origin::Item(..) | Origin::Foreign(_)));
        let mut text = String::from("use m0::x;\n");
        for i in 0..40 {
            let next = i + 1;
            text.push_str(&format!("mod m{i} {{ pub use super::m{next}::x; pub use crate::m{next}::x; }}\n"));
        }
        text.push_str("mod m40 { pub fn x() {} }\n");
        assert_eq!(origin(&[("a.rs", &text)], 0, "x"), Origin::Unknown);
    }
}
