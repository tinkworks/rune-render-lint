//! Finds rendering mistakes in Rune apps from their source, without building the app.

mod aliases;
mod base;
mod budget;
mod cfg;
mod marks;
mod places;
mod rules;
mod scope;
mod syntax;

use std::io::{self, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cfg::{Build, Cfg};
use clap::Parser;
use clap::builder::PossibleValuesParser;
use rune_a11y_lint::{Failure, Kind as FnKind, Names, Tree, read, read_files};

const FOUND: u8 = 1;
/// No answer: nothing was checked, or a rule didn't come to its end.
const NO_ANSWER: u8 = 2;
/// `--base`: the change adds nothing that a rule could check.
const NOTHING_ADDED: u8 = 3;
/// Enough for the parser and the rules on code nested as deep as the reader lets through. Only what is used takes memory.
const STACK: usize = 1 << 28;

#[derive(Parser)]
/// Finds rendering mistakes in a Rune app from its source: `pixels-set-in-stream`, `blocking-in-frame` and
/// `live-only-queues-work`. A site that is right on purpose carries `// render-ok(<rule>): <why>`.
#[command(name = "rune-render-lint", version)]
struct Cli {
    /// The directory of the app's source, or one file
    root: PathBuf,
    /// List the functions that return `El`, the `poll` hooks and the handlers, one a line, instead of checking them
    #[arg(long)]
    places: bool,
    /// Report only what is on lines the change since REV adds, reading only the files it touches. The change is what the
    /// working tree has and the merge base of REV and HEAD doesn't
    #[arg(long, value_name = "REV", conflicts_with = "places")]
    base: Option<String>,
    /// Run only this rule; may be given more than once
    #[arg(long, value_name = "RULE", conflicts_with = "places", value_parser = PossibleValuesParser::new(marks::RULES))]
    rule: Vec<String>,
    /// Leave this rule out; may be given more than once
    #[arg(long, value_name = "RULE", conflicts_with = "places", value_parser = PossibleValuesParser::new(marks::RULES))]
    skip: Vec<String>,
    /// How long each rule may take, such as 500ms, 30s or 5m. One that takes longer is stopped, and the exit code is 2
    #[arg(long, value_name = "TIME", conflicts_with = "places", default_value = "30s")]
    budget: budget::Time,
    /// How much memory each rule may take on top of the source it reads, such as 500MB or 2GB. One that takes more is
    /// stopped, and the exit code is 2
    #[arg(long, value_name = "SIZE", conflicts_with = "places", default_value = "2GB")]
    memory: budget::Bytes,
    /// Check one build, in which PREDICATE holds: `name`, `name = "value"` or `not(..)` of one; may be given more than once.
    /// Code the build doesn't compile is left out. With this, `--features` or `--release`, a feature that isn't named is off
    /// and `debug_assertions` is on unless `--release` is given; any other name that isn't given is read as without a build
    #[arg(long, value_name = "PREDICATE", value_parser = predicate)]
    cfg: Vec<Cfg>,
    /// Check the build with these features, separated by commas: only those named, none that they or `default` turn on
    #[arg(long, value_name = "FEATURES", value_delimiter = ',', value_parser = feature)]
    features: Vec<String>,
    /// Check a release build: `not(debug_assertions)`
    #[arg(long)]
    release: bool,
    /// Say on stderr which rule is running, also when stderr isn't a terminal
    #[arg(long, conflicts_with = "places")]
    progress: bool,
}

impl Cli {
    /// The rules to run, in the order they run in.
    fn rules(&self) -> Vec<&'static str> {
        marks::RULES.iter().copied().filter(|r| self.why_left_out(r).is_none()).collect()
    }

    /// The one build to check, if one is given.
    fn build(&self) -> Result<Option<Build>, String> {
        if self.cfg.is_empty() && self.features.is_empty() && !self.release {
            return Ok(None);
        }
        Build::new(&self.cfg, &self.features, self.release).map(Some)
    }

    /// The option that leaves `rule` out, if one does.
    fn why_left_out(&self, rule: &str) -> Option<&'static str> {
        let names = |given: &[String]| given.iter().any(|g| g == rule);
        if names(&self.skip) {
            Some("--skip")
        } else if self.rule.is_empty() || names(&self.rule) {
            None
        } else {
            Some("--rule")
        }
    }
}

fn predicate(text: &str) -> Result<Cfg, String> {
    syn::parse_str(text).map_err(|e| format!("not a cfg predicate: {e}"))
}

/// A feature's name, as Cargo allows it. `crate/feature` is another crate's.
fn feature(name: &str) -> Result<String, String> {
    let fits = !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '+' | '.'));
    if fits { Ok(name.to_string()) } else { Err("not the name of a feature".into()) }
}

/// What one build leaves out of the source.
#[derive(Clone, Copy, Default)]
struct LeftOut {
    /// Pieces of code it doesn't compile.
    out: usize,
    /// Pieces under a `cfg` that isn't told, which were read.
    unsure: usize,
    /// Whether anything was left out, code only tests compile included.
    changed: bool,
}

/// `tree`, read from `root`, without the code that `build` doesn't compile.
fn for_build(tree: Tree, root: &Path, names: &Names, build: Option<&Build>) -> Result<(Tree, Option<LeftOut>), String> {
    let Some(build) = build else { return Ok((tree, None)) };
    let left = on_a_thread(|| {
        let parsed = syntax::parse(&tree)?;
        Ok(build.leave_out(&tree, &syntax::Index::new(&tree, &parsed).cfgs))
    })?;
    let changed = left.changed;
    let tree = if changed { places::read_again(left.files, root, names).map_err(|e| e.to_string())? } else { tree };
    Ok((tree, Some(LeftOut { out: left.out, unsure: left.unsure, changed })))
}

/// What of a tree is reported.
enum Lines {
    All,
    /// For each file of the tree, the lines a change adds.
    Added(Vec<base::Added>),
}

impl Lines {
    fn has(&self, file: usize, line: usize) -> bool {
        match self {
            Lines::All => true,
            Lines::Added(files) => files.get(file).is_some_and(|a| a.has(line)),
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    if cli.rules().is_empty() {
        eprintln!("--rule and --skip leave no rule to run\nrune-render-lint: nothing was checked");
        return ExitCode::from(NO_ANSWER);
    }
    let answer = cli.build().and_then(|build| match &cli.base {
        None => read_tree(&cli.root, build.as_ref()).map(|(tree, left)| Some((tree, Lines::All, left))),
        Some(rev) => read_change(&cli.root, rev, build.as_ref()),
    });
    let (tree, lines, left) = match answer {
        Ok(Some(answer)) => answer,
        Ok(None) => {
            eprintln!("{}: the change adds no line to a .rs file\nrune-render-lint: nothing was checked", cli.root.display());
            return ExitCode::from(NOTHING_ADDED);
        }
        Err(why) => {
            eprintln!("{why}\nrune-render-lint: nothing was checked");
            return ExitCode::from(NO_ANSWER);
        }
    };
    if cli.places { list_places(&cli.root, &tree, left) } else { check(&cli, &tree, &lines, left) }
}

/// What the rules found, and how much of it a mark silenced.
struct Checked {
    places: places::Places,
    report: rules::Report,
    silenced: usize,
    /// Whether the findings could be written.
    written: io::Result<()>,
}

fn check(cli: &Cli, tree: &Tree, lines: &Lines, left: Option<LeftOut>) -> ExitCode {
    let root = &cli.root;
    let functions = tree.functions.iter().filter(|f| !f.test && f.kind != FnKind::Closure).count();
    if functions == 0 {
        say_build(left, None);
        eprintln!("{}: no function outside tests in {} files\nrune-render-lint: nothing was checked", root.display(), tree.files.len());
        return ExitCode::from(if matches!(lines, Lines::All) { NO_ANSWER } else { NOTHING_ADDED });
    }
    let plan = rules::Plan {
        rules: cli.rules(),
        limits: budget::Limits { time: cli.budget, memory: cli.memory },
        // A mark may be there for a build that isn't checked, or for a statement only tests compile, which is read when no
        // build is asked for.
        whole: matches!(lines, Lines::All) && left.is_none_or(|l| !l.changed),
    };
    let progress = cli.progress || io::stderr().is_terminal();
    let checked = match on_a_thread(|| {
        let parsed = syntax::parse(tree)?;
        let index = syntax::Index::new(tree, &parsed);
        let found = places::find(tree, &rules::Functions::new(tree, &index));
        let marks = marks::Marks::find(tree);
        let mut written = Ok(());
        let report = rules::check(tree, &index, &found, &marks, &plan, |p| match p {
            rules::Progress::Begins(rule) if progress => eprintln!("checking {rule}..."),
            rules::Progress::Begins(_) => {}
            rules::Progress::Found(all) => {
                let mut out = String::new();
                for f in all.iter().filter(|f| lines.has(f.site.file, f.site.line)) {
                    let under = f.under.as_ref().map_or_else(String::new, |c| format!(" (cfg({c}))"));
                    out.push_str(&format!("{}: {}{under}: {}\n", f.site.show(tree), f.rule, f.message));
                }
                if written.is_ok() {
                    written = write_out(&out);
                }
            }
        });
        let silenced = marks.silenced(&report.checked);
        Ok(Checked { places: found, report, silenced, written })
    }) {
        Ok(checked) => checked,
        Err(why) => {
            eprintln!("{why}\nrune-render-lint: nothing was checked");
            return ExitCode::from(NO_ANSWER);
        }
    };
    let Checked { places: mut found, mut report, silenced, written } = checked;
    if let Err(e) = written {
        eprintln!("rune-render-lint: the findings couldn't be written: {e}");
        return ExitCode::from(NO_ANSWER);
    }
    let all = report.findings.len();
    report.findings.retain(|f| lines.has(f.site.file, f.site.line));
    let elsewhere = all - report.findings.len();
    report.not_read.retain(|n| lines.has(n.site.file, n.site.line));
    found.out_of_sight.retain(|o| lines.has(o.place.file, o.place.line));
    let renamed = say_unread(tree, &found, lines);
    for n in &report.not_read {
        eprintln!("{}: not read ({}): {}", n.site.show(tree), n.rule, n.why);
    }
    let count = |kind| found.found.iter().filter(|f| f.kind == kind).count();
    let not_read = |rule: &&str| format!("{} for {rule}", report.not_read.iter().filter(|n| n.rule == *rule).count());
    let not_read: String = report.checked.iter().map(|r| not_read(r) + ", ").collect();
    eprintln!(
        "{} findings in {} files, from {} views, {} poll hooks, {} handlers and {functions} functions outside tests; not read: \
         {not_read}{} possible poll hooks or handlers out of sight, {renamed} other names for El, {} \
         macros; {} calls into code out of sight not followed; {silenced} silenced by render-ok",
        report.findings.len(),
        tree.files.len(),
        count(places::Kind::View),
        count(places::Kind::Poll),
        count(places::Kind::Handler),
        found.out_of_sight.len(),
        tree.unread.iter().filter(|u| lines.has(u.place.file, u.place.line)).count(),
        report.out_of_sight,
    );
    say_build(left, matches!(lines, Lines::All).then_some(report.unused_marks));
    if let Lines::Added(_) = lines {
        eprintln!(
            "--base: only the files the change touches were read, and only the lines it adds are reported; {elsewhere} findings \
             on other lines of these files, and {} render-ok marks that silence nothing here, which a check of everything may need",
            report.unused_marks
        );
    }
    for rule in marks::RULES {
        if let Some(option) = cli.why_left_out(rule) {
            eprintln!("not checked ({rule}): left out by {option}");
        }
    }
    for (rule, why) in &report.stopped {
        eprintln!("not checked ({rule}): {why}");
    }
    if !report.stopped.is_empty() {
        // Findings or none: what is missing must not look like a whole answer.
        return ExitCode::from(NO_ANSWER);
    }
    if report.findings.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(FOUND) }
}

/// Says on stderr what the build that was asked for left out, and how many marks silence nothing in it.
fn say_build(left: Option<LeftOut>, unused_marks: Option<usize>) {
    let Some(LeftOut { out, unsure, .. }) = left else { return };
    let marks = unused_marks.filter(|&n| n > 0);
    let marks =
        marks.map_or_else(String::new, |n| format!("; {n} render-ok marks silence nothing in this build, and another may need them"));
    eprintln!(
        "one build: {out} pieces of code it doesn't compile were left out; {unsure} under a cfg that --cfg doesn't tell were read{marks}"
    );
}

/// Runs `work`, which parses the bodies, on a thread with a stack of its own: the parser and the rules call themselves
/// for nested code. A panic there ends that thread, not this one.
fn on_a_thread<T: Send>(work: impl FnOnce() -> Result<T, String> + Send) -> Result<T, String> {
    std::thread::scope(|s| {
        let thread = std::thread::Builder::new().name("rules".into()).stack_size(STACK).spawn_scoped(s, work);
        match thread.map(std::thread::ScopedJoinHandle::join) {
            Ok(Ok(done)) => done,
            Ok(Err(_)) => Err("the check panicked".into()),
            Err(e) => Err(format!("no thread to check on: {e}")),
        }
    })
}

/// Writes to stdout. A reader that has seen enough (`| head`) closes the pipe: the exit code still answers. Any other
/// failure, such as a full disk, cuts what was written short.
fn write_out(text: &str) -> io::Result<()> {
    let mut stdout = io::stdout().lock();
    match stdout.write_all(text.as_bytes()).and_then(|()| stdout.flush()) {
        Err(e) if e.kind() != io::ErrorKind::BrokenPipe => Err(e),
        _ => Ok(()),
    }
}

/// Says on stderr what the places leave out: a poll hook or handler out of sight, another name for El, a macro that
/// isn't read. Gives how many other names for El there are.
fn say_unread(tree: &Tree, found: &places::Places, lines: &Lines) -> usize {
    for o in &found.out_of_sight {
        let what = if o.kind == places::Kind::Poll { "poll hook" } else { "handler" };
        eprintln!(
            "{}: not read: what `{}` is given, `{}`, is out of sight; it may be a {what}",
            tree.show(&o.place),
            o.given_to,
            o.written
        );
    }
    let mut renamed = 0;
    for (i, file) in tree.files.iter().enumerate() {
        for a in aliases::find(&file.text, &Names::default().element).into_iter().filter(|a| lines.has(i, a.line)) {
            renamed += 1;
            eprintln!(
                "{}:{}:{}: not read: `{}` is another name for El, and a function that returns it isn't listed as a view",
                file.path.display(),
                a.line,
                a.column,
                a.name
            );
        }
    }
    for u in tree.unread.iter().filter(|u| u.builds && lines.has(u.place.file, u.place.line)) {
        eprintln!("{}: not read: the arguments of `{}!` aren't expressions", tree.show(&u.place), u.name);
    }
    renamed
}

fn list_places(root: &Path, tree: &Tree, left: Option<LeftOut>) -> ExitCode {
    let found = match on_a_thread(|| {
        let parsed = syntax::parse(tree)?;
        let index = syntax::Index::new(tree, &parsed);
        Ok(places::find(tree, &rules::Functions::new(tree, &index)))
    }) {
        Ok(found) => found,
        Err(why) => {
            eprintln!("{why}\nrune-render-lint: nothing was listed");
            return ExitCode::from(NO_ANSWER);
        }
    };
    let mut out = String::new();
    for f in &found.found {
        out.push_str(&format!("{}: {}: {}", tree.show(&f.place), f.kind.name(), f.name));
        if !f.given_to.is_empty() {
            out.push_str(&format!(" ({})", f.given_to.join(", ")));
        }
        out.push('\n');
    }
    if let Err(e) = write_out(&out) {
        eprintln!("rune-render-lint: the list couldn't be written: {e}");
        return ExitCode::from(NO_ANSWER);
    }
    let renamed = say_unread(tree, &found, &Lines::All);
    let count = |kind| found.found.iter().filter(|f| f.kind == kind).count();
    eprintln!(
        "{} views, {} poll hooks, {} handlers in {} files; not listed: {} in test code, {} possible poll hooks or \
         handlers out of sight, {} functions returning a type that holds El, {renamed} other names for El; {} macros not read",
        count(places::Kind::View),
        count(places::Kind::Poll),
        count(places::Kind::Handler),
        tree.files.len(),
        found.in_tests,
        found.out_of_sight.len(),
        found.holding,
        tree.unread.len(),
    );
    say_build(left, None);
    if found.found.is_empty() {
        eprintln!("{}: no view, poll hook or handler outside tests\nrune-render-lint: nothing was listed", root.display());
        return ExitCode::from(NO_ANSWER);
    }
    ExitCode::SUCCESS
}

/// Reads `root`, and again when it calls a method that takes a handler that the reader's default names leave out.
fn read_tree(root: &Path, build: Option<&Build>) -> Result<(Tree, Option<LeftOut>), String> {
    let names = Names::default();
    let said = |e: Failure| e.to_string();
    let (tree, left) = for_build(read(root, &names).map_err(said)?, root, &names, build)?;
    Ok((places::with_handlers(tree, root, &names).map_err(said)?, left))
}

/// The files a change touches, the lines it adds to them, and what a build leaves out of them.
type Change = (Tree, Lines, Option<LeftOut>);

/// Reads the files under `root` that the change since `rev` touches, and no other. `None` when it adds no line to one.
fn read_change(root: &Path, rev: &str, build: Option<&Build>) -> Result<Option<Change>, String> {
    let touched = base::touched(root, rev)?;
    if touched.iter().all(|t| t.added.is_empty()) {
        return Ok(None);
    }
    let in_root = |under: &Path| if under.as_os_str().is_empty() { root.to_path_buf() } else { root.join(under) };
    let (mut files, mut lines, mut causes) = (Vec::new(), Vec::new(), Vec::new());
    for t in touched {
        match std::fs::read(in_root(&t.path)).map(String::from_utf8) {
            Ok(Ok(text)) => files.push((t.path, text)),
            Ok(Err(_)) => causes.push(format!("{}: isn't UTF-8 text", in_root(&t.path).display())),
            Err(e) => causes.push(format!("{}: {e}", in_root(&t.path).display())),
        }
        lines.push(t.added);
    }
    if !causes.is_empty() {
        return Err(causes.join("\n"));
    }
    // The reader knows test code by a `tests` directory under the root, so it gets the paths under it.
    let paths: Vec<PathBuf> = files.iter().map(|(p, _)| p.clone()).collect();
    let names = Names::default();
    let mut tree = read_files(files, &names).map_err(|e| {
        let in_full = |cause: &String| {
            let of = |p: &&PathBuf| cause.strip_prefix(&*p.to_string_lossy()).is_some_and(|rest| rest.starts_with(':'));
            let path = paths.iter().find(of)?;
            Some(format!("{}{}", in_root(path).display(), &cause[path.to_string_lossy().len()..]))
        };
        e.causes.iter().map(|c| in_full(c).unwrap_or_else(|| c.clone())).collect::<Vec<_>>().join("\n")
    })?;
    for file in &mut tree.files {
        file.path = in_root(&file.path);
    }
    let (tree, left) = for_build(tree, root, &names, build)?;
    let tree = places::with_handlers(tree, root, &names).map_err(|e| e.to_string())?;
    Ok(Some((tree, Lines::Added(lines), left)))
}
