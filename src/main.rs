//! Finds rendering mistakes in Rune apps from their source, without building the app.

mod aliases;
mod marks;
mod places;
mod rules;
mod scope;
mod syntax;

use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;
use rune_a11y_lint::{Failure, Kind as FnKind, Names, Tree, read};

const FOUND: u8 = 1;
/// No answer: nothing was checked.
const NO_ANSWER: u8 = 2;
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
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let tree = match read_tree(&cli.root) {
        Ok(tree) => tree,
        Err(why) => {
            eprintln!("{why}\nrune-render-lint: nothing was checked");
            return ExitCode::from(NO_ANSWER);
        }
    };
    if cli.places { list_places(&cli.root, &tree) } else { check(&cli.root, &tree) }
}

/// What the rules found, and how much of it a mark silenced.
struct Checked {
    places: places::Places,
    report: rules::Report,
    silenced: usize,
}

fn check(root: &Path, tree: &Tree) -> ExitCode {
    let functions = tree.functions.iter().filter(|f| !f.test && f.kind != FnKind::Closure).count();
    if functions == 0 {
        eprintln!("{}: no function outside tests in {} files\nrune-render-lint: nothing was checked", root.display(), tree.files.len());
        return ExitCode::from(NO_ANSWER);
    }
    let checked = match on_a_thread(|| {
        let parsed = syntax::parse(tree)?;
        let index = syntax::Index::new(tree, &parsed);
        let found = places::find(tree, &rules::Functions::new(tree, &index));
        let marks = marks::Marks::find(tree);
        let report = rules::check(tree, &index, &found, &marks);
        Ok(Checked { places: found, report, silenced: marks.silenced() })
    }) {
        Ok(checked) => checked,
        Err(why) => {
            eprintln!("{why}\nrune-render-lint: nothing was checked");
            return ExitCode::from(NO_ANSWER);
        }
    };
    let Checked { places: found, report, silenced } = checked;
    let mut out = String::new();
    for f in &report.findings {
        out.push_str(&format!("{}: {}: {}\n", f.site.show(tree), f.rule, f.message));
    }
    if let Err(e) = write_out(&out) {
        eprintln!("rune-render-lint: the findings couldn't be written: {e}");
        return ExitCode::from(NO_ANSWER);
    }
    let renamed = say_unread(tree, &found);
    for n in &report.not_read {
        eprintln!("{}: not read ({}): {}", n.site.show(tree), n.rule, n.why);
    }
    let count = |kind| found.found.iter().filter(|f| f.kind == kind).count();
    let not_read = |rule| report.not_read.iter().filter(|n| n.rule == rule).count();
    eprintln!(
        "{} findings in {} files, from {} views, {} poll hooks, {} handlers and {functions} functions outside tests; not read: \
         {} for {}, {} for {}, {} for {}, {} possible poll hooks or handlers out of sight, {renamed} other names for El, {} \
         macros; {} calls into code out of sight not followed; {silenced} silenced by render-ok",
        report.findings.len(),
        tree.files.len(),
        count(places::Kind::View),
        count(places::Kind::Poll),
        count(places::Kind::Handler),
        not_read(rules::PIXELS),
        rules::PIXELS,
        not_read(rules::BLOCKING),
        rules::BLOCKING,
        not_read(rules::LIVE_ONLY),
        rules::LIVE_ONLY,
        found.out_of_sight.len(),
        tree.unread.len(),
        report.out_of_sight,
    );
    if report.findings.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(FOUND) }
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
fn say_unread(tree: &Tree, found: &places::Places) -> usize {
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
    for file in &tree.files {
        for a in aliases::find(&file.text, &Names::default().element) {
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
    for u in tree.unread.iter().filter(|u| u.builds) {
        eprintln!("{}: not read: the arguments of `{}!` aren't expressions", tree.show(&u.place), u.name);
    }
    renamed
}

fn list_places(root: &Path, tree: &Tree) -> ExitCode {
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
    let renamed = say_unread(tree, &found);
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
    if found.found.is_empty() {
        eprintln!("{}: no view, poll hook or handler outside tests\nrune-render-lint: nothing was listed", root.display());
        return ExitCode::from(NO_ANSWER);
    }
    ExitCode::SUCCESS
}

/// Reads `root`, and again when it calls a method that takes a handler that the reader's default names leave out.
fn read_tree(root: &Path) -> Result<Tree, Failure> {
    let names = Names::default();
    places::with_handlers(read(root, &names)?, root, &names)
}
