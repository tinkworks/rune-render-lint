//! Finds rendering mistakes in Rune apps from their source, without building the app.

mod aliases;
mod places;

use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;
use rune_a11y_lint::{Failure, Names, Tree, read};

/// No answer: nothing was checked.
const NO_ANSWER: u8 = 2;

#[derive(Parser)]
/// Will find rendering mistakes in a Rune app from its source. No rule is built yet: `--places` lists where they will
/// look, the functions that return `El`, the `poll` hooks and the handlers.
#[command(name = "rune-render-lint", version)]
struct Cli {
    /// The directory of the app's source, or one file
    root: PathBuf,
    /// List the functions that return `El`, the `poll` hooks and the handlers, one a line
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
    if !cli.places {
        eprintln!("rune-render-lint: no rule is built yet, so nothing was checked; --places lists where the rules will look");
        return ExitCode::from(NO_ANSWER);
    }
    let found = places::find(&tree);
    let mut out = String::new();
    for f in &found.found {
        out.push_str(&format!("{}: {}: {}", tree.show(&f.place), f.kind.name(), f.name));
        if !f.given_to.is_empty() {
            out.push_str(&format!(" ({})", f.given_to.join(", ")));
        }
        out.push('\n');
    }
    // A reader that has seen enough (`| head`) closes the pipe: the exit code still answers. Any other failure, such as a
    // full disk, cuts the list short.
    let mut stdout = io::stdout().lock();
    if let Err(e) = stdout.write_all(out.as_bytes()).and_then(|()| stdout.flush())
        && e.kind() != io::ErrorKind::BrokenPipe
    {
        eprintln!("rune-render-lint: the list couldn't be written: {e}");
        return ExitCode::from(NO_ANSWER);
    }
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
        eprintln!("{}: no view, poll hook or handler outside tests\nrune-render-lint: nothing was listed", cli.root.display());
        return ExitCode::from(NO_ANSWER);
    }
    ExitCode::SUCCESS
}

/// Reads `root`, and again when it calls a method that takes a handler that the reader's default names leave out.
fn read_tree(root: &Path) -> Result<Tree, Failure> {
    let names = Names::default();
    places::with_handlers(read(root, &names)?, &names)
}
