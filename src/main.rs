//! Finds rendering mistakes in Rune apps from their source, without building the app.

use std::process::ExitCode;

use clap::Parser;

/// No answer: nothing was checked.
const NO_ANSWER: u8 = 2;

#[derive(Parser)]
#[command(name = "rune-render-lint", version, about)]
struct Cli {}

fn main() -> ExitCode {
    let Cli {} = Cli::parse();
    eprintln!("rune-render-lint: no rule is built yet, so nothing was checked");
    ExitCode::from(NO_ANSWER)
}
