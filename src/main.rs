//! Finds rendering mistakes in Rune apps from their source, without building the app.

use std::process::ExitCode;

use clap::Parser;

#[derive(Parser)]
#[command(name = "rune-render-lint", version, about)]
struct Cli {}

fn main() -> ExitCode {
    let Cli {} = Cli::parse();
    ExitCode::SUCCESS
}
