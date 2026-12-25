//! A wait that only a build with a feature compiles.

use rune::{App, AppSpec, El, Tx, row, text};

#[derive(Default)]
pub struct State { frames: u32 }

fn poll(s: &mut State, _now: f64, _tx: &mut Tx) -> bool {
    s.frames += 1;
    #[cfg(feature = "frame-dump")]
    let _ = std::fs::write("/tmp/frames.txt", s.frames.to_string());
    false
}

fn view(_s: &State) -> El { row().child(text("Photos")) }

fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new("Photos", (800.0, 600.0), State::default, view) }).run() }
