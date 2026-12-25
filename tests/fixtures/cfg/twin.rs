//! A frame trace written once for each build: only a debug build waits.

use rune::{App, AppSpec, El, Tx, row, text};

#[derive(Default)]
pub struct State { frames: u32 }

#[cfg(debug_assertions)]
fn trace_frame(s: &State) {
    if std::env::var_os("PHOTOS_TRACE").is_some() {
        let _ = std::fs::write("/tmp/photos-trace.txt", s.frames.to_string());
    }
}

#[cfg(not(debug_assertions))]
fn trace_frame(_s: &State) {}

fn poll(s: &mut State, _now: f64, _tx: &mut Tx) -> bool {
    s.frames += 1;
    trace_frame(s);
    false
}

fn view(_s: &State) -> El { row().child(text("Photos")) }

fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new("Photos", (800.0, 600.0), State::default, view) }).run() }
