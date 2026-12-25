//! A helper that waits only when it is asked to trace: one mark on its `fn` holds for each call that waits in it.

use rune::{App, AppSpec, El, Tx, row, text};

#[derive(Default)]
pub struct State {
    frames: u32,
}

mod trace {
    // render-ok(blocking-in-frame): only runs when PHOTOS_TRACE is set
    pub fn frame(n: u32) {
        if std::env::var_os("PHOTOS_TRACE").is_some() {
            let _ = std::fs::write("/tmp/frame.txt", n.to_string());
            let _ = std::fs::read("/tmp/frame-filter.txt");
        }
    }
}

fn poll(s: &mut State, _now: f64, _tx: &mut Tx) -> bool {
    s.frames += 1;
    trace::frame(s.frames);
    false
}

fn view(_s: &State) -> El {
    row().child(text("Photos"))
}

fn main() {
    App::new(AppSpec { poll: Some(poll), ..AppSpec::new("Photos", (800.0, 600.0), State::default, view) }).run()
}
