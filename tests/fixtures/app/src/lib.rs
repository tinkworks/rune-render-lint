//! An app with one view, one poll hook and one handler.

use rune::{App, AppSpec, Cx, El, Tx, row, text};

#[derive(Default)]
pub struct State {
    count: u32,
}

fn view(s: &State, _: &mut Cx<State>) -> El {
    row().child(text(format!("{}", s.count))).on_press(|s: &mut State| s.count += 1)
}

fn poll(_: &mut State, _: f64, _: &mut Tx) -> bool {
    false
}

pub fn main() {
    App::new(AppSpec { poll: Some(poll), ..AppSpec::new("Count", (320.0, 200.0), State::default, view) }).run();
}
