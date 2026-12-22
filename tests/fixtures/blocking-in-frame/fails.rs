//! simee#1527 before its fix: the Settings page read the tooling policy from the API when it opened, on the UI thread.

use std::io::Read;
use std::os::unix::net::UnixStream;

use rune::{AppSpec, El, Tx, row, text};

pub struct State {
    policy: String,
    log: String,
    replies: std::sync::mpsc::Receiver<String>,
}

fn settings(s: &State) -> El {
    let notes = std::fs::read_to_string("notes.txt").unwrap_or_default();
    row().child(text(notes)).on_press(|s: &mut State| s.open())
}

impl State {
    fn open(&mut self) {
        self.policy = tooling_policy();
    }
}

/// Asks the API: a socket, and a wait for its answer.
fn tooling_policy() -> String {
    let mut answer = String::new();
    if let Ok(mut socket) = UnixStream::connect("/tmp/api.sock") {
        let _ = socket.read_to_string(&mut answer);
    }
    answer
}

fn poll(s: &mut State, _: f64, _: &mut Tx) -> bool {
    s.log = s.replies.recv().unwrap_or_default();
    true
}

pub fn spec() -> AppSpec<State> {
    AppSpec { poll: Some(poll), ..AppSpec::new("Settings", (400.0, 300.0), State::default, settings) }
}
