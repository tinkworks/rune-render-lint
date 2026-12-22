//! simee#1527 after its fix: the page asks a worker, and `poll` takes the answer when it is there.

use std::sync::mpsc::{Receiver, Sender};

use rune::{AppSpec, El, Tx, row, text};

pub struct State {
    policy: String,
    asks: Sender<()>,
    answers: Receiver<String>,
}

fn settings(s: &State) -> El {
    row().child(text(s.policy.clone())).on_press(|s: &mut State| {
        let _ = s.asks.send(());
    })
    .child(row().on_press(|s: &mut State| {
        // render-ok(blocking-in-frame): a few bytes, written when the user asks, who waits for them anyway
        let _ = std::fs::write("policy.toml", s.policy.as_bytes());
    }))
}

/// The worker: it may wait, on its own thread.
pub fn worker(asks: Receiver<()>, answers: Sender<String>) {
    std::thread::spawn(move || {
        while asks.recv().is_ok() {
            let _ = answers.send(std::fs::read_to_string("policy.toml").unwrap_or_default());
        }
    });
}

fn poll(s: &mut State, _: f64, _: &mut Tx) -> bool {
    match s.answers.try_recv() {
        Ok(policy) => {
            s.policy = policy;
            true
        }
        Err(_) => false,
    }
}

/// Not a view, a poll hook or a handler: it runs once, before the first frame.
pub fn spec() -> AppSpec<State> {
    let _ = std::fs::read_to_string("start.toml");
    AppSpec { poll: Some(poll), ..AppSpec::new("Settings", (400.0, 300.0), State::default, settings) }
}
