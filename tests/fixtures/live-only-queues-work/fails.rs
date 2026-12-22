//! simee#41's shape where it still applies: a handler queues an action for `poll`, and says `live_only`, so Rune doesn't
//! poll after it. The action waits for the next event.

use rune::{AppSpec, El, Tx, el};

pub enum Action {
    Prefetch(usize),
}

pub struct State {
    actions: Vec<Action>,
    hovered: Option<usize>,
}

fn rows(s: &State) -> El {
    el().on_hover_change(|s: &mut State, inside: bool, tx: &mut Tx| {
        tx.live_only();
        if inside {
            queue(s, Action::Prefetch(1));
        }
    })
}

fn queue(s: &mut State, action: Action) {
    s.actions.push(action);
}

fn poll(s: &mut State, _: f64, _: &mut Tx) -> bool {
    let work = !s.actions.is_empty();
    s.actions.clear();
    work
}

pub fn spec() -> AppSpec<State> {
    AppSpec { poll: Some(poll), ..AppSpec::new("Rows", (400.0, 300.0), State::default, rows) }
}
