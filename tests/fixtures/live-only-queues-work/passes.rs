//! The fix, as Rune documents `Tx::request_poll`; a live-only handler that changes what `poll` doesn't read; and an
//! ordinary handler, after which Rune polls by itself.

use rune::{AppSpec, El, Tx, el};

pub struct State {
    dirty_query: bool,
    hovered: Option<usize>,
}

fn rows(s: &State) -> El {
    el().on_hover_change(|s: &mut State, inside: bool, tx: &mut Tx| {
        tx.live_only();
        if inside {
            s.dirty_query = true;
            tx.request_poll();
        }
    })
    .on_pointer_move(|s: &mut State, e, tx: &mut Tx| {
        s.hovered = Some(1);
        tx.live_only();
    })
    .on_press(|s: &mut State| s.dirty_query = true)
}

fn poll(s: &mut State, _: f64, _: &mut Tx) -> bool {
    std::mem::take(&mut s.dirty_query)
}

pub fn spec() -> AppSpec<State> {
    AppSpec { poll: Some(poll), ..AppSpec::new("Rows", (400.0, 300.0), State::default, rows) }
}
