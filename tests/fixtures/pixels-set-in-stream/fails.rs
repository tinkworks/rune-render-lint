//! simee#17 before its fix: each frame of the stream is a new buffer, and `Pixels::set` drops the one before.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use rune::{Pixels, Tx};

pub struct Screen {
    pixels: Pixels,
}

impl Screen {
    pub fn connect(mut frames: Frames) -> Screen {
        let (pixels, alive) = (Pixels::new(), Arc::new(AtomicBool::new(true)));
        let (p, a) = (pixels.clone(), alive.clone());
        std::thread::Builder::new().spawn(move || {
            while a.load(Ordering::Relaxed)
                && let Ok((header, rgba)) = frames.newest_frame()
            {
                p.set(header.width, header.height, rgba);
            }
        });
        Screen { pixels }
    }
}

pub struct State {
    screen: Screen,
    synthetic: bool,
}

/// A synthetic screen, drawn again on every frame.
fn poll(s: &mut State, now: f64, _: &mut Tx) -> bool {
    if s.synthetic {
        s.screen.pixels.set(64, 64, gradient(now));
    }
    s.synthetic
}

pub fn spec() -> rune::AppSpec<State> {
    rune::AppSpec { poll: Some(poll), ..rune::AppSpec::new("Screen", (400.0, 800.0), State::default, view) }
}
