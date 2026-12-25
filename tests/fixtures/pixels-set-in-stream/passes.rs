//! simee#17 after its fix: each frame is read into the buffer the one before last came back in.

use rune::{Pixels, Tx};

pub struct Screen {
    pixels: Pixels,
}

impl Screen {
    pub fn connect(mut frames: Frames) -> Screen {
        let pixels = Pixels::new();
        let p = pixels.clone();
        std::thread::spawn(move || {
            let mut spare = Vec::new();
            while let Ok(header) = frames.newest_frame_into(&mut spare) {
                spare = p.replace(header.width, header.height, std::mem::take(&mut spare));
            }
        });
        Screen { pixels }
    }

    /// One picture, set once.
    pub fn still(&self, rgba: Vec<u8>) {
        self.pixels.set(64, 64, rgba);
    }
}

/// A splash of three pictures of different sizes: no buffer would fit the next.
pub fn splash(p: &Pixels, pictures: Vec<(u32, u32, Vec<u8>)>) {
    for (w, h, rgba) in pictures {
        // render-ok(pixels-set-in-stream): three pictures, each its own size
        p.set(w, h, rgba);
    }
}

/// Waits for the first picture, and sets it once.
pub fn first(p: &Pixels, pictures: Receiver<Vec<u8>>) {
    loop {
        if let Ok(rgba) = pictures.try_recv() {
            p.set(64, 64, rgba);
            break;
        }
    }
}

/// Another type's `set`, in a loop.
pub fn fill(grid: &mut Grid) {
    for x in 0..8 {
        grid.set(x, 0, 1);
    }
}

fn poll(_: &mut State, _: f64, _: &mut Tx) -> bool {
    false
}
