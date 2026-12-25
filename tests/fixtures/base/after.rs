//! The second commit: one more view that reads a file, above and below code that was there.

use rune::{El, row, text};

fn title() -> El {
    text(std::fs::read_to_string("title.txt").unwrap_or_default())
}

fn notes() -> El {
    text(std::fs::read_to_string("notes.txt").unwrap_or_default())
}

fn page() -> El {
    // render-ok(blocking-in-frame): `total`, in another file, reads one line
    row().child(title()).child(notes()).child(text(crate::store::total()))
}
