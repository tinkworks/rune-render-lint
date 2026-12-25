//! The first commit: a view that reads a file each time it is built, from before the change.

use rune::{El, row, text};

fn notes() -> El {
    text(std::fs::read_to_string("notes.txt").unwrap_or_default())
}

fn page() -> El {
    // render-ok(blocking-in-frame): `total`, in another file, reads one line
    row().child(notes()).child(text(crate::store::total()))
}
