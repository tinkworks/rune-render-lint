//! Marks that are wrong: without a reason, silencing nothing, naming no rule.

use rune::{El, row};

fn view() -> El {
    // render-ok(blocking-in-frame)
    let _ = std::fs::read("a");
    // render-ok(pixels-set-in-stream): nothing is set here
    row() // render-ok(blocking): not a rule's name
}
