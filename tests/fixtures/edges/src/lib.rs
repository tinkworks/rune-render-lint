//! What isn't listed, and is said.

use rune::{El, Tx, row};

type Ui = El;

fn aliased() -> Ui {
    row()
}

fn maybe() -> impl Into<El> {
    row()
}

fn button(label: El, on_press: impl Fn(&mut State, &mut Tx) + 'static) -> El {
    label.on_press(on_press)
}

#[cfg(test)]
mod tests {
    fn view() -> El {
        row().on_press(|_| {})
    }
}
