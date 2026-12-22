//! Runs the built binary the way CI does.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rune-render-lint")).args(args).output().expect("run rune-render-lint")
}

fn fixture(name: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name).display().to_string()
}

/// An empty directory of its own under `CARGO_TARGET_TMPDIR`.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make a directory");
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace(&fixture(""), "")
}

#[test]
fn prints_its_version() {
    let out = run(&["--version"]);
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), concat!("rune-render-lint ", env!("CARGO_PKG_VERSION")));
}

#[test]
fn checking_nothing_is_not_a_pass() {
    let out = run(&[]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("<ROOT>"));
    // No rule is built: reading the app is not a check.
    let out = run(&[&fixture("app")]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("nothing was checked"));
}

#[test]
fn lists_each_kind_once() {
    let out = run(&["--places", &fixture("app")]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert_eq!(
        text(&out.stdout),
        concat!(
            "app/src/lib.rs:10:1: view: view\n",
            "app/src/lib.rs:11:56: handler: closure (on_press)\n",
            "app/src/lib.rs:14:1: poll: poll (AppSpec.poll)\n",
        )
    );
    assert_eq!(
        text(&out.stderr),
        "1 views, 1 poll hooks, 1 handlers in 1 files; not listed: 0 in test code, 0 possible poll hooks or handlers out of sight, \
         0 functions returning a type that holds El, 0 other names for El; 0 macros not read\n"
    );
}

/// An alias of El, a handler that comes in as a parameter, `impl Into<El>` and test code: each is said, none listed.
#[test]
fn what_is_not_listed_is_said() {
    let out = run(&["--places", &fixture("edges")]);
    assert_eq!(text(&out.stdout), "edges/src/lib.rs:15:1: view: button\n");
    assert_eq!(
        text(&out.stderr),
        concat!(
            "edges/src/lib.rs:16:20: not read: what `on_press` is given, `on_press`, is out of sight; it may be a handler\n",
            "edges/src/lib.rs:5:6: not read: `Ui` is another name for El, and a function that returns it isn't listed as a view\n",
            "1 views, 0 poll hooks, 0 handlers in 1 files; not listed: 2 in test code, 1 possible poll hooks or handlers out of sight, 1 functions ",
            "returning a type that holds El, 1 other names for El; 0 macros not read\n",
        )
    );
    assert_eq!(out.status.code(), Some(0));
}

/// Two files, and a macro whose arguments aren't expressions: it may hold a view, so it is named.
#[test]
fn a_macro_that_is_not_read_is_named() {
    let dir = scratch("macros");
    std::fs::write(dir.join("a.rs"), "\n\n\nfn a() -> El { row() }\n").expect("write");
    std::fs::write(dir.join("b.rs"), "fn b() -> El { row() }\nviews! { a => row().on_press(go) }\n").expect("write");
    let out = run(&["--places", &dir.display().to_string()]);
    assert_eq!(out.status.code(), Some(0));
    let root = dir.display();
    assert_eq!(text(&out.stdout), format!("{root}/a.rs:4:1: view: a\n{root}/b.rs:1:1: view: b\n"));
    let why = text(&out.stderr);
    assert!(why.contains("b.rs:2:1: not read: the arguments of `views!`") && why.contains("1 macros not read"), "{why}");
}

#[test]
fn no_rust_file_is_no_answer() {
    let dir = scratch("empty");
    std::fs::write(dir.join("notes.md"), "no Rust").expect("write");
    let out = run(&["--places", &dir.display().to_string()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("no .rs file"), "{}", text(&out.stderr));
    assert_eq!(text(&out.stdout), "");
}

#[test]
fn a_file_that_does_not_parse_is_no_answer() {
    let dir = scratch("broken");
    std::fs::write(dir.join("good.rs"), "fn view() -> El { row() }\n").expect("write");
    std::fs::write(dir.join("bad.rs"), "fn view() -> El {\n    row(\n}\n").expect("write");
    let out = run(&["--places", &dir.display().to_string()]);
    assert_eq!(out.status.code(), Some(2));
    let stderr = text(&out.stderr);
    assert!(stderr.contains("bad.rs:3:1:") && stderr.contains("nothing was checked") && !stderr.contains("good.rs"), "{stderr}");
    assert_eq!(text(&out.stdout), "");
}

#[test]
fn a_tree_without_a_place_is_no_answer() {
    let dir = scratch("plain");
    std::fs::write(dir.join("lib.rs"), "pub fn add(a: u8, b: u8) -> u8 { a + b }\n#[test] fn v() -> El { row() }\n").expect("write");
    let out = run(&["--places", &dir.display().to_string()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("no view, poll hook or handler outside tests"));
}
