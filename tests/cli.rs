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
    // Functions only for tests: no rule has anything to read.
    let dir = scratch("only-tests");
    std::fs::write(dir.join("lib.rs"), "#[cfg(test)]\nmod tests {\n    fn v() -> El { row() }\n}\n").expect("write");
    let out = run(&[&dir.display().to_string()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("no function outside tests in 1 files\nrune-render-lint: nothing was checked"));
    assert_eq!(text(&out.stdout), "");
}

/// The failing fixture of each rule: each finding with its rule and `file:line:col`, and exit 1.
#[test]
fn each_rule_finds_its_mistake() {
    let expected = [
        (
            "pixels-set-in-stream/fails.rs",
            concat!(
                "pixels-set-in-stream/fails.rs:20:19: pixels-set-in-stream: `Pixels::set` in a loop drops the buffer of the frame ",
                "before and takes a new one each time: use `Pixels::replace` and fill the buffer it gives back\n",
                "pixels-set-in-stream/fails.rs:35:25: pixels-set-in-stream: `Pixels::set` in a poll hook, which runs at the start ",
                "of every frame, drops the buffer of the frame before and takes a new one each time: use `Pixels::replace` and ",
                "fill the buffer it gives back\n",
            ),
        ),
        (
            "blocking-in-frame/fails.rs",
            concat!(
                "blocking-in-frame/fails.rs:15:17: blocking-in-frame: `std::fs::read_to_string` waits in this view, which runs ",
                "whenever the view is built: run it on a thread and bring the answer back through `poll`\n",
                "blocking-in-frame/fails.rs:16:57: blocking-in-frame: `State::open`, which calls `tooling_policy`, which calls ",
                "`std::os::unix::net::UnixStream::connect` (blocking-in-frame/fails.rs:28:29), waits in this handler, which runs ",
                "on the UI thread: run it on a thread and bring the answer back through `poll`\n",
                "blocking-in-frame/fails.rs:35:23: blocking-in-frame: `Receiver::recv` waits in this poll hook, which runs at the ",
                "start of every frame: run it on a thread and bring the answer back through `poll`\n",
            ),
        ),
        (
            "live-only-queues-work/fails.rs",
            concat!(
                "live-only-queues-work/fails.rs:17:12: live-only-queues-work: this handler calls `live_only` and changes `actions` ",
                "(live-only-queues-work/fails.rs:19:13), which `poll` reads, but doesn't ask for a poll: the work waits for the ",
                "next event; call `tx.request_poll()` beside `tx.live_only()`\n",
            ),
        ),
    ];
    for (file, findings) in expected {
        let out = run(&[&fixture(file)]);
        assert_eq!(text(&out.stdout), findings, "{file}");
        let stderr = text(&out.stderr);
        assert!(stderr.contains("not read: 0 for pixels-set-in-stream, 0 for blocking-in-frame, 0 for live-only-queues-work"), "{stderr}");
        assert_eq!(out.status.code(), Some(1), "{file}: {stderr}");
    }
}

/// The passing fixture of each rule: the fix, code that only looks like the mistake, and a site marked right on purpose.
#[test]
fn each_rule_passes_its_fix() {
    for (file, silenced) in
        [("pixels-set-in-stream/passes.rs", 1), ("blocking-in-frame/passes.rs", 1), ("live-only-queues-work/passes.rs", 0)]
    {
        let out = run(&[&fixture(file)]);
        let stderr = text(&out.stderr);
        assert_eq!(text(&out.stdout), "", "{file}: {stderr}");
        assert!(stderr.starts_with("0 findings in 1 files"), "{file}: {stderr}");
        assert!(stderr.trim_end().ends_with(&format!("; {silenced} silenced by render-ok")), "{file}: {stderr}");
        assert_eq!(out.status.code(), Some(0), "{file}: {stderr}");
    }
}

/// A mark without a reason, one that silences nothing and one that names no rule: each is a finding.
#[test]
fn a_wrong_mark_is_a_finding() {
    let out = run(&[&fixture("render-ok/lib.rs")]);
    assert_eq!(
        text(&out.stdout),
        concat!(
            "render-ok/lib.rs:7:13: blocking-in-frame: `render-ok(blocking-in-frame)` needs a reason: `// render-ok(blocking-in-frame): why`\n",
            "render-ok/lib.rs:8:8: render-ok: `render-ok(pixels-set-in-stream)` silences nothing: no `pixels-set-in-stream` finding is on the ",
            "line it marks; remove it\n",
            "render-ok/lib.rs:9:14: render-ok: `render-ok(blocking)` names no rule: the rules are pixels-set-in-stream, blocking-in-frame, ",
            "live-only-queues-work\n",
        )
    );
    assert_eq!(out.status.code(), Some(1));
}

/// Calls that can't be followed are said, with what they may reach, and the rule doesn't guess.
#[test]
fn what_is_not_read_is_said_and_is_not_a_finding() {
    let dir = scratch("unsure");
    std::fs::write(
        dir.join("lib.rs"),
        concat!(
            "fn view() -> El { row().on_press(|s: &mut S| save()) }\n",
            "mod a { pub fn save() { std::fs::write(\"a\", \"b\"); } }\n",
            "mod b { pub fn save() {} }\n",
            "fn pump(rx: Rx) { rx.each(|p| loop { p.set(1, 1, frame()); }) }\n",
        ),
    )
    .expect("write");
    let out = run(&[&dir.display().to_string()]);
    assert_eq!(text(&out.stdout), "");
    let root = dir.display();
    let stderr = text(&out.stderr);
    assert!(
        stderr.contains(&format!(
            "{root}/lib.rs:1:46: not read (blocking-in-frame): `save` isn't followed: 2 functions of the tree are called `save`, and \
             which this calls can't be told; `save` reaches `std::fs::write` ({root}/lib.rs:2:25)\n"
        )),
        "{stderr}"
    );
    assert!(stderr.contains(&format!("{root}/lib.rs:4:40: not read (pixels-set-in-stream): `p.set(..)` in a loop")), "{stderr}");
    assert!(stderr.contains("not read: 1 for pixels-set-in-stream, 1 for blocking-in-frame, 0 for live-only-queues-work"), "{stderr}");
    assert_eq!(out.status.code(), Some(0));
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
