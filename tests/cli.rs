//! Runs the built binary the way CI does.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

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

/// One mark on a helper's `fn` holds for both calls that wait in it. Without the mark, one finding names both.
#[test]
fn a_mark_on_a_fn_holds_for_each_wait_in_it() {
    let marked = fixture("blocking-in-frame/marked-fn.rs");
    let out = run(&[&marked]);
    assert_eq!(text(&out.stdout), "");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stderr).trim_end().ends_with("; 1 silenced by render-ok"), "{}", text(&out.stderr));

    let source = std::fs::read_to_string(&marked).expect("read the fixture");
    let unmarked: Vec<&str> = source.lines().filter(|l| !l.contains("render-ok")).collect();
    let file = scratch("unmarked-fn").join("main.rs");
    std::fs::write(&file, unmarked.join("\n")).expect("write");
    let file = file.display().to_string();
    let out = run(&[&file]);
    assert_eq!(
        text(&out.stdout),
        format!(
            "{file}:21:5: blocking-in-frame: `frame`, which calls `std::fs::write` ({file}:13:21), waits in this poll hook, which runs \
             at the start of every frame: run it on a thread and bring the answer back through `poll`; and 1 more call that waits: \
             `std::fs::read` ({file}:14:21)\n"
        )
    );
    assert_eq!(out.status.code(), Some(1));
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

/// Why `stderr` says that `rule` wasn't checked, if it does.
fn not_checked<'a>(stderr: &'a str, rule: &str) -> Option<&'a str> {
    stderr.lines().find_map(|l| l.strip_prefix(&format!("not checked ({rule}): ")))
}

/// `--rule` and `--skip` choose the rules. One that didn't run is said, and a mark for it isn't taken for a useless one.
#[test]
fn only_the_chosen_rules_run() {
    let dir = scratch("chosen");
    write(
        &dir,
        "lib.rs",
        concat!(
            "use rune::Pixels;\n",
            "fn view() -> El { text(std::fs::read_to_string(\"a\")) }\n",
            "fn pump(p: &Pixels) { loop { p.set(1, 1, frame()); } }\n",
            "fn quiet() {} // render-ok(blocking-in-frame): nothing waits here\n",
        ),
    );
    let root = dir.display().to_string();
    let rules = |args: &[&str]| {
        let out = run(&[args, &[root.as_str()]].concat());
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let found: Vec<String> = stdout.lines().filter_map(|l| l.split(": ").nth(1)).map(str::to_string).collect();
        (out.status.code(), found, String::from_utf8_lossy(&out.stderr).into_owned())
    };
    // Each rule's findings together, in the order the rules run in, not the order of the lines.
    let (code, found, stderr) = rules(&[]);
    assert_eq!((code, found), (Some(1), ["pixels-set-in-stream", "blocking-in-frame", "render-ok"].map(String::from).to_vec()), "{stderr}");
    assert!(!stderr.contains("not checked") && !stderr.contains("checking"), "{stderr}");

    let (code, found, stderr) = rules(&["--skip", "blocking-in-frame"]);
    assert_eq!((code, found), (Some(1), vec!["pixels-set-in-stream".to_string()]), "{stderr}");
    assert_eq!(not_checked(&stderr, "blocking-in-frame"), Some("left out by --skip"), "{stderr}");
    assert!(stderr.contains("not read: 0 for pixels-set-in-stream, 0 for live-only-queues-work, 0 possible"), "{stderr}");

    let (code, found, stderr) = rules(&["--rule", "live-only-queues-work", "--progress"]);
    assert_eq!((code, found), (Some(0), Vec::new()), "{stderr}");
    assert!(stderr.starts_with("checking live-only-queues-work...\n"), "{stderr}");
    assert_eq!(not_checked(&stderr, "pixels-set-in-stream"), Some("left out by --rule"), "{stderr}");

    let two = ["--rule", "blocking-in-frame", "--rule", "pixels-set-in-stream", "--skip", "pixels-set-in-stream"];
    let (code, found, stderr) = rules(&two);
    assert_eq!((code, found), (Some(1), ["blocking-in-frame", "render-ok"].map(String::from).to_vec()), "{stderr}");

    // No rule left, a rule that isn't one, and a budget that is none: nothing is checked, and that is no pass.
    for wrong in [
        ["--rule=blocking-in-frame", "--skip=blocking-in-frame"],
        ["--rule=blocking", "--progress"],
        ["--budget=0s", "--progress"],
        ["--memory=2", "--progress"],
        ["--places", "--rule=blocking-in-frame"],
    ] {
        let (code, found, stderr) = rules(&wrong);
        assert_eq!((code, found), (Some(2), Vec::new()), "{wrong:?}: {stderr}");
    }
}

/// A rule over its budget is stopped and said, what the others found is printed, and the exit code is no pass.
#[test]
fn a_rule_over_its_budget_is_no_answer() {
    // `poll` reads so many fields that keeping them takes `live-only-queues-work` megabytes; the other rules keep none.
    let mut reads = String::new();
    (0..8000).for_each(|i| reads.push_str(&format!("    n += s.a_field_of_the_state_{i};\n")));
    let app = format!(
        "{}{}fn poll(s: &mut State, _now: f64, _tx: &mut Tx) -> bool {{\n    let mut n = 0;\n{reads}    n > 0\n}}\n{}",
        "use rune::{App, AppSpec, El, Tx};\n",
        "fn view(s: &State) -> El { text(std::fs::read_to_string(\"a\")).on_press(|s: &mut State, tx: &mut Tx| { tx.live_only(); s.n = 1; }) }\n",
        "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), State::default, view) }).run() }\n",
    );
    let dir = scratch("over-budget");
    write(&dir, "main.rs", &app);
    let root = dir.display().to_string();

    let out = run(&["--memory", "500KB", "--budget", "5m", &root]);
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(stdout.lines().count() == 1 && stdout.contains("main.rs:2:33: blocking-in-frame: "), "{stdout}{stderr}");
    let why = "over its budget: it took more than 500 KB of memory";
    assert_eq!(not_checked(&stderr, "live-only-queues-work"), Some(why), "{stderr}");
    assert!(stderr.contains("not read: 0 for pixels-set-in-stream, 0 for blocking-in-frame, 0 possible"), "{stderr}");
    assert_eq!(out.status.code(), Some(2), "{stderr}");

    let out = run(&["--budget", "1ms", "--rule", "live-only-queues-work", &root]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(not_checked(&stderr, "live-only-queues-work"), Some("over its budget after 1 ms"), "{stderr}");
    assert_eq!((out.status.code(), out.stdout.is_empty()), (Some(2), true), "{stderr}");
}

/// Runs git in `dir` with nothing of the machine's configuration.
fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "init.defaultBranch=main"])
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .expect("run git");
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

fn write(dir: &Path, name: &str, text: &str) {
    let path = dir.join(name);
    std::fs::create_dir_all(path.parent().expect("it is in a directory")).expect("make a directory");
    std::fs::write(path, text).expect("write");
}

fn commit(dir: &Path) {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "-m", "c"]);
}

/// A repository of one commit: `app/src/lib.rs` is `base/before.rs`.
fn repository(name: &str) -> PathBuf {
    let dir = scratch(name);
    git(&dir, &["init", "-q"]);
    write(&dir, "app/src/lib.rs", include_str!("fixtures/base/before.rs"));
    write(&dir, "app/src/store.rs", "pub fn total() -> String {\n    std::fs::read_to_string(\"total\").unwrap_or_default()\n}\n");
    commit(&dir);
    dir
}

/// `--base` on `app`: the exit code, stdout without the directory's path, stderr.
fn since(dir: &Path, rev: &str) -> (Option<i32>, String, String) {
    let root = dir.join("app").display().to_string();
    let out = run(&[&format!("--base={rev}"), &root]);
    let clean = |b: &[u8]| String::from_utf8_lossy(b).replace(&root, "app");
    (out.status.code(), clean(&out.stdout), clean(&out.stderr))
}

/// Two commits: the finding of the first isn't said again, nor that a mark which another file explains does nothing.
#[test]
fn base_reports_only_what_the_change_adds() {
    let dir = repository("base");
    write(&dir, "app/src/lib.rs", include_str!("fixtures/base/after.rs"));
    commit(&dir);
    let (code, stdout, stderr) = since(&dir, "HEAD~1");
    assert_eq!(
        stdout,
        concat!(
            "app/src/lib.rs:6:10: blocking-in-frame: `std::fs::read_to_string` waits in this view, which runs whenever the view is ",
            "built: run it on a thread and bring the answer back through `poll`\n",
        ),
        "{stderr}"
    );
    assert_eq!(code, Some(1));
    assert!(stderr.contains("1 findings in 1 files"), "only the touched file is read: {stderr}");
    assert!(stderr.contains("findings on other lines of these files, and 1 render-ok marks"), "{stderr}");
    // One file as the root.
    let file = dir.join("app/src/lib.rs").display().to_string();
    let out = run(&["--base", "HEAD~1", &file]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).replace(&file, "app/src/lib.rs"), stdout);
}

/// The change is told from where the branch left `REV`, with what isn't committed or tracked yet, whatever git is
/// configured to print.
#[test]
fn base_takes_the_merge_base_and_the_working_tree() {
    let bad = |name: &str| format!("fn {name}() -> El {{\n    text(std::fs::read_to_string(\"a\"))\n}}\n");
    let dir = repository("base-branch");
    git(&dir, &["checkout", "-q", "-b", "work"]);
    git(&dir, &["checkout", "-q", "main"]);
    write(&dir, "app/src/later.rs", &bad("later"));
    write(&dir, "app/src/store.rs", "pub fn total() {}\n");
    commit(&dir);
    git(&dir, &["checkout", "-q", "work"]);
    git(&dir, &["mv", "app/src/lib.rs", "app/src/moved.rs"]);
    write(&dir, "app/src/a b.rs", &bad("staged"));
    git(&dir, &["add", "-A"]);
    write(&dir, "app/src/n\u{e9}w.rs", &bad("untracked"));
    write(&dir, "app/target/out.rs", "not Rust (");
    write(&dir, "outside.rs", "not Rust (");
    for (key, value) in [("diff.noprefix", "true"), ("color.ui", "always"), ("diff.context", "9"), ("diff.renames", "false")] {
        git(&dir, &["config", key, value]);
    }
    let (code, stdout, stderr) = since(&dir, "main");
    let places: Vec<&str> = stdout.lines().filter_map(|l| l.split_once(": ")).map(|(at, _)| at).collect();
    assert_eq!(places, ["app/src/a b.rs:2:10", "app/src/n\u{e9}w.rs:2:10"], "{stderr}");
    assert_eq!(code, Some(1));
}

/// A change that adds nothing to check has an exit code of its own, and one that can't be told is no answer.
#[test]
fn base_with_nothing_to_check_is_not_a_pass() {
    let dir = repository("base-nothing");
    let (code, stdout, stderr) = since(&dir, "HEAD");
    assert_eq!((code, stdout.as_str()), (Some(3), ""), "{stderr}");
    assert!(stderr.contains("app: the change adds no line to a .rs file\nrune-render-lint: nothing was checked"), "{stderr}");
    // Only lines that go.
    write(&dir, "app/src/store.rs", "pub fn total() -> String {\n}\n");
    write(&dir, "app/notes.md", "no Rust");
    assert_eq!(since(&dir, "HEAD").0, Some(3));
    // Only test code.
    write(&dir, "app/tests/a.rs", "#[test]\nfn v() { std::fs::read(\"a\"); }\n");
    git(&dir, &["checkout", "-q", "app/src/store.rs"]);
    let (code, _, stderr) = since(&dir, "HEAD");
    assert_eq!(code, Some(3), "{stderr}");
    assert!(stderr.contains("no function outside tests in 1 files"), "{stderr}");
    // A change without a view is checked, and passes.
    write(&dir, "app/src/add.rs", "pub fn add(a: u8, b: u8) -> u8 {\n    a + b\n}\n");
    let (code, _, stderr) = since(&dir, "HEAD");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(stderr.contains("0 findings in 2 files, from 0 views"), "{stderr}");

    for rev in ["no-such-rev", "--output=x", "", "HEAD..HEAD"] {
        let (code, stdout, stderr) = since(&dir, rev);
        assert_eq!((code, stdout.as_str()), (Some(2), ""), "{rev}: {stderr}");
        assert!(stderr.contains("--base: ") && stderr.contains("nothing was checked"), "{rev}: {stderr}");
    }
    write(&dir, "app/src/bad.rs", "fn view() -> El {\n    row(\n}\n");
    let (code, _, stderr) = since(&dir, "HEAD");
    assert_eq!(code, Some(2));
    assert!(stderr.starts_with("app/src/bad.rs:3:1: "), "{stderr}");
}

/// The places of the findings on `stdout`, each with its rule and `cfg`.
fn heads(stdout: &[u8]) -> Vec<String> {
    let line = |l: &str| l.splitn(3, ": ").take(2).collect::<Vec<_>>().join(": ");
    text(stdout).lines().map(line).collect()
}

/// A function written once for each build, and a wait behind a feature: a finding names the builds it is in, and one
/// build's check leaves out what that build doesn't compile.
#[test]
fn a_finding_names_the_builds_it_is_in() {
    let twin = "cfg/twin.rs:20:5: blocking-in-frame (cfg(debug_assertions))";
    let feature = "cfg/feature.rs:11:13: blocking-in-frame (cfg(feature = \"frame-dump\"))";
    for (file, args, found) in [
        ("cfg/twin.rs", &[][..], Some(twin)),
        ("cfg/twin.rs", &["--release"], None),
        ("cfg/twin.rs", &["--cfg", "not(debug_assertions)"], None),
        ("cfg/twin.rs", &["--cfg", "debug_assertions"], Some(twin)),
        ("cfg/feature.rs", &[], Some(feature)),
        ("cfg/feature.rs", &["--release"], None),
        ("cfg/feature.rs", &["--cfg", "debug_assertions"], None),
        ("cfg/feature.rs", &["--features", "other,frame-dump"], Some(feature)),
        ("cfg/feature.rs", &["--release", "--cfg", "feature=\"frame-dump\""], Some(feature)),
    ] {
        let out = run(&[args, &[&fixture(file)]].concat());
        let stderr = text(&out.stderr);
        assert_eq!(heads(&out.stdout), found.into_iter().collect::<Vec<_>>(), "{file} {args:?}: {stderr}");
        assert_eq!(out.status.code(), Some(i32::from(found.is_some())), "{file} {args:?}: {stderr}");
        assert!(stderr.contains("0 for blocking-in-frame"), "{file} {args:?}: {stderr}");
        assert_eq!(stderr.contains("\none build: "), !args.is_empty(), "{file} {args:?}: {stderr}");
    }
}

/// A build that can't be, or is given wrongly, checks nothing.
#[test]
fn a_build_that_cannot_be_is_no_answer() {
    for wrong in [
        &["--release", "--cfg", "debug_assertions"][..],
        &["--cfg", "any(a, b)"],
        &["--cfg", "test"],
        &["--cfg", "a b"],
        &["--features", ""],
        &["--features", "app/dump"],
    ] {
        let out = run(&[wrong, &[&fixture("cfg/twin.rs")]].concat());
        assert_eq!((out.status.code(), text(&out.stdout).as_str()), (Some(2), ""), "{wrong:?}: {}", text(&out.stderr));
    }
}

/// The file of `#[cfg(..)] mod name;` is under that too. What a build isn't told is read and counted, and a mark it has no
/// use for is no finding.
#[test]
fn a_build_leaves_out_whole_files() {
    let dir = scratch("build-files");
    write(&dir, "src/lib.rs", "#[cfg(feature = \"dump\")]\nmod dump;\nmod view;\n");
    write(&dir, "src/dump.rs", "pub fn dump() {\n    std::fs::write(\"a\", \"b\"); // render-ok(pixels-set-in-stream): no\n}\n");
    write(
        &dir,
        "src/view.rs",
        concat!(
            "fn view() -> El {\n    #[cfg(feature = \"dump\")]\n    crate::dump::dump(); // render-ok(live-only-queues-work): no\n",
            "    #[cfg(slow)]\n    std::fs::read(\"a\");\n    row()\n}\n",
        ),
    );
    let root = dir.display().to_string();
    let heads = |out: &Output| heads(&out.stdout).iter().map(|h| h.replace(&root, "")).collect::<Vec<_>>();
    let dump = "/src/view.rs:3:5: blocking-in-frame (cfg(feature = \"dump\"))";
    let slow = "/src/view.rs:5:5: blocking-in-frame (cfg(slow))";
    let marks = ["/src/dump.rs:2:34: render-ok", "/src/view.rs:3:29: render-ok"];
    assert_eq!(heads(&run(&[&root])), [&[dump, slow][..], &marks].concat());

    let out = run(&["--release", &root]);
    let stderr = text(&out.stderr);
    assert_eq!(heads(&out), [slow], "{stderr}");
    let said = "one build: 3 pieces of code it doesn't compile were left out; 1 under a cfg that --cfg doesn't tell were read; \
                1 render-ok marks silence nothing in this build, and another may need them\n";
    assert!(stderr.contains(said), "{stderr}");
    assert_eq!(heads(&run(&["--cfg", "not(slow)", &root])), Vec::<String>::new());

    // Read when no build is asked for, a statement only tests compile needs its mark then.
    let marked =
        "fn view() -> El {\n    // render-ok(blocking-in-frame): only tests\n    #[cfg(test)] std::fs::read(\"a\");\n    row()\n}\n";
    write(&dir, "marked/a.rs", marked);
    let marked = dir.join("marked").display().to_string();
    for args in [&[][..], &["--release"], &["--features", "dump"], &["--cfg", "slow"]] {
        let out = run(&[args, &[&marked]].concat());
        assert_eq!((out.status.code(), text(&out.stdout).as_str()), (Some(0), ""), "{args:?}: {}", text(&out.stderr));
    }

    // A build that leaves nothing isn't a pass.
    write(&dir, "alone/a.rs", "#![cfg(feature = \"dump\")]\nfn view() -> El { row() }\n");
    let out = run(&["--release", &dir.join("alone").display().to_string()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(text(&out.stderr).starts_with("one build: 1 pieces"), "{}", text(&out.stderr));
}

/// Functions that each read a field of their own, all below `poll`: the time follows the code, not functions times fields.
/// The bound is far above what it takes, and far below the minutes it took when each call copied the fields read below it.
#[test]
fn many_fields_read_below_poll_take_no_longer() {
    const N: usize = 1600;
    let mut app = String::from("#[derive(Default)]\npub struct State {\n");
    (0..N).for_each(|i| app.push_str(&format!("    pub f{i}: u32,\n")));
    app.push_str("}\n");
    for i in 0..N {
        app.push_str(&format!("fn step{i}(s: &mut State) {{ if s.f{i} > 0 {{ s.f{} += 1; }}", i * 7 % N));
        (i + 1..N.min(i + 3)).for_each(|j| app.push_str(&format!(" step{j}(s);")));
        app.push_str(" }\n");
    }
    app.push_str(concat!(
        "fn poll(s: &mut State, _now: f64, _tx: &mut Tx) -> bool { step0(s); true }\n",
        "fn view(s: &State) -> El { row().on_hover_change(|s: &mut State, inside: bool, tx: &mut Tx| { tx.live_only(); s.f0 = 1; }) }\n",
        "fn main() { App::new(AppSpec { poll: Some(poll), ..AppSpec::new(\"t\", (1.0, 1.0), State::default, view) }).run() }\n",
    ));
    let dir = scratch("many-fields");
    std::fs::write(dir.join("main.rs"), app).expect("write");
    let started = Instant::now();
    let out = run(&[&dir.display().to_string()]);
    let took = started.elapsed();
    let stdout = text(&out.stdout);
    assert_eq!((out.status.code(), stdout.lines().count()), (Some(1), 1), "{stdout}{}", text(&out.stderr));
    assert!(stdout.contains("live-only-queues-work: this handler calls `live_only` and changes `f0`"), "{stdout}");
    assert!(took < Duration::from_secs(20), "it took {took:?}");
}
