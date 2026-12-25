# rune-render-lint

Finds rendering mistakes in [Rune](https://github.com/anomalyco/rune) views from their source, without building the app.

**Status:** the three rules expected to have few false positives, so that a finding may fail a build:
`pixels-set-in-stream`, `blocking-in-frame` and `live-only-queues-work`. The plan is in [AGENTS.md](AGENTS.md).

## Use

```bash
rune-render-lint app            # check every .rs file under app/
rune-render-lint app --base origin/main   # only what the change since origin/main adds
rune-render-lint app --skip live-only-queues-work   # leave a rule out; --rule <name> runs only that one
rune-render-lint app --release   # only what a release build compiles; also --features a,b and --cfg <predicate>
rune-render-lint app --places   # list the views, poll hooks and handlers under app/, one a line
```

A finding is one line on stdout, in the form rune-a11y-lint uses:
``src/android.rs:141:23: pixels-set-in-stream: `Pixels::set` in a loop drops the buffer ...``. Code that is only
compiled for tests isn't checked. A wait that only some builds have says which:
`blocking-in-frame (cfg(debug_assertions)): ...` ([one build](#one-build)). The rules run one after another, and what one found is printed when it ends, sorted by
file and line. What a rule couldn't follow is named on stderr (`not read (<rule>)`), and a summary ends it.

| Rule | Finds | Evidence |
| --- | --- | --- |
| `pixels-set-in-stream` | `Pixels::set` or `set_gamut` in a loop, on a `Pixels` made before the loop, or in a poll hook: each frame drops the buffer before it and takes a new one. `Pixels::replace` gives it back to be filled again. Not a set that the loop always leaves after, by `break` or `return`: it runs once | simee#17 |
| `blocking-in-frame` | A call that waits, in a view, a poll hook or a handler, there or in a function of the app they call: `std::fs` (`read`, `write`, `File::open`, ...), `thread::sleep` and `park`, `TcpStream::connect`, `UnixStream::connect`, `Command::output` and `status`, a channel's `recv` and `recv_timeout`, a thread's `join` | simee#1527 |
| `live-only-queues-work` | A handler that calls `Tx::live_only`, changes a field that the `poll` of the same state reads, and asks for no poll (`request_poll`, `wake_after` or `wake_at`): Rune polls after an ordinary handler, but not after a live-only one | simee#41, Rune's `Tx::request_poll` |

A site that is right on purpose carries `// render-ok(<rule>): <why>` on the line the finding names or in the `//` lines
right above it, as rune-a11y-lint's `a11y-ok` does. Without a reason it stays a finding, which asks for one. A mark that silences
nothing, or names no rule, is a finding of its own (`render-ok: ...`). For `blocking-in-frame` a mark may stand at the
call that waits, in a helper: then it holds for every view, poll hook and handler that reaches it. On the first line of a
`fn`, or in the `//` lines right above it (`///` too, where the mark begins the line), it holds for every call that waits
in that function's body, closures included, and for nothing the function calls. A finding names the call that waits
nearest to it, and up to 20 of the others it reaches without a mark (`; and 1 more call that waits: ...`). It counts the
rest, up to a point: from 100 functions with such calls on it says `at least`. They are those that the finding's own
builds may have, each with its `cfg` when not all of these do.

A rule reports only what it can follow. `blocking-in-frame` and `live-only-queues-work` follow the app's own functions, by
their name, path or `Self::`, and a method when what it is called on is `self` or a name whose type is written. A name
means what its module's own items and `use` items say, so another crate's `load` isn't the app's.
`pixels-set-in-stream` reads each function by itself. A name bound again (`let s = ..`, a closure's `|s|`) is another
one. What a rule can't follow, it says:

| Where | |
| --- | --- |
| A name several of the app's functions have, or a method of the app's called on something whose type isn't written | Each it may be is read: named when one of them reaches what the rule looks for. Not functions that no build has two of, by their `#[cfg]`: [each is followed](#one-build) |
| A name that no item or `use` in sight gives, though the app has a function of that name | The same |
| A `Pixels`-like `set(w, h, rgba)` in a loop on something whose type can't be seen, a `Pixels` of the app's own or a `type` that stands for one, or a `Pixels` that may be older than the loop | Named |
| A closure or a function's name given to something that keeps it for later, which reaches a call that waits | Named |
| A live-only handler that changes what a poll hook out of sight, or a function out of sight, may read | Named |
| A live-only handler that changes `scene.hovering` where `poll` reads all of `scene`. Where `poll` reads only `scene.follow`, nothing is wrong | Named |
| A live-only handler that changes a field a `poll` reads, where the app has several states and the type of the handler's or the `poll`'s isn't written or isn't found | Named |
| A handler that calls `live_only` and changes what `poll` reads under two separate conditions, or asks for a poll only under one: whether one call does both, or asks too, can't be told | Named |
| A function of another crate, a parameter or a variable that holds a function, called in a view, a poll hook or a handler, or in what they call | Counted (`calls into code out of sight`) |

What it doesn't see, and doesn't count:

- for `blocking-in-frame`, calls that wait but aren't in the list above, such as `Path::exists`, a `File`'s `read`,
  `Mutex::lock` or another crate's client; a closure given to `spawn` runs on another thread and isn't read, nor is an
  `async` block or an `async fn`, also when `block_on` waits for it;
- for `pixels-set-in-stream`, a `set` in a function that the loop or the poll hook calls; a loop made by recursion or by
  an iterator's `map` (only `for_each` and `try_for_each` are taken as a loop); and a `Pixels` set in a callback called
  once a frame other than a poll hook, also when a loop that is left after it hands the callback over. A loop left
  after the set in another way than `break` or `return`, such as `panic!` or the `Err` that ends a `try_for_each`, is
  still reported, and so is one whose `break` or `return` stands under a `#[cfg(..)]`, since a build may leave it out. A
  `continue`, `break` or `return` in a macro's own definition isn't seen: with `skip_unless!(more()); break;` after the
  set, where `skip_unless!` has a `continue` in it, the set isn't reported;
- for `live-only-queues-work`, a change by a method that isn't known to add (`push`, `insert`, `extend`, `append`): it
  is a possible change, said only when `poll` reads that field; a `live_only` called by code out of sight that is handed
  the `Tx`; a closure held by a variable that changes a state it captures; and a callback given to a method of `Tx` that
  isn't named `on_*`, which has a state and a `Tx` of its own;
- `cfg!(..)`, which is read as any other condition, and a module written once for each build, of which only the last is
  followed, unless one build is checked;
- the places' own blind spots, below.

## One build

Without the options below, code under any `#[cfg(..)]` but a test's is read. Two functions of one name in one module, or
two methods of one type, that no build has both of (`X` and `not(X)`, or two values of `target_os`) are one function,
written once for each build: `blocking-in-frame` and `live-only-queues-work` follow each. A finding of `blocking-in-frame`
names the `cfg` that the wait, the calls on the way to it and their functions stand under, or, where a function reaches a
wait in more than 16 ways that differ in their builds, only what all of those share; one of `live-only-queues-work`
names the builds that have the mistake, by what the handler, the calls and changes in it and such functions stand under;
where more than 16 `cfg` names meet, it may name none. If every build waits, but each in its own function, each is a
finding. What `poll` reads in only one version of such a function is named as not read; what it reads under a `#[cfg(..)]`
of its own counts as read in every build. A poll hook that is itself written once for each build is named as not read:
check one build to have it read.

`--release`, `--features a,b` and `--cfg <predicate>` check one build, and leave out what it doesn't compile, as tests are:

- `--cfg` takes one name, `slow`, `'target_os = "macos"'` or `'not(slow)'`, and may be given more than once. Two that no
  build has both of are an error.
- With any of the three, `debug_assertions` is on unless `--release` or `--cfg 'not(debug_assertions)'` says otherwise, and a
  feature that isn't named is off. `Cargo.toml` isn't read: name the default features, and those a feature turns on.
- Any other name that isn't given, such as `unix` or one a build script sets, isn't guessed: its code is read, and a
  finding there names its `cfg`. How many pieces of code were left out, and how many were read this way, is said on stderr.
- A mark that silences nothing may be there for another build: if code was left out, a
  statement only tests compile included, it is counted and is no finding.
- An item whose `cfg` names `test` without a `not` is test code, also `any(test, feature = "a")` with `--features a`.

## Choosing rules, and what each may take

`--rule <name>` runs only that rule and `--skip <name>` leaves one out; both may be given more than once. A rule that
didn't run is said on stderr (`not checked (<rule>): left out by --skip`), and a mark for it is neither used nor unused.

Each rule may take 30 s and 2 GB of memory on top of what the source itself takes. `--budget` (`500ms`, `30s`, `5m`) and
`--memory` (`500MB`, `2GB`) change that. A rule that goes over is stopped, the next one runs, and the summary says
`not checked (<rule>): over its budget after 30 s`. The exit code is then 2, whatever the other rules found, so that CI
can't take it for a pass. What the stopped rule had found until then isn't printed: it may not hold. Reading and parsing
the source comes before the rules and has no budget.

When stderr is a terminal, or with `--progress`, it says which rule is running: `checking live-only-queues-work...`.

## Only what a change adds

`--base REV` reports only what is on lines the change adds, and reads only the `.rs` files it touches. The change is what
the working tree has and the merge base of `REV` and `HEAD` doesn't: commits, what isn't committed yet, and new files that
git doesn't ignore. A moved file adds only the lines that differ. It asks `git` (2.30 or newer), so in CI the merge base must
have been fetched.

What it leaves out or can get wrong, because it doesn't read the other files:

- A finding is on the line its rule names. A changed helper that makes an old view wait, or a changed field that an old
  live-only handler queues work in, is found on the old line: it is counted on stderr, not reported.
- A call into a file the change doesn't touch isn't followed. It is counted as a call into code out of sight, or named.
- A mark that silences nothing may silence what another file leads to: it is counted, and is no finding.
- That a file is only in some builds (`#[cfg(debug_assertions)] mod trace;`) isn't said when the line that says so is in
  another file, and `--release` doesn't leave the file out.
- Two things only another file tells can make a finding wrong: that a file is test code (`#[cfg(test)] mod helpers;`; a
  `tests.rs` file or a `tests` directory is known by its name), and that the app has a `recv` or `join` method of its own.

A check without `--base` has none of these limits.

A change without a view is answered in under 50 ms. On mek's app at `b501897` (38 files, 15,865 lines), with one function
added to `panes.rs`, the longest file outside tests that names no `El` (535 lines), 30 runs took 15 to 18 ms, 16 ms in the
middle; a check of everything takes 0.47 s there. A cloud VM with 4 cores of an Intel Xeon at 2.10 GHz, Linux 6.18,
2026-12-25, a release build:
`echo 'pub fn added() {}' >> app/src/panes.rs && time rune-render-lint app --base HEAD`. The time grows with the files a
change touches: on the same machine, mek's `2382080`, which touches 7 files with 98 views, took 229 to 295 ms in 20 runs of
`rune-render-lint app --base HEAD~1`.

## What `--places` lists

A line is `src/lib.rs:1420:1: poll: poll (AppSpec.poll)`: the place, the kind, the function's name (`closure` for one
written there) and what it is given to. They are sorted by file, line and column, and each is listed once: a function
given to several `on_*` methods is one handler. A summary goes to stderr.

It reads with [rune-a11y-lint](https://github.com/tinkworks/rune-a11y-lint)'s reader, which knows names, not types. The
kinds come from Rune's source at the commit mek's app uses (anomalyco/rune `85ff08c`):

- a **view** is a function or method whose return type is written `El`, or a closure held by a variable that gives one;
- a **poll hook** is what a struct's `poll` field is given: `AppSpec::poll`, which Rune calls at the start of every frame
  (`crates/rune-host/src/app/spec.rs`). A closure is listed where it is written, a function where it is defined;
- a **handler** is the callback given to an `on_*`, `chain_on_*` or `set_on_*` method, or to one of `El`'s other methods
  that take one, such as `.modal(true, |s| ..)`, `.key_layer()` and `.a11y_action()` (`CALLBACKS` in `src/places.rs`), and
  what a struct's `on_*` field is given, such as `AppSpec::on_key`. A closure is listed where it is written; a function or
  a closure held by a variable, passed by its name, where it is defined. By name, not type: `App::on_visibility` and
  `Tx::on_anim_complete` are listed too.

What it finds and doesn't list, it says on stderr:

| Code | Listed? |
| --- | --- |
| Compiled only for tests: under `#[cfg(test)]` or `#[test]`, or in a `tests.rs` file or `tests` directory | Counted, not listed |
| A return type that holds `El` but isn't one: `Option<El>`, `Vec<El>`, `impl Into<El>` | Counted, not listed |
| Another name for `El`: `type Ui = El;`, `use rune::El as Ui;` | Each named, not read: a function that returns it isn't listed until the reader follows it (tinkworks/rune-a11y-lint#19) |
| A poll hook or handler whose code can't be found: a parameter, another crate's function, a name several functions share, `h.clone()`. By name: a field such as `on_accent: color()` is named too | Each named, not read |
| A macro whose arguments aren't expressions | Counted, not read |

These it can't see, and so can't count:

- a return type that doesn't name `El`, such as `impl IntoView` or `Self`: it looks like any other function;
- a `poll` or `on_*` field set by a struct's base (`..base()`), by a destructuring assignment or by a method, and functions
  in an array or tuple that such a field is given (tinkworks/rune-a11y-lint#22);
- a function defined in the arguments of a macro, a handler given by a path call (`El::on_press(row(), save)`), and a
  callback given to a method of `App` or `Tx` that isn't named `on_*`;
- files it doesn't read: in a hidden directory, in `node_modules`, in a `target` or `vendor` directory outside `src`,
  behind a link to a directory, or named by `include!`.

On mek's app (the `app` crate of tinkworks/mek at `b501897`, 38 files, 15,865 lines) it lists 192 views, 1 poll hook and
105 handlers; 11 functions return a type that holds `El`, none of the three is in test code, and 1 macro is not read.
That takes 0.22 s in each of three runs: an Apple M3 Max, macOS 26.6.2, 2026-12-22, a release build,
`time rune-render-lint app --places`. Part of it is a second read, to find calls on a receiver out of sight
(tinkworks/rune-a11y-lint#21).

The rules find nothing there, and that is right: the app holds no `Pixels`, its only `std::fs` calls are in `tests.rs`,
and of its two `live_only` calls one is in a hover handler that doesn't name its state (`_: &mut State`) and the other in
a callback given to `Tx::snapshot_static_html`. Nothing is named as not read by a rule. 113 calls into code out of sight
are counted: 38 by a variable that holds one of Rune's functions (`let c = Color::srgb;`), nearly all others to mek's
`mek_ux` crate, and a few by a parameter such as `deeper: impl FnOnce() -> El`. The check takes 0.25 s in each of three
runs, on the same machine and day.

## What it will answer

Some mistakes make a Rune app drop frames, redraw for nothing or show old content. Many have a shape that can be seen
in the source. Beyond the three rules above, rune-render-lint will look for these, as advice first:

- `poll` asking for a redraw because an answer arrived, not because it differed;
- a long list built in full instead of with `virtual_rows`;
- copying, hashing or parsing on every view build.

Each planned rule comes from a problem found in a real app: [docs/evidence.md](docs/evidence.md).

It can't measure. How long a frame takes, and whether a redraw was needed, are only known in a running app.

## Build

```bash
cargo build --release
```

## Exit codes

| Code | Means |
| --- | --- |
| 0 | No finding by the rules that ran, in the functions outside tests (what wasn't read and which rules were left out is on stderr); with `--base`, none on a line the change adds; `--places`: at least one view, poll hook or handler was listed |
| 1 | At least one finding, a mark without a reason among them, or a mark that silences nothing or names no rule |
| 2 | No answer: no `.rs` file, a file that can't be read or parsed, which it names, no function outside tests (`--places`: no view, poll hook or handler outside tests), or output that couldn't be written; a rule that was stopped, over its budget, also when others found something; `--rule` and `--skip` that leave no rule; `--base`: git doesn't know the revision, or finds no merge base |
| 3 | `--base` only: nothing to check. The change adds no line to a `.rs` file, or the files it touches have no function outside tests |

## License

[FSL-1.1-ALv2](LICENSE-FSL.md)
