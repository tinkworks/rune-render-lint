# rune-render-lint

Finds rendering mistakes in [Rune](https://github.com/anomalyco/rune) views from their source, without building the app.

**Status:** no rule is built yet. It reads an app's source and lists where the rules will look: every function that
returns `El`, every `poll` hook and every handler. Without `--places` it exits with 2 and says that nothing was checked.
The plan is in [AGENTS.md](AGENTS.md).

## Use

```bash
rune-render-lint app --places   # list the views, poll hooks and handlers under app/, one a line
```

A line is `src/lib.rs:1420:1: poll: poll (AppSpec.poll)`: the place, the kind, the function's name (`closure` for one
written there) and what it is given to. They are sorted by file, line and column, and each is listed once: a function
given to several `on_*` methods is one handler. A summary goes to stderr.

## What it lists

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
That takes 0.52 to 0.53 s over three runs: a 4-core Intel Xeon VM at 2.20 GHz, 2026-12-22, a release build,
`time rune-render-lint app --places`. Half of it is a second read, to find calls on a receiver out of sight
(tinkworks/rune-a11y-lint#21).

## What it will answer

Some mistakes make a Rune app drop frames, redraw for nothing or show old content. Many have a shape that can be seen
in the source. rune-render-lint will look for those shapes:

- a new pixel buffer allocated for every frame of a stream;
- files, sleeps or other blocking calls in a view, `poll` or a handler;
- queued work in a handler that also told Rune nothing needs to run again;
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
| 0 | `--places`: every file it looks at (see above) was read, and at least one view, poll hook or handler was listed |
| 2 | No answer: no rule is built yet (without `--places`), no `.rs` file, a file that can't be read or parsed, which it names, no view, poll hook or handler outside tests, or a list that couldn't be written |

## License

[FSL-1.1-ALv2](LICENSE-FSL.md)
