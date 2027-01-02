# rune-render-lint

Finds rendering mistakes in Rune apps from their source, without building the app.

## Rules

- Work on a branch and open a pull request. Never push to `main`.
- A check answers in under a second. Work grows with the change or the named target, never with the
  size of the repository.
- Never report success for work that didn't happen: no match, no input or an unreadable file is an
  error with its own exit code.
- A new dependency needs a reason: `default-features = false`, only the features used, one version
  of every crate (`deny.toml`).
- No `unsafe`.
- Unit tests live in the module. `tests/cli.rs` runs the built binary. Tests write only under
  `CARGO_TARGET_TMPDIR`.
- A rule needs evidence: a real problem in `docs/evidence.md`, with a link. Say so there if it has none.
- A number in the README names the machine, the date and the command that reproduces it.

## Validate

```bash
cargo fmt --check && cargo lint && cargo t
```

CI also runs `cargo deny`, repo-rules (`repo-rules.toml`), lock-rules, nagz (on pull requests, for what the change adds),
`cargo shear`, actionlint, zizmor, shellcheck and typos. `ci` is the one check to require. `ci/tools.txt` and
`ci/tools.sha256` pin repo-rules, lock-rules, nagz and release-plan, released binaries that
`scripts/pinned-binary.sh` downloads and checks; they are copied from the template, so a bump is made there and
copied out, never here.

## Main is red

The run summary lists the merges it covers. Run the failed test alone at a commit in that range
until you find the one that broke it, then fix forward:

```bash
gh workflow run ci.yml -f job=rust -f ref=<full sha> -f test='test(=name)'
```

## Map

- `src/main.rs`: the command line. It must never exit with 0 without having checked something.
- `src/base.rs`: `--base REV`: the files a change touches and the lines it adds, from git's diff. It knows nothing of the
  rules, so that rune-a11y-lint can take it for its own `--base`.
- `src/budget.rs`: the time and memory one rule may take. A rule asks with `cx.budget.tick()`: `Context::code` and each
  walker's `visit_expr` do. A loop in a rule that can grow with the tree and does neither needs a `tick` of its own.
- `src/cfg.rs`: `#[cfg(..)]`: the predicate each place stands under, which two no build has both of, and `--cfg`,
  `--features` and `--release`. What a build doesn't compile is blanked in the text before the reader reads it, so a rule
  needn't know; a rule that follows calls asks `Context::per_build` for a function written once for each build.
- `src/places.rs`: the views, `poll` hooks and handlers, from what rune-a11y-lint's reader read, and where in Rune's
  source each kind comes from. The reader is a git dependency at a full commit of its main; what it lacks is filed there,
  not copied here. To take a newer one, put its commit in `rev` in `Cargo.toml` and run `cargo update -p rune-a11y-lint`.
- `src/aliases.rs`: other names for `El`, which the reader doesn't follow yet.
- `src/syntax.rs`: each file parsed again for what the reader leaves to its caller: the bodies of functions and
  closures, found by the reader's places, the types of struct fields, and the names in scope.
- `src/scope.rs`: the modules and their `use` items: what a name stands for, or that it can't be told.
- `src/rules/`: one module a rule, and in `mod.rs` what they share: the findings, what isn't read, and how a call is
  followed into the app's own functions. `rounds.rs` tells whether a loop comes round again after a call.
  A rule names or counts what it can't follow; it never guesses.
- `src/marks.rs`: `// render-ok(<rule>): <why>`, in the form of rune-a11y-lint's `a11y-ok`. A mark without a reason,
  or one that silences nothing, is a finding.
- `tests/cli.rs`: runs the built binary on `tests/fixtures/`: for each rule a file that fails and one that passes.
- `docs/evidence.md`: the problems behind each planned rule, and what source can't show.
- `mek/pull-request.js`: what [mek](https://github.com/tinkworks/mek) checks on a pull request, beside `ci.yml`.

## Next

In this order. The rules are described in `docs/evidence.md`.

1. Read a tree's Rust files and find the functions that return `El`, the `poll` hooks and the handlers. No files, or a
   file that can't be parsed, is exit code 2. Built, on rune-a11y-lint's reader.
2. The rules with few false positives: `pixels-set-in-stream`, `blocking-in-frame`, `live-only-queues-work`. Each has a
   fixture that fails and one that passes. A site that is right on purpose carries `// render-ok(<rule>): <why>`. Built.
3. Run them on the version of simee before each fix. A rule that misses the bug it came from isn't done.
4. `poll-changed-without-compare` and `unvirtualized-list`, then `work-in-view`, `ungated-wake` and
   `stream-ignores-visibility`: advice, not failures, until their false positives are counted on a real app.
5. `--base REV`: only what a change adds. Built.
6. `renderLint()` in mek, then releases.
