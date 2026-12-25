# Evidence

Problems found in [simee](https://github.com/auto-mobile-oss/simee), a desktop app on Rune, read on 2026-12-20 from its
issues, pull requests and git history. Each became a planned rule if its shape can be seen in source. The rule names are
ours. "Certain" means few false positives are expected; "Advice" means the source can't settle it. The three Certain
rules are built; on mek's app they find nothing, which is right ([README](../README.md)). Whether each finds the bug it
came from in simee before its fix is tinkworks/rune-render-lint#5. No Advice rule is built, so their false positives
haven't been counted.

| Rule | What went wrong | Found in | Correct code | From source |
| --- | --- | --- | --- | --- |
| `pixels-set-in-stream` | A new buffer, about 10 MB, for every frame of a stream | [#17](https://github.com/auto-mobile-oss/simee/issues/17) | `Pixels::replace`, reusing the buffer it returns, or `El::native_surface` | Certain, in a loop or frame callback |
| `blocking-in-frame` | A settings page called an API on the UI thread when it opened | [#1527](https://github.com/auto-mobile-oss/simee/issues/1527) | Do it on a thread and bring the answer back through `poll` | Certain for direct calls; a helper hides it |
| `live-only-queues-work` | Queued work waited for the next mouse move | [#41](https://github.com/auto-mobile-oss/simee/issues/41) | `Tx::request_poll` beside `Tx::live_only` | Certain |
| `poll-changed-without-compare` | The window redrew for an answer identical to the last | [#1667](https://github.com/auto-mobile-oss/simee/issues/1667), [#1405](https://github.com/auto-mobile-oss/simee/issues/1405) | Compare first, and return true only if it differs | Advice |
| `unvirtualized-list` | A device list was built in full | [#715](https://github.com/auto-mobile-oss/simee/issues/715) | `virtual_rows`, with the row built in its closure | Advice: the length isn't visible |
| `work-in-view` | Log lines hashed, bodies of up to 1 MiB copied and a large mesh walked on every view build | [#1667](https://github.com/auto-mobile-oss/simee/issues/1667), [#975](https://github.com/auto-mobile-oss/simee/issues/975), [#1446](https://github.com/auto-mobile-oss/simee/issues/1446), [#1742](https://github.com/auto-mobile-oss/simee/issues/1742) | Keep the result until its input changes: `memo`, or a cached `Arc` | Advice: the cost isn't visible |
| `ungated-wake` | A flag left set ran a check on every frame | [#907](https://github.com/auto-mobile-oss/simee/issues/907) | Ask for a wake only while there is work | Advice |
| `stream-ignores-visibility` | Frames were read while the window was hidden | [#21](https://github.com/auto-mobile-oss/simee/issues/21) | `App::on_visibility` or `Tx::window_visible`, and a fresh frame when it shows again ([#567](https://github.com/auto-mobile-oss/simee/issues/567)) | Advice |

The fault behind #41 was Rune's own order of work, since fixed: an ordinary handler now gets a `poll` in the same frame.
Only a handler that calls `Tx::live_only` still has to ask. Don't write a rule that every handler must. So
`live-only-queues-work` can't find #41 as it was, in handlers that weren't live-only: it finds the shape that is still
wrong, a live-only handler that changes what `poll` reads.

What each Certain rule takes as certain, and where it says it couldn't tell instead:

- `pixels-set-in-stream`: a `Pixels` is Rune's only when its module's `use` items lead to a `rune` crate, and it is
  known by its making, its written type or a struct field's. A set on anything else in a loop is named as not read. A
  loop runs more than once, unless every way on from the set leaves it by `break` or `return`, as in waiting for a
  first frame; a `Pixels` made inside it is a new one each round, so it isn't a stream. A clone, a borrow
  or a field is as old as what it is of, and the item of a loop is new in each round of that loop.
- `blocking-in-frame`: the calls that wait are the standard library's, known by their full path through the module's
  `use` items, and a channel's `recv` or a thread's `join` by their name unless the app has a method of that name.
  #1527's call to the app's API ran from the page's `open()`, not in a handler's own body, so the app's own functions
  are followed, by what the names in their module stand for: another crate's function is never taken for the app's of
  the same name, and `Type::name` never for a free function. A name that can't be told is named, not guessed. Calling
  an `async fn` runs nothing yet, so it isn't one of these. In a desktop app of the owner's, what the rule found was tracing
  that only a debug build has, and only when an environment variable asks (tinkworks/rune-render-lint#24): a finding
  names its `cfg`, and `render-ok` is for what the source can't show, such as the variable.
- `live-only-queues-work`: a change is an assignment to the state's field or an `append`, `extend`, `insert` or `push`
  on it, or a `std::mem::swap` or `replace` of it; what `poll` reads is every field of the state it names other than to
  set it. Fields are compared by their whole path, `scene.hovering`: it is a finding when `poll` reads what changed or
  something in it, not read when `poll` reads something around it, and nothing when the paths part. Only a `poll` of
  the same state counts, by the written types. The change and `live_only` must be on one way through the handler: Rune
  polls after a way that isn't live-only. Under two separate conditions, whether one call does both can't be seen, so
  the handler is named as not read. A field `poll` reads only through a function out of sight makes the handler not
  read, never a finding.

## Rule without a bug behind it

`memo-missing-input`: a `memo` whose version leaves out something its closure reads shows old content. Rune's
documentation forbids it, but no such bug was found in simee. Rune already warns in a debug build about a replaced memo
key and a reused memo id, so don't check those.

## What source can't show

- Copies inside Rune's renderer ([#18](https://github.com/auto-mobile-oss/simee/issues/18), [#19](https://github.com/auto-mobile-oss/simee/issues/19), [#20](https://github.com/auto-mobile-oss/simee/issues/20)): fixed in Rune, not in an app.
- Two limits that disagree, so every poll sees a change ([#1396](https://github.com/auto-mobile-oss/simee/issues/1396)).
- An old answer that lands under another app ([#1740](https://github.com/auto-mobile-oss/simee/issues/1740), [#825](https://github.com/auto-mobile-oss/simee/issues/825)): program logic, not a shape.
- Whether a frame was late. That takes a running app.
