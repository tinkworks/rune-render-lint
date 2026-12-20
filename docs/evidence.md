# Evidence

Problems found in [simee](https://github.com/auto-mobile-oss/simee), a desktop app on Rune, read on 2026-12-20 from its
issues, pull requests and git history. Each became a planned rule if its shape can be seen in source. The rule names are
ours. "Certain" means few false positives are expected; "Advice" means the source can't settle it. No rule is built, so
neither has been measured.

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
Only a handler that calls `Tx::live_only` still has to ask. Don't write a rule that every handler must.

## Rule without a bug behind it

`memo-missing-input`: a `memo` whose version leaves out something its closure reads shows old content. Rune's
documentation forbids it, but no such bug was found in simee. Rune already warns in a debug build about a replaced memo
key and a reused memo id, so don't check those.

## What source can't show

- Copies inside Rune's renderer ([#18](https://github.com/auto-mobile-oss/simee/issues/18), [#19](https://github.com/auto-mobile-oss/simee/issues/19), [#20](https://github.com/auto-mobile-oss/simee/issues/20)): fixed in Rune, not in an app.
- Two limits that disagree, so every poll sees a change ([#1396](https://github.com/auto-mobile-oss/simee/issues/1396)).
- An old answer that lands under another app ([#1740](https://github.com/auto-mobile-oss/simee/issues/1740), [#825](https://github.com/auto-mobile-oss/simee/issues/825)): program logic, not a shape.
- Whether a frame was late. That takes a running app.
