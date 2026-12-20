# rune-render-lint

Finds rendering mistakes in [Rune](https://github.com/anomalyco/rune) views from their source, without building the app.

**Status:** nothing is checked yet. The command exits with 2 and says so. The plan is in [AGENTS.md](AGENTS.md).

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
| 2 | No answer. Today, always, except for `--help` and `--version` |

## License

[FSL-1.1-ALv2](LICENSE-FSL.md)
