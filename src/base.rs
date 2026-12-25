//! `--base REV`: the `.rs` files a change touches and the lines it adds, as git tells them. It knows nothing of this
//! tool's rules, so that rune-a11y-lint can take it as it is.
//!
//! The change is what the working tree has and the merge base of `REV` and `HEAD` doesn't: commits, what isn't committed
//! yet, and files git doesn't track or ignore. A file that moved adds only the lines that differ.

use std::ops::Range;
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, Stdio};

/// A file that a change touches, and that is still there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Touched {
    /// From the root. Empty when the root is the file.
    pub(crate) path: PathBuf,
    pub(crate) added: Added,
}

/// The lines a change adds to a file: 1-based, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Added(Vec<Range<usize>>);

impl Added {
    /// Every line of the file.
    fn all() -> Added {
        Added(std::iter::once(1..usize::MAX).collect())
    }

    pub(crate) fn has(&self, line: usize) -> bool {
        self.0.iter().any(|r| r.contains(&line))
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn push(&mut self, line: usize) {
        match self.0.last_mut() {
            Some(last) if last.end == line => last.end += 1,
            _ => self.0.push(line..line + 1),
        }
    }
}

/// The `.rs` files under `root`, or `root` itself when it is a file, that the change since `rev` touches, by path. The
/// directories the reader leaves out are left out here too.
pub(crate) fn touched(root: &Path, rev: &str) -> Result<Vec<Touched>, String> {
    // Git would take it for an option.
    if rev.is_empty() || rev.starts_with('-') {
        return Err(format!("--base: `{rev}` is no revision"));
    }
    let is_file = std::fs::metadata(root).map_err(|e| format!("{}: {e}", root.display()))?.is_file();
    let (dir, only) = if is_file {
        let name = root.file_name().and_then(|n| n.to_str()).ok_or_else(|| format!("{}: its name isn't UTF-8", root.display()))?;
        let dir = root.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        (dir, format!(":(literal){name}"))
    } else {
        (root, "*.rs".to_string())
    };
    // What a user's configuration may change in the form of a diff is set here.
    let diff = git(
        dir,
        &[
            "diff",
            "--merge-base",
            "--unified=0",
            "--relative",
            "--find-renames",
            "--diff-filter=d",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            "--text",
            "--no-color",
            "--no-ext-diff",
            "--no-textconv",
            rev,
            "--",
            &only,
        ],
    )?;
    let untracked = git(dir, &["ls-files", "--others", "--exclude-standard", "-z", "--", &only]);
    // Both are waited for, whichever fails.
    let diff = answer(diff);
    let untracked = untracked.and_then(answer);
    let mut out = parse(&diff?)?;
    for path in untracked?.split(|&b| b == 0).filter(|p| !p.is_empty()) {
        out.push(Touched { path: path_of(path)?, added: Added::all() });
    }
    if is_file {
        for t in &mut out {
            t.path = PathBuf::new();
        }
    } else {
        out.retain(|t| is_read(&t.path) && !root.join(&t.path).is_dir());
    }
    out.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(out)
}

fn git(dir: &Path, args: &[&str]) -> Result<Child, String> {
    Command::new("git")
        .args(["--no-optional-locks", "-c", "core.quotePath=off"])
        .args(args)
        .current_dir(dir)
        // With it, `*.rs` would be the name of one file, and every change would look empty.
        .env_remove("GIT_LITERAL_PATHSPECS")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("--base: git didn't start: {e}"))
}

fn answer(git: Child) -> Result<Vec<u8>, String> {
    let out = git.wait_with_output().map_err(|e| format!("--base: git gave no answer: {e}"))?;
    if out.status.success() { Ok(out.stdout) } else { Err(format!("--base: {}", String::from_utf8_lossy(&out.stderr).trim_end())) }
}

/// Whether the reader reads a file at this path under its root: its `list` leaves the same directories out.
fn is_read(path: &Path) -> bool {
    let mut in_src = false;
    path.parent().into_iter().flat_map(Path::components).all(|c| {
        let Component::Normal(name) = c else { return true };
        let name = name.to_string_lossy();
        let skipped = name.starts_with('.') || (!in_src && matches!(&*name, "target" | "vendor" | "node_modules"));
        in_src |= name == "src";
        !skipped
    })
}

fn path_of(bytes: &[u8]) -> Result<PathBuf, String> {
    let path = std::str::from_utf8(bytes).map_err(|_| format!("--base: {}: its name isn't UTF-8", String::from_utf8_lossy(bytes)))?;
    // Git quotes a name with a quote, a backslash or a control character in it.
    if path.starts_with('"') { Err(format!("--base: {path}: a name git quotes can't be read")) } else { Ok(PathBuf::from(path)) }
}

/// Reads git's diff. The lines of a hunk are counted by its header, so that code that looks like a header isn't one.
fn parse(diff: &[u8]) -> Result<Vec<Touched>, String> {
    let mut out: Vec<Touched> = Vec::new();
    let mut lines = diff.split(|&b| b == b'\n');
    while let Some(line) = lines.next() {
        if let Some(path) = line.strip_prefix(b"+++ ") {
            // Git ends a name that has a space in it with a tab.
            let path = path.strip_suffix(b"\t").unwrap_or(path);
            // Quoted, the prefix is inside the quotes: `path_of` refuses it.
            let path = path_of(path.strip_prefix(b"b/").unwrap_or(path))?;
            out.push(Touched { path, added: Added::default() });
        } else if line.starts_with(b"@@ ") {
            let unread = || format!("--base: a line of git's diff can't be read: {}", String::from_utf8_lossy(line));
            let (mut old, mut at, mut new) = hunk(line).ok_or_else(unread)?;
            let file = out.last_mut().ok_or_else(unread)?;
            while old > 0 || new > 0 {
                let line = lines.next().ok_or("--base: git's diff ends inside a hunk")?;
                match line.first() {
                    Some(b'\\') => {}
                    Some(b'-') => old = old.saturating_sub(1),
                    added => {
                        if added == Some(&b'+') {
                            file.added.push(at);
                        } else {
                            old = old.saturating_sub(1);
                        }
                        at += 1;
                        new = new.saturating_sub(1);
                    }
                }
            }
        }
    }
    Ok(out)
}

/// `@@ -12,3 +14,2 @@ fn f() {`: how many lines the hunk has of the old file, and its first line and how many of the new.
fn hunk(line: &[u8]) -> Option<(usize, usize, usize)> {
    let mut words = line.split(|&b| b == b' ').skip(1);
    let mut side = |sign: u8| {
        let word = std::str::from_utf8(words.next()?.strip_prefix(&[sign])?).ok()?;
        let (start, count) = word.split_once(',').unwrap_or((word, "1"));
        Some((start.parse::<usize>().ok()?, count.parse::<usize>().ok()?))
    };
    let ((_, old), (start, new)) = (side(b'-')?, side(b'+')?);
    Some((old, start, new))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(t: &Touched) -> Vec<usize> {
        (1..40).filter(|&l| t.added.has(l)).collect()
    }

    #[test]
    fn a_diff_gives_each_file_and_its_added_lines() {
        let diff = concat!(
            "diff --git a/src/a.rs b/src/a.rs\nindex 1..2 100644\n--- a/src/a.rs\n+++ b/src/a.rs\n",
            "@@ -3,2 +3 @@ fn f() {\n-old\n--- a/not/a/header\n+one\n",
            "@@ -9,0 +9,3 @@\n+two\n+++ b/not/a/header\n+@@ -1 +1 @@\n",
            // Context, though none is asked for.
            "@@ -20,3 +22,4 @@\n same\n\n+three\n same\n",
            "diff --git a/b c.rs b/b c.rs\n--- a/b c.rs\t\n+++ b/b c.rs\t\n@@ -4,2 +3,0 @@\n-x\n-y\n",
            "diff --git a/new.rs b/new.rs\n--- /dev/null\n+++ b/new.rs\n@@ -0,0 +1 @@\n+x\n\\ No newline at end of file\n",
        );
        let found = parse(diff.as_bytes()).expect("it is a diff");
        let paths: Vec<_> = found.iter().map(|t| t.path.to_str().expect("UTF-8")).collect();
        assert_eq!(paths, ["src/a.rs", "b c.rs", "new.rs"]);
        assert_eq!(lines(&found[0]), [3, 9, 10, 11, 24]);
        assert!(found[1].added.is_empty(), "it only removes");
        assert_eq!(lines(&found[2]), [1]);
    }

    #[test]
    fn a_diff_that_cannot_be_read_is_an_error() {
        for diff in ["+++ \"b/a\\\"b.rs\"\n", "+++ b/a.rs\n@@ what @@\n", "@@ -1 +1 @@\n+x\n", "+++ b/a.rs\n@@ -1 +1,3 @@\n+x"] {
            assert!(parse(diff.as_bytes()).is_err(), "{diff}");
        }
        assert_eq!(parse(b""), Ok(Vec::new()));
    }

    #[test]
    fn the_directories_the_reader_leaves_out_are_left_out() {
        for (path, read) in [
            ("lib.rs", true),
            ("src/target/a.rs", true),
            ("target/a.rs", false),
            ("a/vendor/src/b.rs", false),
            ("node_modules/b.rs", false),
            ("src/.hidden/b.rs", false),
        ] {
            assert_eq!(is_read(Path::new(path)), read, "{path}");
        }
    }
}
