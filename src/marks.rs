//! `// render-ok(<rule>): <why>`: a site that is right on purpose, in the same form as rune-a11y-lint's `a11y-ok`. The
//! comment stands on the site's first line or in the `//` lines right above it, `///` included. Without a reason it silences nothing, and
//! one that silences nothing, or names no rule, is a finding of its own.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::ops::{Range, RangeInclusive};

use proc_macro2::{TokenStream, TokenTree};
use rune_a11y_lint::Tree;

use crate::syntax::Site;

/// The rules a mark may name.
pub(crate) const RULES: &[&str] = &["pixels-set-in-stream", "blocking-in-frame", "live-only-queues-work"];

/// The name findings about a mark itself go under.
pub(crate) const MARK: &str = "render-ok";

/// One `render-ok(...)` in a comment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Mark {
    /// Where `render-ok` begins.
    pub(crate) site: Site,
    /// As written between the parentheses.
    pub(crate) rule: String,
    /// Whether a reason follows: `: why`.
    pub(crate) reason: bool,
}

/// What a mark at a site says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Said {
    /// Right on purpose, and why.
    Silenced,
    /// A mark without a reason, which silences nothing.
    NoReason,
}

/// Every mark of a tree, and which a rule has looked at.
#[derive(Debug, Default)]
pub(crate) struct Marks {
    all: Vec<Mark>,
    /// For each file, for each line (0-based), whether it is only a `//` comment.
    comment_lines: Vec<Vec<bool>>,
    used: RefCell<BTreeSet<usize>>,
}

impl Marks {
    pub(crate) fn find(tree: &Tree) -> Marks {
        let mut out = Marks::default();
        let literals = crate::syntax::per_file(tree, |f| literals(&f.text));
        for ((i, file), literals) in tree.files.iter().enumerate().zip(literals) {
            let mut start = 0;
            let mut comment_lines = Vec::new();
            for (n, line) in file.text.split('\n').enumerate() {
                let comment = comment_in(line, start, &literals);
                comment_lines.push(comment.is_some_and(|at| line[..at].trim().is_empty()));
                if let Some(at) = comment {
                    out.all.extend(marks_in(&line[at..]).map(|(offset, rule, reason)| Mark {
                        site: Site { file: i, line: n + 1, column: line[..at + offset].chars().count() + 1 },
                        rule,
                        reason,
                    }));
                }
                start += line.len() + 1;
            }
            out.comment_lines.push(comment_lines);
        }
        out
    }

    /// What a mark for `rule` says of the site on `site`'s line: one on that line, or in the comment lines right above.
    pub(crate) fn at(&self, rule: &str, site: &Site) -> Option<Said> {
        self.at_lines(rule, site.file, &(site.line..=site.line))
    }

    /// What a mark for `rule` says of what begins on `lines` of `file`: one on those lines, the last first, or in the
    /// comment lines right above.
    pub(crate) fn at_lines(&self, rule: &str, file: usize, lines: &RangeInclusive<usize>) -> Option<Said> {
        let comments = self.comment_lines.get(file)?;
        // 1-based lines.
        let above = (1..*lines.start()).rev().take_while(|l| comments.get(l - 1).copied().unwrap_or(false));
        let found = (lines.clone().rev())
            .chain(above)
            .find_map(|line| self.all.iter().position(|m| m.site.file == file && m.site.line == line && m.rule == rule))?;
        self.used.borrow_mut().insert(found);
        let reason = self.all.get(found).is_some_and(|m| m.reason);
        Some(if reason { Said::Silenced } else { Said::NoReason })
    }

    /// The marks no rule looked at, and those that name no rule. One for a rule that isn't among `checked`, those that
    /// came to their end, is neither used nor unused.
    pub(crate) fn unused<'m>(&'m self, checked: &'m [&'static str]) -> impl Iterator<Item = &'m Mark> {
        let used = self.used.borrow().clone();
        let known = |m: &Mark| checked.contains(&m.rule.as_str()) || !RULES.contains(&m.rule.as_str());
        self.all.iter().enumerate().filter(move |(i, m)| !used.contains(i) && known(m)).map(|(_, m)| m)
    }

    /// How many marks silenced something that one of the rules `checked` would have said.
    pub(crate) fn silenced(&self, checked: &[&'static str]) -> usize {
        let counts = |m: &Mark| m.reason && checked.contains(&m.rule.as_str());
        self.used.borrow().iter().filter(|&&i| self.all.get(i).is_some_and(counts)).count()
    }
}

/// What a mark that silences nothing is told.
pub(crate) fn unused_message(m: &Mark) -> String {
    if m.rule == "blocking-in-frame" {
        format!(
            "`{MARK}({})` silences nothing: no `{}` finding is on the line it marks, and no call that waits is in the body of a `fn` it \
             marks; remove it",
            m.rule, m.rule
        )
    } else if RULES.contains(&m.rule.as_str()) {
        format!("`{MARK}({})` silences nothing: no `{}` finding is on the line it marks; remove it", m.rule, m.rule)
    } else {
        format!("`{MARK}({})` names no rule: the rules are {}", m.rule, RULES.join(", "))
    }
}

/// What a finding is told when its mark gives no reason.
pub(crate) fn no_reason(rule: &str) -> String {
    format!("`{MARK}({rule})` needs a reason: `// {MARK}({rule}): why`")
}

/// The byte ranges of the string and character literals of `text`, where `//` is no comment. The text of a doc comment is
/// a literal too: a `///` is left out, being a comment here.
fn literals(text: &str) -> Vec<Range<usize>> {
    let Ok(tokens) = text.parse::<TokenStream>() else { return Vec::new() };
    let mut out = Vec::new();
    let mut todo = vec![tokens];
    while let Some(stream) = todo.pop() {
        for t in stream {
            match t {
                TokenTree::Group(g) => todo.push(g.stream()),
                TokenTree::Literal(l) => {
                    let range = l.span().byte_range();
                    if !text.get(range.clone()).is_some_and(|t| t.starts_with("///")) {
                        out.push(range);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// Where the `//` comment of a line begins, if it has one outside a literal. `start` is the line's first byte in the file.
fn comment_in(line: &str, start: usize, literals: &[Range<usize>]) -> Option<usize> {
    line.match_indices("//").map(|(at, _)| at).find(|&at| !literals.iter().any(|l| l.contains(&(start + at))))
}

/// Each `render-ok(rule)` in a comment, with its offset in it and whether a reason follows. In a `///` only one that
/// begins the line: documentation may speak of marks.
fn marks_in(comment: &str) -> impl Iterator<Item = (usize, String, bool)> + '_ {
    let open = format!("{MARK}(");
    comment.match_indices(MARK).filter_map(move |(at, _)| {
        if comment.strip_prefix("///").is_some_and(|doc| !doc.starts_with('/') && !doc[..at - 3].trim().is_empty()) {
            return None;
        }
        let rest = comment[at..].strip_prefix(&open)?;
        let (rule, after) = rest.split_once(')')?;
        let reason = after.strip_prefix(':').is_some_and(|why| !why.trim().is_empty());
        Some((at, rule.trim().to_string(), reason))
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use rune_a11y_lint::{Names, read_files};

    use super::*;

    fn marks(text: &str) -> Marks {
        Marks::find(&read_files(vec![(PathBuf::from("a.rs"), text.to_string())], &Names::default()).expect("it parses"))
    }

    fn site(line: usize) -> Site {
        Site { file: 0, line, column: 1 }
    }

    #[test]
    fn a_mark_on_the_line_or_right_above_it_silences() {
        let m = marks(concat!(
            "fn a() {\n",
            "    // render-ok(blocking-in-frame): reads 1 KB once\n",
            "    // and more words\n",
            "    go();\n",
            "    go(); // render-ok(pixels-set-in-stream): one frame\n",
            "    // render-ok(live-only-queues-work)\n",
            "\n",
            "    go();\n",
            "}\n",
        ));
        assert_eq!(m.at("blocking-in-frame", &site(4)), Some(Said::Silenced));
        assert_eq!(m.at("pixels-set-in-stream", &site(5)), Some(Said::Silenced));
        assert_eq!(m.at("pixels-set-in-stream", &site(4)), None, "another rule's mark");
        // A blank line stands between: it marks nothing below.
        assert_eq!(m.at("live-only-queues-work", &site(8)), None);
        assert_eq!(m.unused(RULES).map(|m| m.site.line).collect::<Vec<_>>(), [6]);
        assert_eq!(m.silenced(RULES), 2);
    }

    #[test]
    fn a_doc_comment_is_a_comment() {
        let m = marks(concat!(
            "/// render-ok(blocking-in-frame): a trace\n",
            "/// Writes, \"//\" and all.\n",
            "pub fn a() {}\n",
            "/// Silenced by `render-ok(pixels-set-in-stream): why`.\n",
            "fn b() {}\n",
            "/** render-ok(pixels-set-in-stream): no `//` line */\n",
            "fn c() {}\n",
        ));
        assert_eq!(m.at("blocking-in-frame", &site(3)), Some(Said::Silenced));
        assert_eq!(m.at("pixels-set-in-stream", &site(5)), None, "a word about marks is none");
        assert_eq!(m.at("pixels-set-in-stream", &site(7)), None);
        assert_eq!(m.unused(RULES).count(), 0);
    }

    #[test]
    fn a_mark_without_a_reason_or_a_rule_is_said() {
        let m = marks("fn a() {\n    go(); // render-ok(blocking-in-frame):  \n    go(); // render-ok(no-such-rule): why\n}\n");
        assert_eq!(m.at("blocking-in-frame", &site(2)), Some(Said::NoReason));
        let unused: Vec<String> = m.unused(RULES).map(unused_message).collect();
        assert_eq!(unused.len(), 1);
        assert!(unused[0].contains("names no rule"), "{unused:?}");
    }

    #[test]
    fn a_mark_in_a_string_is_no_mark() {
        let m = marks(
            "const A: &str = \"// render-ok(blocking-in-frame): no\";\nconst B: &str = r#\"x\n// render-ok(blocking-in-frame): no\"#;\n",
        );
        assert_eq!(m.unused(RULES).count(), 0);
        let m = marks("const A: &str = \"//\"; // render-ok(blocking-in-frame): a comment after a string\n");
        assert_eq!(m.unused(RULES).map(|m| m.site.column).collect::<Vec<_>>(), [26]);
    }
}
