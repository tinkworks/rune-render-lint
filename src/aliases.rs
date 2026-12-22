//! Other names for `El`: `type Ui = El;` and `use rune::El as Ui;`. The reader knows a function returns an element only
//! when its return type is written `El`, so a function that returns `Ui` isn't listed as a view. Each such name is
//! reported, so that this is never silent (tinkworks/rune-a11y-lint#19).

use proc_macro2::{TokenStream, TokenTree};

/// One other name for the element's type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Alias {
    /// 1-based.
    pub(crate) line: usize,
    /// 1-based, in characters.
    pub(crate) column: usize,
    pub(crate) name: String,
}

/// The other names for `element` declared in `text`, a file that parsed.
pub(crate) fn find(text: &str, element: &str) -> Vec<Alias> {
    // A shebang is no token. As a comment of the same length it moves nothing.
    let shebang = text.strip_prefix("#!").filter(|rest| !rest.trim_start().starts_with('[')).map(|rest| format!("//{rest}"));
    let Ok(tokens) = shebang.as_deref().unwrap_or(text).parse::<TokenStream>() else { return Vec::new() };
    let mut out = Vec::new();
    // Without recursion: the reader has already refused code nested too deep for it, not for this.
    let mut todo = vec![tokens];
    while let Some(stream) = todo.pop() {
        let tokens: Vec<TokenTree> = stream.into_iter().collect();
        for (i, token) in tokens.iter().enumerate() {
            match token {
                TokenTree::Group(g) => todo.push(g.stream()),
                TokenTree::Ident(id) if id == "type" => out.extend(type_alias(&tokens[i + 1..], element)),
                TokenTree::Ident(id) if id == element => out.extend(renamed(&tokens[i + 1..])),
                _ => {}
            }
        }
    }
    out.sort_by_key(|a| (a.line, a.column));
    out
}

/// After `type`: `Ui = El;`, `Ui<'a> = rune::El;`.
fn type_alias(after: &[TokenTree], element: &str) -> Option<Alias> {
    let TokenTree::Ident(name) = after.first()? else { return None };
    let mut rest = after.get(1..)?.iter().peekable();
    // Generics: `<` up to its `>`.
    if rest.peek().is_some_and(|t| is_punct(t, '<')) {
        let mut open = 0usize;
        for t in rest.by_ref() {
            open = if is_punct(t, '<') {
                open + 1
            } else if is_punct(t, '>') {
                open.saturating_sub(1)
            } else {
                open
            };
            if open == 0 {
                break;
            }
        }
    }
    if !rest.next().is_some_and(|t| is_punct(t, '=')) {
        return None;
    }
    // A path whose last name is the element's type, then `;`: `::rune::El`.
    let mut last = None;
    for t in rest {
        match t {
            TokenTree::Ident(id) => last = Some(id.to_string()),
            TokenTree::Punct(p) if p.as_char() == ':' => {}
            TokenTree::Punct(p) if p.as_char() == ';' => break,
            _ => return None,
        }
    }
    (last.as_deref() == Some(element)).then(|| alias(name))
}

/// After the element's type in a `use`: `as Ui`.
fn renamed(after: &[TokenTree]) -> Option<Alias> {
    match after {
        [TokenTree::Ident(r#as), TokenTree::Ident(name), ..] if r#as == "as" && name != "_" => Some(alias(name)),
        _ => None,
    }
}

fn alias(name: &proc_macro2::Ident) -> Alias {
    let at = name.span().start();
    Alias { line: at.line, column: at.column + 1, name: name.to_string() }
}

fn is_punct(t: &TokenTree, c: char) -> bool {
    matches!(t, TokenTree::Punct(p) if p.as_char() == c)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(text: &str) -> Vec<String> {
        find(text, "El").iter().map(|a| format!("{}:{} {}", a.line, a.column, a.name)).collect()
    }

    #[test]
    fn every_way_to_rename_the_element_is_found() {
        let text = concat!(
            "use rune::{El as Ui, row};\n",
            "pub type View = El;\n",
            "type Boxed<'a> = ::rune::El;\n",
            "mod inner { use rune::El as Node; }\n",
            "impl X { type Output = El; }\n",
        );
        assert_eq!(names(text), ["1:18 Ui", "2:10 View", "3:6 Boxed", "4:29 Node", "5:15 Output"]);
    }

    #[test]
    fn a_type_that_only_holds_the_element_is_no_other_name() {
        let text = concat!(
            "type A = Option<El>;\ntype B = Vec<El>;\ntype C = Element;\nuse rune::El;\nuse rune::El as _;\n",
            "fn f(x: El) -> El { x }\nconst S: &str = \"type D = El;\";\n// type E = El;\n",
        );
        assert!(names(text).is_empty(), "{:?}", names(text));
    }

    #[test]
    fn a_shebang_moves_nothing() {
        assert_eq!(names("#!/usr/bin/env run\ntype Ui = El;\n"), ["2:6 Ui"]);
    }
}
