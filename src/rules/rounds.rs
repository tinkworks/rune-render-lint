//! Whether a loop comes round again after a call in it: `loop { if let Ok(f) = rx.next() { p.set(1, 1, f); break; } }`
//! waits for one frame and sets it once.
//!
//! It follows the code from the call on, in the order it runs, and asks whether any way through it reaches the next round.
//! A way that can't be told from the source counts as one: a condition may go either way, and a function or a `panic!`
//! that never returns isn't known to leave. What stands under a `#[cfg(..)]` may not be there. One way isn't seen: a
//! `continue`, `break` or `return` in a macro's own definition, since only what the macro is given is read.

use proc_macro2::{TokenStream, TokenTree};
use syn::visit::Visit;
use syn::{Attribute, BinOp, Expr, Lifetime, Stmt};

use crate::syntax::Index;

/// Code that runs in rounds.
#[derive(Clone, Copy)]
pub(super) enum Round<'a> {
    Loop(&'a syn::ExprLoop),
    While(&'a syn::ExprWhile),
    For(&'a syn::ExprForLoop),
    /// The closure of an iterator's `for_each` or `try_for_each`.
    Each(&'a syn::ExprClosure),
}

/// Whether the method runs its closure once for each item, as a loop's body: only an iterator has these.
pub(super) fn is_each(method: &syn::Ident) -> bool {
    method == "for_each" || method == "try_for_each"
}

/// Whether `round`, or a loop in it around the call, may come round again after the method call whose name starts at the
/// byte `call` of `file`.
pub(super) fn comes_again(index: &Index<'_>, file: usize, round: Round<'_>, call: usize) -> bool {
    let mut w = After { index, file, call, seen: false, live: false, again: false, frames: Vec::new() };
    match round {
        Round::Loop(l) => w.visit_expr_loop(l),
        Round::While(l) => w.visit_expr_while(l),
        Round::For(l) => w.visit_expr_for_loop(l),
        Round::Each(c) => w.each(c),
    }
    // A call that wasn't come across can't be said to run once.
    w.again || !w.seen
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    Loop,
    /// A block with a label, which a `break` may leave.
    Block,
    /// A closure or an `async` block: a `return` leaves it, and no more.
    Body,
    /// The closure of a `for_each`: a `return` goes on to the next item.
    Each,
}

struct Frame {
    of: Of,
    label: Option<String>,
    /// Whether a way from the call leaves it early, for what comes after it.
    left: bool,
    /// Whether a way from the call goes on to its next round.
    next: bool,
}

struct After<'i, 'a> {
    index: &'i Index<'a>,
    file: usize,
    call: usize,
    seen: bool,
    /// Whether the code being read may run after the call, in the same round.
    live: bool,
    again: bool,
    frames: Vec<Frame>,
}

impl After<'_, '_> {
    /// Reads `body` as a frame of its own. Afterwards `live` is whether a way from the call left it early.
    fn frame(&mut self, of: Of, label: Option<&syn::Label>, body: impl FnOnce(&mut Self)) {
        let before = self.live;
        self.frames.push(Frame { of, label: label.map(|l| l.name.ident.to_string()), left: false, next: false });
        body(self);
        let end = self.live;
        let Some(frame) = self.frames.pop() else { return };
        match of {
            // One that starts after the call doesn't have the call in it: its rounds are its own.
            Of::Loop => {
                self.again |= !before && (frame.next || end);
                self.live = frame.left;
            }
            // Its last item ends it.
            Of::Each => {
                self.again |= !before && (frame.next || end);
                self.live = before || frame.next || end;
            }
            Of::Block | Of::Body => self.live = frame.left || end,
        }
    }

    fn each(&mut self, c: &syn::ExprClosure) {
        self.frame(Of::Each, None, |w| w.visit_expr(&c.body));
    }

    /// The loop or labeled block that a `break` or `continue` names, or else the loop around it.
    fn target(&mut self, label: Option<&Lifetime>) -> Option<&mut Frame> {
        self.frames.iter_mut().rev().find(|f| match label {
            Some(l) => f.label.as_ref().is_some_and(|name| l.ident == name),
            None => f.of == Of::Loop,
        })
    }

    fn go_on(&mut self, label: Option<&Lifetime>) {
        if self.live
            && let Some(frame) = self.target(label)
        {
            frame.next = true;
        }
    }

    fn leave(&mut self, label: Option<&Lifetime>) {
        if self.live
            && let Some(frame) = self.target(label)
        {
            frame.left = true;
        }
    }

    /// A `return` or a `?`: it leaves the closure or `async` block around it.
    fn leave_body(&mut self) {
        if self.live
            && let Some(frame) = self.frames.iter_mut().rev().find(|f| matches!(f.of, Of::Body | Of::Each))
        {
            // The `Err` that ends a `try_for_each` isn't told from the `Ok` that doesn't.
            if frame.of == Of::Each { frame.next = true } else { frame.left = true }
        }
    }

    /// The arguments of a macro that aren't expressions, such as `select!`'s: each way out written in them may be taken,
    /// or not. One that leaves only a loop in the arguments counts for the loop around the macro too.
    fn unparsed(&mut self, tokens: TokenStream) {
        let mut tokens = tokens.into_iter().peekable();
        while let Some(t) = tokens.next() {
            match t {
                TokenTree::Group(g) => self.unparsed(g.stream()),
                TokenTree::Punct(p) if p.as_char() == '?' => self.leave_body(),
                TokenTree::Ident(i) if i == "return" => self.leave_body(),
                TokenTree::Ident(i) if i == "break" || i == "continue" => {
                    // A label is two tokens: the quote and its name.
                    let quote = tokens.next_if(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == '\''));
                    let label = quote.and_then(|q| match tokens.next() {
                        Some(TokenTree::Ident(ident)) => Some(Lifetime { apostrophe: q.span(), ident }),
                        _ => None,
                    });
                    if i == "break" { self.leave(label.as_ref()) } else { self.go_on(label.as_ref()) }
                }
                TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
}

/// Whether a `cfg` may take out what these stand on. One in a `cfg_attr` counts, whatever it adds.
fn may_be_out(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| a.path().is_ident("cfg") || a.path().is_ident("cfg_attr"))
}

/// The attributes written on `e` itself. `syn` has no function for this.
fn attrs_of(e: &Expr) -> &[Attribute] {
    macro_rules! attrs {
        ($($kind:ident)*) => { match e { $(Expr::$kind(e) => &e.attrs,)* _ => &[] } };
    }
    attrs!(Array Assign Async Await Binary Block Break Call Cast Closure Const Continue Field ForLoop Group If Index Infer
        Let Lit Loop Macro Match MethodCall Paren Path Range RawAddr Reference Repeat Return Struct Try TryBlock Tuple Unary
        Unsafe While Yield)
}

/// The attributes of a statement that is an expression: the parser puts them on what is written first in it, so those of
/// `#[cfg(a)] x = f();` are on `x`.
fn first_attrs(e: &Expr) -> &[Attribute] {
    match e {
        Expr::Assign(a) => first_attrs(&a.left),
        Expr::Binary(b) => first_attrs(&b.left),
        Expr::Cast(c) => first_attrs(&c.expr),
        e => attrs_of(e),
    }
}

impl<'ast> Visit<'ast> for After<'_, '_> {
    /// An item inside a body runs when it is called, and leaves only itself.
    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_stmt(&mut self, s: &'ast Stmt) {
        let before = self.live;
        syn::visit::visit_stmt(self, s);
        let attrs = match s {
            Stmt::Local(l) => &l.attrs,
            Stmt::Expr(e, _) => first_attrs(e),
            // Neither stops what comes after it.
            Stmt::Item(_) | Stmt::Macro(_) => return,
        };
        self.live |= before && may_be_out(attrs);
    }

    fn visit_expr(&mut self, e: &'ast Expr) {
        let before = self.live;
        syn::visit::visit_expr(self, e);
        self.live |= before && may_be_out(attrs_of(e));
    }

    fn visit_field_value(&mut self, f: &'ast syn::FieldValue) {
        let before = self.live;
        syn::visit::visit_field_value(self, f);
        self.live |= before && may_be_out(&f.attrs);
    }

    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        self.visit_expr(&m.receiver);
        for arg in &m.args {
            match arg {
                Expr::Closure(c) if is_each(&m.method) => self.each(c),
                arg => self.visit_expr(arg),
            }
        }
        if m.method.span().byte_range().start == self.call {
            (self.seen, self.live) = (true, true);
        }
    }

    fn visit_expr_break(&mut self, b: &'ast syn::ExprBreak) {
        if let Some(value) = &b.expr {
            self.visit_expr(value);
        }
        self.leave(b.label.as_ref());
        self.live = false;
    }

    fn visit_expr_continue(&mut self, c: &'ast syn::ExprContinue) {
        self.go_on(c.label.as_ref());
        self.live = false;
    }

    fn visit_expr_return(&mut self, r: &'ast syn::ExprReturn) {
        if let Some(value) = &r.expr {
            self.visit_expr(value);
        }
        self.leave_body();
        self.live = false;
    }

    fn visit_expr_try(&mut self, t: &'ast syn::ExprTry) {
        self.visit_expr(&t.expr);
        self.leave_body();
    }

    fn visit_expr_loop(&mut self, l: &'ast syn::ExprLoop) {
        self.frame(Of::Loop, l.label.as_ref(), |w| w.visit_block(&l.body));
    }

    fn visit_expr_while(&mut self, l: &'ast syn::ExprWhile) {
        let mut ended = false;
        self.frame(Of::Loop, l.label.as_ref(), |w| {
            w.visit_expr(&l.cond);
            ended = w.live;
            w.visit_block(&l.body);
        });
        self.live |= ended;
    }

    fn visit_expr_for_loop(&mut self, l: &'ast syn::ExprForLoop) {
        self.visit_expr(&l.expr);
        let ended = self.live;
        self.frame(Of::Loop, l.label.as_ref(), |w| w.visit_block(&l.body));
        self.live |= ended;
    }

    fn visit_expr_block(&mut self, b: &'ast syn::ExprBlock) {
        if b.label.is_some() {
            self.frame(Of::Block, b.label.as_ref(), |w| w.visit_block(&b.block));
        } else {
            self.visit_block(&b.block);
        }
    }

    fn visit_expr_closure(&mut self, c: &'ast syn::ExprClosure) {
        // It may not be called here.
        let before = self.live;
        self.frame(Of::Body, None, |w| w.visit_expr(&c.body));
        self.live |= before;
    }

    fn visit_expr_async(&mut self, a: &'ast syn::ExprAsync) {
        let before = self.live;
        self.frame(Of::Body, None, |w| w.visit_block(&a.block));
        self.live |= before;
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        let Some(init) = &l.init else { return };
        self.visit_expr(&init.expr);
        if let Some((_, diverge)) = &init.diverge {
            let matched = self.live;
            self.visit_expr(diverge);
            self.live = matched;
        }
    }

    fn visit_expr_if(&mut self, i: &'ast syn::ExprIf) {
        self.visit_expr(&i.cond);
        let asked = self.live;
        self.visit_block(&i.then_branch);
        let then = std::mem::replace(&mut self.live, asked);
        if let Some((_, other)) = &i.else_branch {
            self.visit_expr(other);
        }
        self.live |= then;
    }

    fn visit_expr_match(&mut self, m: &'ast syn::ExprMatch) {
        self.visit_expr(&m.expr);
        let (mut asked, mut after) = (self.live, false);
        for a in &m.arms {
            self.live = asked;
            // The pattern has the guard in it, and one that says no goes on to the next arm.
            self.visit_pat(&a.pat);
            asked |= self.live;
            self.visit_expr(&a.body);
            after |= self.live;
        }
        self.live = after;
    }

    fn visit_expr_binary(&mut self, b: &'ast syn::ExprBinary) {
        self.visit_expr(&b.left);
        let left = self.live;
        self.visit_expr(&b.right);
        // The right side may not run.
        if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) {
            self.live |= left;
        }
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(args) = self.index.macro_args(self.file, m) {
            // A macro may leave out what it is given, as `debug_assert!` does.
            let before = self.live;
            args.iter().for_each(|e| self.visit_expr(e));
            self.live |= before;
        } else {
            self.unparsed(m.tokens.clone());
        }
    }
}
