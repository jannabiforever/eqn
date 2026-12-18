//! Text syntax for expression trees.
//!
//! Parsing is split in two so that the machinery is written once while each
//! expression type keeps full control of its own syntax:
//!
//! 1. [`Grammar::parse`] reads source text into an untyped [`Ast`], driven by
//!    the [`Grammar`]: the table of operator symbols with their fixity,
//!    precedence and associativity. This crate declares no operators of its
//!    own; `+` is an operator only where a grammar says so, and `\oplus` is
//!    declared the same way.
//! 2. [`FromAst`] pairs a grammar with a lowering from [`Ast`] into a concrete
//!    expression tree. Operators reach the lowering by their spelling, and the
//!    lowering decides what each one means and rejects what it has no node for.
//!
//! The way back is [`ToAst`], whose
//! tree [`Grammar::unparse`] writes as source text that parses to the same
//! tree; the grammar's [`Role`]s tell other notations what each operator
//! means.
//!
//! [`FromAst::parse`] runs both stages. Expression types expose it through
//! [`FromStr`], so `"x + 2 * y".parse::<RingExpr<R>>()` is the intended entry
//! point.
//!
//! # Syntax
//!
//! Always available: numeric literals (`3`, `2.5`), literals in braces
//! (`{0, 2}`), identifiers (`x`, `x_1`, `\theta`; a letter or `_` followed
//! by letters, digits or `_`), calls `f(a, b)` and parentheses. An
//! identifier directly followed by `(` is always a call. What a literal
//! means is up to the lowering: the [`Ast`] keeps its text and each
//! expression type reads it through [`FromLiteral`].
//!
//! Declared by the grammar: prefix, infix and postfix operators, and
//! optionally which infix operator juxtaposition (`2 x`, `2(x + 1)`) stands
//! for. Operator symbols may be any text that does not start like an
//! identifier or a number, so `\wedge`, `**` and `\oplus` all work; the lexer
//! matches the longest declared symbol.
//!
//! Parentheses survive as [`Ast::Group`] nodes, so `a + b + c` and
//! `a + (b + c)` lower to different trees: lowering flattens the former into
//! one n-ary sum but never looks through parentheses. The text form is thus
//! a faithful notation for one specific tree, which is what tests need.

#![warn(missing_docs)]

use std::fmt::{self, Display};
use std::str::FromStr;

mod ast;
mod error;
mod grammar;
mod lexer;
mod parser;
mod unparser;

pub use ast::Ast;
pub use error::ParseError;
pub use grammar::{Assoc, Grammar, Role};
use lexer::Token;

/// A grammar together with a lowering of its [`Ast`] into a typed tree.
///
/// Lowerings should be structural: every syntax node maps to one tree node,
/// and syntax the type cannot represent is an error rather than being
/// rewritten into something else.
pub trait FromAst: Sized {
    /// The operators this type's syntax has.
    fn grammar() -> anyhow::Result<Grammar>;

    /// Lowers a syntax tree into this type, rejecting syntax it has no node
    /// for.
    fn from_ast(ast: Ast) -> Result<Self, ParseError>;

    /// Reads `src` with [`grammar`](Self::grammar) and lowers the result.
    fn parse(src: &str) -> anyhow::Result<Self> {
        Ok(Self::from_ast(Self::grammar()?.parse(src)?)?)
    }
}

/// The counterpart of [`FromAst`]: a typed tree written as an [`Ast`] in a
/// grammar, from which [`Grammar::unparse`] gives source text and printers
/// (such as LaTeX) read what each operator means.
///
/// The tree should be the one [`FromAst::from_ast`] lowers back to the same
/// value: every node a syntax node, parenthesized with [`Ast::Group`] where
/// lowering would otherwise flatten it into its parent, and constants
/// written with [`Ast::literal_of`].
pub trait ToAst {
    /// The grammar the tree is written in, with the [`Role`] of every
    /// operator that has one. For a type that also implements [`FromAst`],
    /// its [`grammar`](FromAst::grammar).
    fn notation() -> anyhow::Result<Grammar>;

    /// The value as a syntax tree.
    fn to_ast(&self) -> Ast;

    /// Writes the value's source text: how [`fmt::Display`] is implemented
    /// for expression types.
    fn write_source(&self, out: &mut dyn fmt::Write) -> fmt::Result
    where
        Self: Sized,
    {
        Self::notation()
            .map_err(|_| fmt::Error)?
            .write(&self.to_ast(), out)
    }
}

/// A domain element readable from a literal such as `3`, `-3`, `2.5` or
/// `{0, 2}`.
///
/// Every [`FromStr`] type whose error can be displayed is a literal for
/// free; anything else may implement this directly.
pub trait FromLiteral: Sized {
    /// Reads the element written as `text`.
    fn from_literal(text: &str) -> Result<Self, ParseError>;
}

impl<T> FromLiteral for T
where
    T: FromStr,
    T::Err: Display,
{
    fn from_literal(text: &str) -> Result<Self, ParseError> {
        text.parse()
            .map_err(|e| ParseError::new(format!("invalid constant `{text}`: {e}")))
    }
}

// NOTE: the crate README's examples compile as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;
