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
//!
//! # Mental model
//!
//! Picture a fixed reading machine and a replaceable table. The machine is
//! the same for every expression type; the [`Grammar`] is the table it
//! consults, saying which symbols are operators and how tightly each binds.
//! What comes out is an [`Ast`], text that has been given a shape but not yet
//! a meaning. [`FromAst`] is the second step, and it is where meaning enters:
//! a function from that shape to a typed tree that answers every shape, with a
//! node or with an error.
//!
//! ```text
//!   source text --Grammar::parse--> Ast --FromAst::from_ast--> typed tree
//!   source text <--Grammar::unparse-- Ast <-------ToAst::to_ast---------+
//! ```
//!
//! The arrows back are the same two steps run in reverse, and what they
//! promise is the round trip: text written from a tree reads back as that
//! tree.
//!
//! # Why this shape
//!
//! A library of algebraic structures has no single notation. A group may be
//! written additively or multiplicatively, a lattice has joins and meets, and
//! a semi-ring has no subtraction at all. Each of these is a different
//! operator table over the same reading rules, so the table is data held by
//! the type, never code in the parser, and the parser names no operator.
//!
//! Syntax and meaning are kept apart so that each can fail on its own terms.
//! A grammar can reject text that is not shaped like an expression at all,
//! with a byte offset. A lowering can reject text that is well shaped but has
//! no node in the target type, which is how a structure without inverses
//! comes to have no subtraction syntax: the missing law is a missing node,
//! and the parser reports it instead of rewriting around it.
//!
//! The syntax tree is exhaustive and lowerings are structural. Every shape the
//! parser can produce is a variant of [`Ast`], so a lowering that forgets one
//! does not compile, and a lowering never has to guess what the parser meant.
//! Parentheses are kept for the same reason: associativity and commutativity
//! are laws that belong to rewriters, which declare which of them they use,
//! and a parser that regrouped `a + (b + c)` would be applying a law no
//! one asked it to.
//!
//! Spelling and meaning are separate too. The parser only knows how
//! operators bind; a [`Role`] says what an operator means, and only printers
//! read it. One tree can thus be written as source text for a test and as
//! LaTeX for a reader, from the same grammar.
//!
//! # Examples
//!
//! Precedence and associativity are entries in the table, so the same text
//! has different trees under different tables. Here `*` binds tighter than
//! `+` in one grammar and looser in the other:
//!
//! ```
//! use eqn_parser::{Assoc, Ast, Grammar};
//!
//! let (a, b, c) = (
//!     || Ast::Ident("a".into()),
//!     || Ast::Ident("b".into()),
//!     || Ast::Ident("c".into()),
//! );
//!
//! let usual = Grammar::new()
//!     .infix("+", 1, Assoc::Left)?
//!     .infix("*", 2, Assoc::Left)?;
//! assert_eq!(
//!     usual.parse("a + b * c")?,
//!     Ast::infix("+", a(), Ast::infix("*", b(), c())),
//! );
//!
//! let reversed = Grammar::new()
//!     .infix("+", 2, Assoc::Left)?
//!     .infix("*", 1, Assoc::Left)?;
//! assert_eq!(
//!     reversed.parse("a + b * c")?,
//!     Ast::infix("*", Ast::infix("+", a(), b()), c()),
//! );
//! # Ok::<(), anyhow::Error>(())
//! ```
//!
//! Operators are any symbol that cannot be mistaken for an identifier or a
//! number, and a grammar refuses a table that the parser could not read
//! unambiguously:
//!
//! ```
//! use eqn_parser::{Assoc, Grammar};
//!
//! // A LaTeX command is declared exactly like `+`.
//! let wedge = Grammar::new().infix(r"\wedge", 2, Assoc::Left)?;
//! assert!(wedge.parse(r"a \wedge b \wedge c").is_ok());
//!
//! // A word would lex as an identifier, and a symbol cannot be both infix
//! // and postfix.
//! assert!(Grammar::new().infix("mod", 1, Assoc::Left).is_err());
//! assert!(
//!     Grammar::new()
//!         .infix("!", 1, Assoc::Left)?
//!         .postfix("!", 2)
//!         .is_err()
//! );
//! # Ok::<(), anyhow::Error>(())
//! ```
//!
//! A type is wired in by implementing [`FromAst`] and [`ToAst`] with one
//! grammar. This one is a small sum-and-product language. Lowering flattens a
//! chain with [`Ast::operands`], so `1 + 2 + 3` becomes one n-ary sum, and
//! writing it back is [`ToAst::write_source`], which is how its [`Display`]
//! is made. The [`Role`] on `*` is what lets the writer print it tightly:
//!
//! ```
//! use std::fmt;
//!
//! use eqn_parser::{Assoc, Ast, FromAst, Grammar, ParseError, Role, ToAst};
//!
//! #[derive(Debug, PartialEq)]
//! enum Expr {
//!     Int(u64),
//!     Sym(String),
//!     Sum(Vec<Expr>),
//!     Prod(Vec<Expr>),
//! }
//!
//! impl FromAst for Expr {
//!     fn grammar() -> anyhow::Result<Grammar> {
//!         Grammar::new()
//!             .infix("+", 1, Assoc::Left)?
//!             .infix("*", 2, Assoc::Left)?
//!             .juxtaposition("*")?
//!             .role("+", Role::Sum)?
//!             .role("*", Role::Product { commutative: true })
//!     }
//!
//!     fn from_ast(ast: Ast) -> Result<Self, ParseError> {
//!         let chain = |ast: Ast, op: &'static str| {
//!             ast.operands(|found| (found == op).then_some(false))
//!                 .into_iter()
//!                 .map(|(_, operand)| Expr::from_ast(operand))
//!                 .collect::<Result<Vec<_>, _>>()
//!         };
//!         match ast {
//!             Ast::Number(text) => {
//!                 Ok(Expr::Int(text.parse().map_err(|_| {
//!                     ParseError::new(format!("`{text}` is not a natural number"))
//!                 })?))
//!             }
//!             Ast::Ident(name) => Ok(Expr::Sym(name)),
//!             Ast::Group(inner) => Expr::from_ast(*inner),
//!             Ast::Infix(ref op, ..) if op == "+" => chain(ast, "+").map(Expr::Sum),
//!             Ast::Infix(ref op, ..) if op == "*" => chain(ast, "*").map(Expr::Prod),
//!             other => Err(ParseError::new(format!("no node for `{other}`"))),
//!         }
//!     }
//! }
//!
//! impl ToAst for Expr {
//!     fn notation() -> anyhow::Result<Grammar> {
//!         Self::grammar()
//!     }
//!
//!     fn to_ast(&self) -> Ast {
//!         let chain = |op: &str, items: &[Expr], same: fn(&Expr) -> bool| {
//!             let operand = |item: &Expr| match same(item) {
//!                 true => item.to_ast().grouped(),
//!                 false => item.to_ast(),
//!             };
//!             let mut items = items.iter();
//!             let first = operand(items.next().expect("a chain is not empty"));
//!             items.fold(first, |lhs, item| Ast::infix(op, lhs, operand(item)))
//!         };
//!         match self {
//!             Expr::Int(n) => Ast::Number(n.to_string()),
//!             Expr::Sym(name) => Ast::Ident(name.clone()),
//!             Expr::Sum(items) => chain("+", items, |e| matches!(e, Expr::Sum(_))),
//!             Expr::Prod(items) => chain("*", items, |e| matches!(e, Expr::Prod(_))),
//!         }
//!     }
//! }
//!
//! impl fmt::Display for Expr {
//!     fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
//!         self.write_source(f)
//!     }
//! }
//!
//! // Juxtaposition and a chain both lower to one n-ary node.
//! let parsed = Expr::parse("2 (x + 1) y")?;
//! assert_eq!(
//!     parsed,
//!     Expr::Prod(vec![
//!         Expr::Int(2),
//!         Expr::Sum(vec![Expr::Sym("x".into()), Expr::Int(1)]),
//!         Expr::Sym("y".into()),
//!     ]),
//! );
//!
//! // Written back, it reads as the same tree.
//! assert_eq!(parsed.to_string(), "2*(x + 1)*y");
//! assert_eq!(Expr::parse(&parsed.to_string())?, parsed);
//!
//! // Well shaped text with no node in the type is a lowering error.
//! assert!(Expr::parse("x - 1").is_err());
//! assert!(Expr::parse("x ^ 2").is_err());
//! # Ok::<(), anyhow::Error>(())
//! ```
//!
//! The syntax tree being exhaustive is a property of the types. A lowering
//! that handles only some shapes is refused by the compiler:
//!
//! ```compile_fail,E0004
//! use eqn_parser::Ast;
//!
//! fn lower(ast: Ast) -> Option<String> {
//!     match ast {
//!         Ast::Number(text) => Some(text),
//!         Ast::Ident(name) => Some(name),
//!     }
//! }
//! ```
//!
//! # See also
//!
//! - [`Grammar`]: the operator table, and where precedence, associativity and
//!   juxtaposition are declared.
//! - [`Ast`]: the untyped tree, with the helpers lowerings share.
//! - [`FromAst`] and [`ToAst`]: the two directions a type implements.
//! - [`Role`]: what operators mean, for printers.
//! - [`FromLiteral`]: how a constant is read out of its text.
//! - [`ParseError`]: failures, with their byte offset when the parser knows it.
//!
//! Expression types in `eqn-algebra`, `eqn-poly`, `eqn-analysis` and
//! `eqn-diffgeom` implement [`FromAst`]; the LaTeX printer in `eqn-core` reads
//! [`Role`]s to write the trees they produce.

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
///
/// # Mental model
///
/// A partial function from syntax to values of the type: its domain is
/// exactly the notation the type supports, and everything outside it is a
/// [`ParseError`]. The grammar is part of the instance because the two
/// describe one notation, the shapes the parser may produce and the shapes
/// the lowering answers.
///
/// # Why this shape
///
/// The type owns its notation, so a structure with fewer laws has less
/// syntax: where a type has no node for an operator, the lowering says so
/// instead of the parser deciding for it. Rejecting rather than rewriting
/// keeps parsing from silently using a law the type may not have, such as
/// reading `a - b` in a structure without inverses as something else.
///
/// # Examples
///
/// A lowering answers every shape of [`Ast`], by a node or an error. This one
/// reads sums of integers, and reports the first shape it cannot take:
///
/// ```
/// use eqn_parser::{Assoc, Ast, FromAst, Grammar, ParseError};
///
/// #[derive(Debug)]
/// struct Total(i64);
///
/// impl FromAst for Total {
///     fn grammar() -> anyhow::Result<Grammar> {
///         Grammar::new().infix("+", 1, Assoc::Left)
///     }
///
///     fn from_ast(ast: Ast) -> Result<Self, ParseError> {
///         match ast {
///             Ast::Number(text) => text
///                 .parse()
///                 .map(Total)
///                 .map_err(|_| ParseError::new(format!("`{text}` is not an integer"))),
///             Ast::Group(inner) => Self::from_ast(*inner),
///             Ast::Infix(op, a, b) if op == "+" => {
///                 Ok(Total(Self::from_ast(*a)?.0 + Self::from_ast(*b)?.0))
///             }
///             other => Err(ParseError::new(format!("no node for `{other}`"))),
///         }
///     }
/// }
///
/// assert_eq!(Total::parse("1 + (2 + 3)")?.0, 6);
/// // Rejected by the grammar, with a position: `*` is not declared.
/// assert!(Total::parse("2 * 3").is_err());
/// // Rejected by the lowering, which has no node for a symbol.
/// assert_eq!(
///     Total::parse("x + 1").unwrap_err().to_string(),
///     "no node for `x`"
/// );
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// # See also
///
/// [`Grammar`] for the table it supplies, [`ToAst`] for the way back, and
/// [`FromLiteral`] for reading constants.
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
///
/// # Mental model
///
/// The inverse of [`FromAst`], with the same grammar: it fixes which tree to
/// write, and [`Grammar::unparse`] decides the text. The type never writes
/// parentheses of its own, only [`Ast::Group`] where its own flattening
/// would lose information; the grammar adds the ones precedence requires.
///
/// # Why this shape
///
/// Printing goes through the syntax tree so that the notation is declared
/// once. A type that wrote its own text would have a second spelling of its
/// syntax to keep in step with the parser, whereas here the round trip, text
/// written from a value reads back as that value, holds by construction and is
/// tested for the grammar. The same tree also feeds other notations: a printer
/// reads the grammar's [`Role`]s, so a LaTeX printer needs no knowledge of
/// the type.
///
/// # Examples
///
/// ```
/// use std::fmt;
///
/// use eqn_parser::{Assoc, Ast, Grammar, Role, ToAst};
///
/// struct Difference(String, String);
///
/// impl ToAst for Difference {
///     fn notation() -> anyhow::Result<Grammar> {
///         Grammar::new()
///             .infix("-", 1, Assoc::Left)?
///             .role("-", Role::Difference)
///     }
///
///     fn to_ast(&self) -> Ast {
///         Ast::infix("-", Ast::Ident(self.0.clone()), Ast::Ident(self.1.clone()))
///     }
/// }
///
/// impl fmt::Display for Difference {
///     fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
///         self.write_source(f)
///     }
/// }
///
/// assert_eq!(Difference("a".into(), "b".into()).to_string(), "a - b");
///
/// // The grammar adds parentheses where precedence needs them.
/// let grammar = Difference::notation()?;
/// let right_nested = Ast::infix(
///     "-",
///     Ast::Ident("a".into()),
///     Ast::infix("-", Ast::Ident("b".into()), Ast::Ident("c".into())),
/// );
/// assert_eq!(grammar.unparse(&right_nested), "a - (b - c)");
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// # See also
///
/// [`FromAst`] for the way in, [`Grammar::unparse`] for the text, and
/// [`Role`] for what printers read.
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
///
/// # Mental model
///
/// The parser does not know what a constant is. It keeps the text of a
/// numeral, or of a brace literal, and the element type reads it. A domain
/// therefore chooses its own constants without the parser changing.
///
/// # Examples
///
/// An ordinary [`FromStr`] type reads literals with no extra code, and a
/// failure carries the text and the reason:
///
/// ```
/// use eqn_parser::FromLiteral;
///
/// assert_eq!(i64::from_literal("-3")?, -3);
/// assert_eq!(
///     i64::from_literal("2.5").unwrap_err().to_string(),
///     "invalid constant `2.5`: invalid digit found in string"
/// );
/// # Ok::<(), eqn_parser::ParseError>(())
/// ```
///
/// # See also
///
/// [`Ast::literal`] to recover the text of a numeral, with its sign, from the
/// tree.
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
