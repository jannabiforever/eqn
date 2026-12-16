//! Sets, binary operations and the laws they declare, and the expression,
//! rewriting and solving vocabulary built on them.
//!
//! A [`Set`](set::Set) is a type whose values are its elements. A
//! [`BinaryOperator`](op::BinaryOperator) on it declares its laws through
//! marker traits such as [`Associative`](op::Associative) and
//! [`Commutative`](op::Commutative); nothing here proves them, and each
//! concrete instance is expected to test them. Quotients of a set by a
//! [`NormalForm`](quotient::NormalForm) are sets again. An
//! [`Expression`](rewriter::Expression) is a tree over a set, a
//! [`Rewriter`](rewriter::Rewriter) transforms it using only the laws its
//! operators declare, and a [`Solver`](solver::Solver) answers an
//! [`Equation`](solver::Equation) under the same premises.
//!
//! The algebraic structures themselves live in `eqn-algebra`.

#![warn(missing_docs)]

// NOTE: to enable proc macro
extern crate self as eqn_core;

/// Maps between sets.
pub mod map;
/// Binary operations and the laws they may declare.
pub mod op;
/// Writing expressions as mathematics: a neutral tree that every
/// expression's syntax tree lowers to, and the printers, such as LaTeX,
/// that write it. Plain text is the grammar's own
/// ([`eqn_parser::Grammar::unparse`]).
pub mod print;
/// Equivalence relations, normal forms and quotient sets.
pub mod quotient;
/// Expression trees and the rewriters that transform them.
pub mod rewriter;
/// Sets, and the sets of numbers.
pub mod set;
/// Equations and the solvers that answer them.
pub mod solver;
/// Symbols standing for elements of a set.
pub mod symbol;

// NOTE: the crate README's examples compile as doctests. So do those of
// `eqn-macros`, whose derives only work through this crate.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;

#[cfg(doctest)]
#[doc = include_str!("../../eqn-macros/README.md")]
pub struct MacrosReadmeDoctests;
