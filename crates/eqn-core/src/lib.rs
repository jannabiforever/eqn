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
//!
//! # Mental model
//!
//! Three layers, each stated in terms of the one below.
//!
//! 1. **Data.** A set is a Rust type, an operation on it is a zero-sized type,
//!    and a law is an empty marker trait implemented for that operation type.
//!    `impl Commutative for Sum {}` is the sentence "Sum is commutative", and
//!    it is the only place the sentence is written.
//! 2. **Syntax.** An expression is a tree of symbols, constants and operations
//!    over a set. Which tree shapes exist is decided by the structure the
//!    expression is written for, so a monoid expression has no subtraction node
//!    and a ring expression does.
//! 3. **Procedures.** A rewriter or solver is generic over the markers it
//!    needs. It is a theorem of the form "for every structure with these laws,
//!    this transformation preserves meaning", and the compiler checks that it
//!    is only applied to a structure that has them.
//!
//! # Why this shape
//!
//! The library exists to make one mistake impossible: using a law that the
//! structure at hand does not have. Commuting two factors in a group, or
//! cancelling a factor in a ring with zero divisors, gives a wrong answer
//! that looks right. Here a law is a trait bound, so such a procedure is
//! not wrong at run time but absent at compile time: it cannot be named for
//! a structure that does not declare the law.
//!
//! Laws are declared, not proven. Rust cannot express associativity of a
//! function, so a marker is a promise and each instance backs it with a
//! test over real elements. That is deliberate: it keeps the types light
//! enough to write ordinary Rust, and it puts the burden of proof in a
//! single, searchable place per structure.
//!
//! Sets are types with a canonical form, not setoids. A quotient is a set
//! whose values are reduced on construction, so `==` is always the
//! equality of the mathematics and never an approximation that a caller has
//! to remember to normalize before using.
//!
//! # Examples
//!
//! Declare an operator and its laws. Everything downstream (identity,
//! inverses, the structure it forms in `eqn-algebra`) is read off these
//! declarations.
//!
//! ```
//! use std::ops::{Add, Neg};
//!
//! use eqn_core::op::{BinaryOperator, Identity, Inverse};
//!
//! #[derive(BinaryOperator)]
//! #[operator(domain = i64, symbol = "+", apply = Add::add, identity = 0, inverse = Neg::neg, inverse_symbol = "-", associative, commutative)]
//! struct Sum;
//!
//! assert_eq!(Sum::apply(2, 3), 5);
//! assert_eq!(Sum::inverse(Sum::apply(2, 3)), -5);
//! ```
//!
//! A procedure states the laws it needs as bounds. This one folds a list
//! with any operator that is associative and has an identity, so the
//! grouping of the fold cannot change the answer. Handing it an operator
//! that does not declare both is a compile error:
//!
//! ```
//! use eqn_core::op::{Associative, BinaryOperator, Identity};
//!
//! fn fold<Op>(items: Vec<Op::Domain>) -> Op::Domain
//! where
//!     Op: BinaryOperator + Associative + Identity,
//! {
//!     items.into_iter().fold(Op::identity(), Op::apply)
//! }
//! # use std::ops::Add;
//! # #[derive(BinaryOperator)]
//! # #[operator(domain = i64, symbol = "+", apply = Add::add, identity = 0, associative)]
//! # struct Sum;
//! assert_eq!(fold::<Sum>(vec![1, 2, 3]), 6);
//! ```
//!
//! ```compile_fail,E0277
//! use eqn_core::op::{Associative, BinaryOperator, Identity};
//!
//! fn fold<Op>(items: Vec<Op::Domain>) -> Op::Domain
//! where
//!     Op: BinaryOperator + Associative + Identity,
//! {
//!     items.into_iter().fold(Op::identity(), Op::apply)
//! }
//!
//! // Subtraction is not associative: no `associative` flag, so no `Associative`.
//! #[derive(BinaryOperator)]
//! #[operator(domain = i64, symbol = "-", apply = |a, b| a - b, identity = 0)]
//! struct Difference;
//!
//! let _ = fold::<Difference>(vec![1, 2, 3]);
//! ```
//!
//! # Where it is used
//!
//! Every other crate is written in these terms. `eqn-algebra` builds monoids
//! through fields from the operator markers and gives each structure its
//! expression type, rewriter and solver. `eqn-poly`, `eqn-analysis` and
//! `eqn-diffgeom` reuse the same [`Expression`](rewriter::Expression),
//! [`Rewriter`](rewriter::Rewriter) and [`Solver`](solver::Solver) traits for
//! polynomials, elementary functions and differential forms, which is why
//! one `x.substituted(..)` or `equation.solve_for(..)` reads the same
//! everywhere.

#![warn(missing_docs)]

// NOTE: to enable proc macro
extern crate self as eqn_core;

/// Evaluating expressions at given values of their symbols.
pub mod evaluate;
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
