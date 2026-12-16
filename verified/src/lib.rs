//! Proofs, checked by [Verus](https://github.com/verus-lang/verus), of laws
//! that `eqn` declares and tests.
//!
//! A law marker of `eqn_core::op` is restated here as a trait with a proof
//! obligation, so an implementation exists only together with a proof of
//! its law. The package is an experiment and no `eqn` crate depends on it.

/// The integers.
pub mod integers;
/// Monoids, expressions over them, and a rewriter proven to preserve the
/// value of the expression it rewrites.
pub mod monoid;
/// Binary operations and the laws they prove.
pub mod op;
/// The prime fields, on machine words.
pub mod prime_field;
/// Normal forms, congruences and the quotients they present.
pub mod quotient;
/// The integers modulo `n`.
pub mod residues;
/// Rings, and what follows from their laws.
pub mod ring;

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;
