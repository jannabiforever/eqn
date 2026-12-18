//! Structures of relativistic quantum physics on top of `eqn-algebra` and
//! `eqn-clifford`.
//!
//! [`lorentz::MinkowskiSpace`] is the four-dimensional free module with the
//! quadratic form of signature `(+, -, -, -)`. [`dirac::DiracAlgebra`] is the
//! algebra of `4 \times 4` complex matrices with the gamma matrices of the
//! Dirac representation, a Clifford algebra of Minkowski space, and
//! [`spinor::DiracSpinors`] is the module of columns it acts on.
//!
//! **Experimental.** This crate is not published, and its API is not settled.

#![warn(missing_docs)]

/// The Dirac algebra: gamma matrices in the Dirac representation.
pub mod dirac;
/// Minkowski space.
pub mod lorentz;
/// Dirac spinors.
pub mod spinor;
