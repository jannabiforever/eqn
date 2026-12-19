//! Structures of physics on top of `eqn-algebra` and `eqn-clifford`.
//!
//! [`lorentz::MinkowskiSpace`] is the four-dimensional free module with the
//! quadratic form of signature `(+, -, -, -)`. [`dirac::DiracAlgebra`] is the
//! algebra of `4 \times 4` complex matrices with the gamma matrices of the
//! Dirac representation, a Clifford algebra of Minkowski space, and
//! [`spinor::DiracSpinors`] is the module of columns it acts on.
//!
//! [`mechanics`] has classical mechanics over any differential ring of
//! functions: [`mechanics::PhaseSpace`] with the Poisson bracket and
//! Hamilton's equations, and [`mechanics::ConfigurationSpace`] with the
//! Euler-Lagrange equations. [`thermodynamics`] has partial derivatives of
//! state functions at a fixed third one as quotients of Jacobians, and the
//! potentials and response functions of a simple system.
//!
//! **Experimental.** This crate is not published, and its API is not settled.

#![warn(missing_docs)]

/// The Dirac algebra: gamma matrices in the Dirac representation.
pub mod dirac;
/// Minkowski space.
pub mod lorentz;
/// Classical mechanics: Poisson brackets and Lagrangians.
pub mod mechanics;
/// Dirac spinors.
pub mod spinor;
/// Classical thermodynamics: partial derivatives by Jacobians.
pub mod thermodynamics;
