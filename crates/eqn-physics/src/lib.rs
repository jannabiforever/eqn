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
//!
//! # Mental model
//!
//! Physics here is algebra with names. Spacetime is a space with a
//! quadratic form, and the gamma matrices are one way to multiply its
//! vectors. A phase space is a ring of functions with a bracket, and a
//! thermodynamic system is a ring of state functions with a choice of
//! independent variables. Each object is an element of a structure of
//! `eqn-algebra` or `eqn-clifford`, and a law of physics is a law of that
//! structure: a slashed momentum squares to the mass shell because the
//! gamma matrices are a Clifford algebra, and energy is conserved because
//! its Poisson bracket with the Hamiltonian is zero in the ring.
//!
//! # Why this shape
//!
//! - Every structure is generic over the scalars, so the same code runs on
//!   exact integers and rationals, which is what makes an identity a checkable
//!   equality instead of a numerical coincidence.
//! - Mechanics and thermodynamics are written over any differential ring of
//!   functions, and do not fix a representation of functions. A polynomial ring
//!   and a field of fractions of one are both accepted, as is any ring that can
//!   differentiate.
//! - The matrices of the Dirac algebra are not special: they are a
//!   [`Clifford`](eqn_clifford::Clifford) algebra of Minkowski space, so a
//!   claim about them is a claim about every representation of the spacetime
//!   algebra.
//!
//! # Examples
//!
//! The square of a four-momentum is the mass shell, so a massive particle
//! has a timelike momentum and a photon a null one:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_core::set::Z;
//! use eqn_physics::lorentz::MinkowskiSpace;
//!
//! type Space = MinkowskiSpace<(ZAdd, ZMul)>;
//!
//! let massive = Space::vector([5, 3, 0, 0].map(Z::from));
//! assert_eq!(Space::square(&massive), Z::from(16)); // m = 4
//!
//! let photon = Space::vector([5, 3, 4, 0].map(Z::from));
//! assert_eq!(Space::square(&photon), Z::from(0));
//! ```
//!
//! The same momentum, slashed, is a matrix that squares to that number,
//! the identity behind `(\not{p} - m)(\not{p} + m) = p^2 - m^2`:
//!
//! ```
//! use eqn_algebra::algebra::Algebra;
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::complex::Complex;
//! use eqn_algebra::ring::{Ring, SemiRing};
//! use eqn_core::set::Z;
//! use eqn_physics::dirac::DiracAlgebra;
//! use eqn_physics::lorentz::MinkowskiSpace;
//!
//! type Integers = (ZAdd, ZMul);
//! type Dirac = DiracAlgebra<Integers>;
//!
//! let p = MinkowskiSpace::<Integers>::vector([5, 3, 0, 0].map(Z::from));
//! let slashed = Dirac::slash_of_real(p);
//! let mass_squared = Dirac::from_scalar(Complex::from_real(Z::from(16)));
//! assert_eq!(Dirac::multiply(slashed.clone(), slashed), mass_squared);
//! ```
//!
//! A conserved quantity is one whose Poisson bracket with the Hamiltonian
//! vanishes:
//!
//! ```
//! use eqn_algebra::number::{Q, QAdd, QMul};
//! use eqn_core::symbol::Symbol;
//! use eqn_physics::mechanics::PhaseSpace;
//! use eqn_poly::{Polynomial, PolynomialRing};
//!
//! type Functions = PolynomialRing<(QAdd, QMul)>;
//!
//! let space = PhaseSpace::<Functions>::new([(Symbol::<Q>::new("q"), Symbol::<Q>::new("p"))]);
//! let energy: Polynomial<(QAdd, QMul)> = "p^2 + 9 * q^2".parse().unwrap();
//! let momentum: Polynomial<(QAdd, QMul)> = "p".parse().unwrap();
//!
//! assert!(space.is_conserved(&energy, &energy));
//! assert!(!space.is_conserved(&momentum, &energy));
//! ```
//!
//! A real vector is not a complex one until it is embedded, since the
//! gamma matrices have entries `\pm i`:
//!
//! ```compile_fail,E0308
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_core::set::Z;
//! use eqn_physics::dirac::DiracAlgebra;
//! use eqn_physics::lorentz::MinkowskiSpace;
//!
//! type Integers = (ZAdd, ZMul);
//!
//! let p = MinkowskiSpace::<Integers>::vector([5, 3, 0, 0].map(Z::from));
//! let _ = DiracAlgebra::<Integers>::slash(p);
//! ```
//!
//! # See also
//!
//! [`color`] for the colour algebra of QCD, [`lorentz`] for spacetime,
//! [`dirac`] and [`spinor`] for the gamma matrices and the columns they act on,
//! [`mechanics`] for phase space and configuration space, and
//! [`thermodynamics`] for state functions.

#![warn(missing_docs)]

pub mod color;
/// The Dirac algebra: gamma matrices in the Dirac representation.
pub mod dirac;
/// Minkowski space.
pub mod lorentz;
pub mod mechanics;
/// Dirac spinors.
pub mod spinor;
pub mod thermodynamics;
