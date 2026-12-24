//! Algebraic structures as types, and the rewriters and solvers that use
//! their laws.
//!
//! Each structure is the one below it plus the laws that distinguish it:
//! monoids, groups and abelian groups; semirings, rings, commutative rings,
//! integral domains, GCD, unique factorization and Euclidean domains, and
//! fields; modules and algebras over a ring. The laws are declared by the
//! operations of `eqn-core` and demanded as trait bounds, so a structure is
//! available exactly where its operations declare what it needs.
//!
//! Each structure has an expression type and a rewriter that canonicalizes
//! it using only that structure's laws; quotients by normal subgroups and
//! ideals are structures again. The number systems `N`, `Z`, `Q` and the
//! prime fields `F_p` are concrete instances.
//!
//! # Mental model
//!
//! A structure is a tuple of operation types: a monoid is `(Op,)`, a ring
//! is `(Add, Mul)`. The tuple is zero-sized and is the structure, so
//! `(ZAdd, ZMul)` is "the integers as a ring" and its associated
//! functions are called on that type. Each rung of the ladder adds one
//! requirement over the one below, and a type earns a rung by its
//! operations declaring the laws, never by a separate registration:
//!
//! ```text
//! Monoid -> Group -> AbelianGroup
//!
//! SemiRing -> Ring -> CommutativeRing -> IntegralDomain
//!   IntegralDomain -> GcdDomain -> UniqueFactorizationDomain
//!   IntegralDomain -> EuclideanDomain -> GcdDomain
//!   Field is a EuclideanDomain and a UniqueFactorizationDomain
//!
//! Module -> Algebra
//! ```
//!
//! Around each rung sit an expression type, one rewriter per law set, and
//! where the laws permit it a solver. A rewriter written for some laws
//! applies to every structure that has them, so the ring rewriter also
//! serves a commutative ring, which has more.
//!
//! # Why this shape
//!
//! Structures are inferred, not declared. `(ZAdd,)` is a group because
//! `ZAdd` declares an inverse. Nobody writes `impl Group for ...`, so a
//! structure cannot be claimed without the laws
//! that make it true, and a new operator that declares its laws is
//! recognized by every rewriter and solver at once.
//!
//! Where a hypothesis is about a constant, it is checked when the program
//! compiles: `Fp<4>` does not compile because 4 is not prime. A
//! hypothesis about a value (division by a nonzero element) is a run-time
//! precondition and says so under `# Panics`.
//!
//! # Examples
//!
//! The same expression, three structures, three answers. `x y - y x` is
//! zero only where multiplication commutes, and the rewriter that
//! assumes it is only available there.
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_algebra::ring::rewriter::{CommutativeRingRewriter, RingRewriter};
//! use eqn_core::rewriter::Expression;
//!
//! type Expr = RingExpr<(ZAdd, ZMul)>;
//!
//! let commutator = "x y - y x".parse::<Expr>().unwrap();
//! let zero = "0".parse::<Expr>().unwrap();
//!
//! assert_eq!(commutator.rewritten(&CommutativeRingRewriter::new()), zero);
//! assert_ne!(commutator.rewritten(&RingRewriter::new()), zero);
//! ```
//!
//! The ladder is climbed by inference. The integers are a ring, a
//! commutative ring and a GCD domain without a line saying so:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::domain::GcdDomain;
//! use eqn_algebra::ring::{CommutativeRing, SemiRing};
//! use eqn_core::set::Z;
//!
//! fn needs_commutative_ring<R: CommutativeRing>() {}
//! needs_commutative_ring::<(ZAdd, ZMul)>();
//!
//! assert_eq!(<(ZAdd, ZMul)>::add(Z::from(2), Z::from(3)), Z::from(5));
//! assert_eq!(<(ZAdd, ZMul)>::gcd(Z::from(12), Z::from(18)), Z::from(6));
//! ```
//!
//! and a structure that lacks a law is refused where it is needed:
//!
//! ```compile_fail,E0277
//! use eqn_algebra::number::NMul;
//! use eqn_algebra::group::Group;
//!
//! // Multiplication of natural numbers has no inverse.
//! fn needs_group<G: Group>() {}
//! needs_group::<(NMul,)>();
//! ```
//!
//! # Where it is used
//!
//! `eqn-poly` builds polynomial rings over the commutative rings here and
//! factors over the structures that are unique factorization domains.
//! `eqn-analysis`, `eqn-diffgeom` and `eqn-clifford` depend on this crate
//! for their coefficients, scalars and algebras.

#![warn(missing_docs)]

/// Associative unital algebras over a commutative ring.
pub mod algebra;
/// Derivations, differential rings and differential fields.
pub mod differential;
/// Estimates: regions of a metric space given by a center and a bound.
pub mod estimate;
/// Fields, prime fields and fields of fractions.
pub mod field;
/// Groups, abelian groups, and their quotients, rewriters and solvers.
pub mod group;
/// Closed intervals of an ordered field.
pub mod interval;
pub mod lattice;
pub mod lie;
/// Matrices over a ring and their row operations.
pub mod matrix;
/// Distances on a set.
pub mod metric;
/// Modules over a ring.
pub mod module;
/// Monoids and their rewriters.
pub mod monoid;
/// The number systems `N`, `Z` and `Q` and their operations.
pub mod number;
/// Semirings, rings, their ideals and quotients, and the hierarchy of
/// domains between rings and fields.
pub mod ring;
/// Truncated Laurent series over a commutative ring.
pub mod series;
/// Residuated semirings, the max-plus and min-plus semirings and their
/// linear systems.
pub mod tropical;

/// Splices one level of nesting: items for which `split` yields `Ok(inner)`
/// are replaced by their children, the rest pass through. Allocation-free
/// (an empty `Vec` does not allocate).
pub(crate) trait Flatten<T> {
    fn flatten(self, split: impl Fn(T) -> Result<Vec<T>, T>) -> impl Iterator<Item = T>;
}

impl<T> Flatten<T> for Vec<T> {
    fn flatten(self, split: impl Fn(T) -> Result<Vec<T>, T>) -> impl Iterator<Item = T> {
        self.into_iter().flat_map(move |item| {
            let (inner, leaf) = match split(item) {
                Ok(inner) => (inner, None),
                Err(leaf) => (Vec::new(), Some(leaf)),
            };
            inner.into_iter().chain(leaf)
        })
    }
}

// NOTE: the crate README's examples compile as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;
