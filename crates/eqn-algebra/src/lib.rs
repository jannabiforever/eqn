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

#![warn(missing_docs)]

/// Associative unital algebras over a commutative ring.
pub mod algebra;
/// Derivations, differential rings and differential fields.
pub mod differential;
/// Fields, prime fields and fields of fractions.
pub mod field;
/// Groups, abelian groups, and their quotients, rewriters and solvers.
pub mod group;
/// Lattices, distributive lattices and Boolean algebras.
pub mod lattice;
/// Matrices over a ring and their row operations.
pub mod matrix;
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
