//! Lattices: two idempotent operations, a join and a meet, that absorb
//! each other, with the distributive, bounded and Boolean refinements,
//! and the usual instances on truth values, integers and naturals.

use std::ops::{BitAnd, BitOr, Not};

use eqn_core::op::{
    Absorbs, Associative, BinaryOperator, Commutative, DistributesOver, Idempotent, Identity,
};
use eqn_core::set::{N, Set, Z};
use num_integer::Integer;

/// An element of a lattice.
pub type LatticeElem<L> = <L as Lattice>::Domain;

/// A lattice: a domain with a join `\vee` and a meet `\wedge`, each
/// associative, commutative and idempotent, that absorb each other:
/// `a \vee (a \wedge b) = a` and `a \wedge (a \vee b) = a`. Every law is
/// demanded as a bound, so the operators must declare them to qualify.
pub trait Lattice {
    /// The underlying set.
    type Domain: Set;
    /// The join, the least upper bound.
    type Join: BinaryOperator<Domain = Self::Domain>
        + Associative
        + Commutative
        + Idempotent
        + Absorbs<Self::Meet>;
    /// The meet, the greatest lower bound.
    type Meet: BinaryOperator<Domain = Self::Domain>
        + Associative
        + Commutative
        + Idempotent
        + Absorbs<Self::Join>;

    /// The join `a \vee b`.
    fn join(a: LatticeElem<Self>, b: LatticeElem<Self>) -> LatticeElem<Self> {
        <Self::Join as BinaryOperator>::apply(a, b)
    }

    /// The meet `a \wedge b`.
    fn meet(a: LatticeElem<Self>, b: LatticeElem<Self>) -> LatticeElem<Self> {
        <Self::Meet as BinaryOperator>::apply(a, b)
    }

    /// The order of the lattice: `a \le b` exactly when `a \vee b = b`.
    fn le(a: &LatticeElem<Self>, b: &LatticeElem<Self>) -> bool {
        Self::join(a.clone(), b.clone()) == *b
    }
}

/// A lattice is the pair of its join and its meet.
impl<J, M> Lattice for (J, M)
where
    J: BinaryOperator + Associative + Commutative + Idempotent + Absorbs<M>,
    M: BinaryOperator<Domain = J::Domain> + Associative + Commutative + Idempotent + Absorbs<J>,
{
    type Domain = J::Domain;
    type Join = J;
    type Meet = M;
}

/// A lattice whose join and meet distribute over each other.
/// [`DistributesOver`] declares the two laws.
pub trait DistributiveLattice: Lattice {}

/// Classifies every lattice whose operations declare distributivity as
/// a distributive lattice.
impl<L> DistributiveLattice for L
where
    L: Lattice,
    L::Join: DistributesOver<L::Meet>,
    L::Meet: DistributesOver<L::Join>,
{
}

/// A lattice with a least and a greatest element: the identities of the
/// join and of the meet.
pub trait BoundedLattice: Lattice<Join: Identity, Meet: Identity> {
    /// The least element `\bot`, the identity of the join.
    fn bottom() -> LatticeElem<Self> {
        <Self::Join as Identity>::identity()
    }

    /// The greatest element `\top`, the identity of the meet.
    fn top() -> LatticeElem<Self> {
        <Self::Meet as Identity>::identity()
    }
}

/// Classifies every lattice whose operations have identities as a
/// bounded lattice.
impl<L> BoundedLattice for L
where
    L: Lattice,
    L::Join: Identity,
    L::Meet: Identity,
{
}

/// A bounded lattice with a complement for every element:
/// `a \vee \neg a = \top` and `a \wedge \neg a = \bot`.
pub trait ComplementedLattice: BoundedLattice {
    /// The complement `\neg a`.
    fn complement(a: LatticeElem<Self>) -> LatticeElem<Self>;
}

/// A Boolean algebra: a distributive lattice with complements, which
/// are then unique.
pub trait BooleanAlgebra: DistributiveLattice + ComplementedLattice {}

/// Classifies every distributive lattice with complements as a Boolean
/// algebra.
impl<L> BooleanAlgebra for L where L: DistributiveLattice + ComplementedLattice {}

// ================================================================================
// Truth values
// ================================================================================

/// Disjunction of truth values.
#[derive(BinaryOperator)]
#[operator(domain = bool, symbol = "|", apply = BitOr::bitor, identity = false, associative, commutative, idempotent)]
pub struct Or;

/// Conjunction of truth values.
#[derive(BinaryOperator)]
#[operator(domain = bool, symbol = "&", apply = BitAnd::bitand, identity = true, associative, commutative, idempotent)]
pub struct And;

impl Absorbs<And> for Or {}
impl Absorbs<Or> for And {}
impl DistributesOver<And> for Or {}
impl DistributesOver<Or> for And {}

/// The two truth values form a Boolean algebra under negation.
impl ComplementedLattice for (Or, And) {
    fn complement(a: bool) -> bool {
        a.not()
    }
}

// ================================================================================
// Integers by size
// ================================================================================

/// The larger of two integers.
#[derive(BinaryOperator)]
#[operator(domain = Z, symbol = "max", apply = Ord::max, associative, commutative, idempotent)]
pub struct ZMax;

/// The smaller of two integers.
#[derive(BinaryOperator)]
#[operator(domain = Z, symbol = "min", apply = Ord::min, associative, commutative, idempotent)]
pub struct ZMin;

impl Absorbs<ZMin> for ZMax {}
impl Absorbs<ZMax> for ZMin {}
impl DistributesOver<ZMin> for ZMax {}
impl DistributesOver<ZMax> for ZMin {}

// ================================================================================
// Naturals by divisibility
// ================================================================================

/// The least common multiple of two naturals, with `lcm(a, 0) = 0`.
#[derive(BinaryOperator)]
#[operator(domain = N, symbol = "lcm", apply = |a, b| a.lcm(&b), identity = N::from(1u8), associative, commutative, idempotent)]
pub struct NLcm;

/// The greatest common divisor of two naturals, with `gcd(a, 0) = a`.
#[derive(BinaryOperator)]
#[operator(domain = N, symbol = "gcd", apply = |a, b| a.gcd(&b), identity = N::ZERO, associative, commutative, idempotent)]
pub struct NGcd;

impl Absorbs<NGcd> for NLcm {}
impl Absorbs<NLcm> for NGcd {}
impl DistributesOver<NGcd> for NLcm {}
impl DistributesOver<NLcm> for NGcd {}

#[cfg(test)]
mod tests {
    use super::*;

    type Truth = (Or, And);
    type BySize = (ZMax, ZMin);
    type ByDivisibility = (NLcm, NGcd);

    fn truths() -> Vec<bool> {
        vec![false, true]
    }

    fn integers() -> Vec<Z> {
        [-7, -1, 0, 2, 2, 5, 40].map(Z::from).to_vec()
    }

    fn naturals() -> Vec<N> {
        [0u32, 1, 2, 3, 4, 6, 12, 18, 35].map(N::from).to_vec()
    }

    fn the_lattice_laws_hold<L: Lattice>(samples: &[LatticeElem<L>]) {
        for a in samples {
            assert_eq!(L::join(a.clone(), a.clone()), *a);
            assert_eq!(L::meet(a.clone(), a.clone()), *a);
            for b in samples {
                let (join, meet) = (L::join(a.clone(), b.clone()), L::meet(a.clone(), b.clone()));
                assert_eq!(join, L::join(b.clone(), a.clone()));
                assert_eq!(meet, L::meet(b.clone(), a.clone()));
                assert_eq!(L::join(a.clone(), meet.clone()), *a);
                assert_eq!(L::meet(a.clone(), join.clone()), *a);
                assert_eq!(L::le(a, b), meet == *a);
                for c in samples {
                    assert_eq!(
                        L::join(join.clone(), c.clone()),
                        L::join(a.clone(), L::join(b.clone(), c.clone()))
                    );
                    assert_eq!(
                        L::meet(meet.clone(), c.clone()),
                        L::meet(a.clone(), L::meet(b.clone(), c.clone()))
                    );
                }
            }
        }
    }

    fn join_and_meet_distribute_over_each_other<L: DistributiveLattice>(
        samples: &[LatticeElem<L>],
    ) {
        for a in samples {
            for b in samples {
                for c in samples {
                    assert_eq!(
                        L::join(a.clone(), L::meet(b.clone(), c.clone())),
                        L::meet(L::join(a.clone(), b.clone()), L::join(a.clone(), c.clone()))
                    );
                    assert_eq!(
                        L::meet(a.clone(), L::join(b.clone(), c.clone())),
                        L::join(L::meet(a.clone(), b.clone()), L::meet(a.clone(), c.clone()))
                    );
                }
            }
        }
    }

    fn the_bounds_are_the_least_and_greatest_elements<L: BoundedLattice>(
        samples: &[LatticeElem<L>],
    ) {
        for a in samples {
            assert!(L::le(&L::bottom(), a));
            assert!(L::le(a, &L::top()));
        }
    }

    #[test]
    fn join_and_meet_are_idempotent_commutative_associative_and_absorb_each_other() {
        the_lattice_laws_hold::<Truth>(&truths());
        the_lattice_laws_hold::<BySize>(&integers());
        the_lattice_laws_hold::<ByDivisibility>(&naturals());
    }

    #[test]
    fn the_declared_distributive_lattices_are_distributive() {
        join_and_meet_distribute_over_each_other::<Truth>(&truths());
        join_and_meet_distribute_over_each_other::<BySize>(&integers());
        join_and_meet_distribute_over_each_other::<ByDivisibility>(&naturals());
    }

    #[test]
    fn falsity_and_truth_bound_the_truth_values_and_one_and_zero_bound_divisibility() {
        the_bounds_are_the_least_and_greatest_elements::<Truth>(&truths());
        the_bounds_are_the_least_and_greatest_elements::<ByDivisibility>(&naturals());
        assert_eq!(ByDivisibility::bottom(), N::from(1u8));
        assert_eq!(ByDivisibility::top(), N::ZERO);
    }

    #[test]
    fn a_truth_value_and_its_negation_join_to_truth_and_meet_to_falsity() {
        for a in truths() {
            assert_eq!(Truth::join(a, Truth::complement(a)), Truth::top());
            assert_eq!(Truth::meet(a, Truth::complement(a)), Truth::bottom());
            assert_eq!(Truth::complement(Truth::complement(a)), a);
        }
    }

    #[test]
    fn de_morgan_duality_holds_for_truth_values() {
        fn dual<B: BooleanAlgebra>(a: LatticeElem<B>, b: LatticeElem<B>) -> bool {
            B::complement(B::join(a.clone(), b.clone()))
                == B::meet(B::complement(a), B::complement(b))
        }
        for a in truths() {
            for b in truths() {
                assert!(dual::<Truth>(a, b));
            }
        }
    }

    #[test]
    fn the_natural_order_of_an_idempotent_semi_ring_is_the_order_of_its_addition() {
        use crate::ring::IdempotentSemiRing;

        for a in naturals() {
            for b in naturals() {
                assert_eq!(
                    <ByDivisibility as IdempotentSemiRing>::le(&a, &b),
                    <ByDivisibility as Lattice>::le(&a, &b)
                );
            }
        }
        assert!(<Truth as IdempotentSemiRing>::le(&false, &true));
    }

    #[test]
    fn the_order_of_divisibility_is_divisibility() {
        assert!(ByDivisibility::le(&N::from(3u8), &N::from(12u8)));
        assert!(!ByDivisibility::le(&N::from(4u8), &N::from(6u8)));
        assert!(BySize::le(&Z::from(-1), &Z::from(2)));
    }
}
