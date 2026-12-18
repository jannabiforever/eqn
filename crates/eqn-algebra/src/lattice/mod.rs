//! Lattices: two idempotent operations, a join and a meet, that absorb
//! each other, with the distributive, bounded and Boolean refinements,
//! the expressions over a lattice with their rewriters, and the usual
//! instances on truth values, integers, naturals and power sets.

use std::fmt;
use std::str::FromStr;

use eqn_core::op::{
    Absorbs, Associative, BinaryOperator, Commutative, DistributesOver, Idempotent, Identity,
};
use eqn_core::rewriter::Expression;
use eqn_core::set::{N, Set, Z};
use eqn_core::symbol::Symbol;
use num_integer::Integer;

mod parse;
/// Power sets of finite sets.
pub mod power_set;
mod print;
/// Rewriters that normalize lattice expressions.
pub mod rewriter;
/// Solvers of equations over a Boolean algebra.
pub mod solver;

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
// Expressions
// ================================================================================

/// An expression tree over a lattice: constants, named symbols, joins,
/// meets and complements. The operands of a join or a meet are never
/// empty, since a lattice need not have bounds.
///
/// NOTE: the complement is part of the tree for every lattice, and only
/// the rewriter of a Boolean algebra gives it a meaning; the others keep
/// it as an unknown.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub enum LatticeExpr<L: Lattice> {
    /// An element of the lattice.
    Const(LatticeElem<L>),
    /// A variable.
    Symbol(Symbol<L::Domain>),
    /// The join `a_1 \vee ... \vee a_n`.
    Join(Vec<Self>),
    /// The meet `a_1 \wedge ... \wedge a_n`.
    Meet(Vec<Self>),
    /// The complement `\neg a`.
    Complement(Box<Self>),
}

impl<L: Lattice> LatticeExpr<L> {
    /// The join `self \vee rhs`, as one flat join.
    pub fn join(self, rhs: Self) -> Self {
        let mut operands = match self {
            Self::Join(operands) => operands,
            lhs => vec![lhs],
        };
        match rhs {
            Self::Join(more) => operands.extend(more),
            rhs => operands.push(rhs),
        }
        Self::Join(operands)
    }

    /// The meet `self \wedge rhs`, as one flat meet.
    pub fn meet(self, rhs: Self) -> Self {
        let mut operands = match self {
            Self::Meet(operands) => operands,
            lhs => vec![lhs],
        };
        match rhs {
            Self::Meet(more) => operands.extend(more),
            rhs => operands.push(rhs),
        }
        Self::Meet(operands)
    }

    /// The complement `\neg self`.
    pub fn complement(self) -> Self {
        Self::Complement(Box::new(self))
    }
}

impl<L: Lattice> Expression for LatticeExpr<L> {
    type Domain = L::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &[],
            Self::Join(operands) | Self::Meet(operands) => operands,
            Self::Complement(inner) => std::slice::from_ref(inner),
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &mut [],
            Self::Join(operands) | Self::Meet(operands) => operands,
            Self::Complement(inner) => std::slice::from_mut(inner),
        }
    }

    fn as_symbol(&self) -> Option<&Symbol<Self::Domain>> {
        match self {
            Self::Symbol(s) => Some(s),
            _ => None,
        }
    }
}

impl<D: Set, L: Lattice<Domain = D>> From<Symbol<D>> for LatticeExpr<L> {
    fn from(value: Symbol<D>) -> Self {
        Self::Symbol(value)
    }
}

// ================================================================================
// Truth values
// ================================================================================

/// The two truth values, written `0` for falsity and `1` for truth.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Truth(pub bool);

impl Set for Truth {}

impl fmt::Display for Truth {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if self.0 { "1" } else { "0" })
    }
}

impl FromStr for Truth {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "0" => Ok(Self(false)),
            "1" => Ok(Self(true)),
            other => anyhow::bail!("`{other}` is not a truth value, which is `0` or `1`"),
        }
    }
}

/// Disjunction of truth values.
#[derive(BinaryOperator)]
#[operator(domain = Truth, symbol = "|", apply = |a, b| Truth(a.0 || b.0), identity = Truth(false), associative, commutative, idempotent)]
pub struct Or;

/// Conjunction of truth values.
#[derive(BinaryOperator)]
#[operator(domain = Truth, symbol = "&", apply = |a, b| Truth(a.0 && b.0), identity = Truth(true), associative, commutative, idempotent)]
pub struct And;

impl Absorbs<And> for Or {}
impl Absorbs<Or> for And {}
impl DistributesOver<And> for Or {}
impl DistributesOver<Or> for And {}

/// The two truth values form a Boolean algebra under negation.
impl ComplementedLattice for (Or, And) {
    fn complement(a: Truth) -> Truth {
        Truth(!a.0)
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

    type Truths = (Or, And);
    type BySize = (ZMax, ZMin);
    type ByDivisibility = (NLcm, NGcd);

    fn truths() -> Vec<Truth> {
        vec![Truth(false), Truth(true)]
    }

    fn integers() -> Vec<Z> {
        [-7, -1, 0, 2, 2, 5, 40].map(Z::from).to_vec()
    }

    fn naturals() -> Vec<N> {
        [0u32, 1, 2, 3, 4, 6, 12, 18, 35].map(N::from).to_vec()
    }

    pub(super) fn the_lattice_laws_hold<L: Lattice>(samples: &[LatticeElem<L>]) {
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

    pub(super) fn join_and_meet_distribute_over_each_other<L: DistributiveLattice>(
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

    pub(super) fn the_bounds_are_the_least_and_greatest_elements<L: BoundedLattice>(
        samples: &[LatticeElem<L>],
    ) {
        for a in samples {
            assert!(L::le(&L::bottom(), a));
            assert!(L::le(a, &L::top()));
        }
    }

    #[test]
    fn join_and_meet_are_idempotent_commutative_associative_and_absorb_each_other() {
        the_lattice_laws_hold::<Truths>(&truths());
        the_lattice_laws_hold::<BySize>(&integers());
        the_lattice_laws_hold::<ByDivisibility>(&naturals());
    }

    #[test]
    fn the_declared_distributive_lattices_are_distributive() {
        join_and_meet_distribute_over_each_other::<Truths>(&truths());
        join_and_meet_distribute_over_each_other::<BySize>(&integers());
        join_and_meet_distribute_over_each_other::<ByDivisibility>(&naturals());
    }

    #[test]
    fn falsity_and_truth_bound_the_truth_values_and_one_and_zero_bound_divisibility() {
        the_bounds_are_the_least_and_greatest_elements::<Truths>(&truths());
        the_bounds_are_the_least_and_greatest_elements::<ByDivisibility>(&naturals());
        assert_eq!(ByDivisibility::bottom(), N::from(1u8));
        assert_eq!(ByDivisibility::top(), N::ZERO);
    }

    #[test]
    fn a_truth_value_and_its_negation_join_to_truth_and_meet_to_falsity() {
        for a in truths() {
            assert_eq!(Truths::join(a, Truths::complement(a)), Truths::top());
            assert_eq!(Truths::meet(a, Truths::complement(a)), Truths::bottom());
            assert_eq!(Truths::complement(Truths::complement(a)), a);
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
                assert!(dual::<Truths>(a, b));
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
        assert!(<Truths as IdempotentSemiRing>::le(
            &Truth(false),
            &Truth(true)
        ));
    }

    #[test]
    fn the_order_of_divisibility_is_divisibility() {
        assert!(ByDivisibility::le(&N::from(3u8), &N::from(12u8)));
        assert!(!ByDivisibility::le(&N::from(4u8), &N::from(6u8)));
        assert!(BySize::le(&Z::from(-1), &Z::from(2)));
    }
}
