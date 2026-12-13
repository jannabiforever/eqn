use std::ops::{Add, Mul, Neg};

use eqn_core::op::{Associative, BinaryOperator, Commutative};
use eqn_core::set::{N, Z};

use crate::field::fraction::{FracAdd, FracMul};
use crate::ring::domain::{EuclideanDomain, IntegralDomain};

#[derive(Associative, BinaryOperator, Commutative)]
#[operator(domain = N, symbol = "+", apply = Add::add, identity = N::ZERO)]
pub struct NAdd;

#[derive(Associative, BinaryOperator, Commutative)]
#[operator(domain = N, symbol = "*", apply = Mul::mul, identity = N::from(1u8))]
pub struct NMul;

pub type QAdd = FracAdd<(ZAdd, ZMul)>;

pub type QMul = FracMul<(ZAdd, ZMul)>;

#[derive(Associative, BinaryOperator, Commutative)]
#[operator(domain = Z, symbol = "+", apply = Add::add, identity = Z::ZERO, inverse = Neg::neg, inverse_symbol = "-")]
pub struct ZAdd;

#[derive(Associative, BinaryOperator, Commutative)]
#[operator(domain = Z, symbol = "*", apply = Mul::mul, identity = Z::from(1))]
pub struct ZMul;

/// The integers are normalized to be nonnegative.
impl IntegralDomain for (ZAdd, ZMul) {
    fn normal_unit(a: &Z) -> Z {
        if *a < Z::ZERO {
            Z::from(-1)
        } else {
            Z::from(1)
        }
    }
}

/// The integers are Euclidean with the absolute value as their norm, and
/// divide with the quotient rounded toward zero.
impl EuclideanDomain for (ZAdd, ZMul) {
    fn norm(a: &Z) -> N {
        a.magnitude().clone()
    }

    fn div_rem(a: Z, b: &Z) -> (Z, Z) {
        let remainder = &a % b;
        (a / b, remainder)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::op::{Identity, Inverse};

    use super::*;
    use crate::field::fraction::{Fraction, Q};

    /// `a, b, c` drawn from each domain, wide enough to leave the machine
    /// words behind.
    fn naturals() -> [N; 4] {
        [
            N::ZERO,
            N::from(1u8),
            N::from(7u8),
            N::from(2u8).pow(100) + N::from(3u8),
        ]
    }

    fn integers() -> [Z; 5] {
        [
            Z::ZERO,
            Z::from(1),
            Z::from(-7),
            Z::from(2).pow(100),
            -Z::from(3).pow(80),
        ]
    }

    fn rationals() -> [Q; 5] {
        [
            QAdd::identity(),
            QMul::identity(),
            Q::new(Fraction::new(Z::from(-3), Z::from(4))),
            Q::new(Fraction::new(Z::from(1), Z::from(2).pow(100))),
            Q::new(Fraction::new(Z::from(3).pow(80), Z::from(7))),
        ]
    }

    /// Checks associativity, commutativity and the identity law of `Op` on
    /// every triple drawn from `elements`.
    fn assert_commutative_monoid_laws<Op>(elements: &[Op::Domain])
    where
        Op: BinaryOperator + Associative + Commutative + Identity,
    {
        for a in elements {
            assert_eq!(Op::apply(a.clone(), Op::identity()), *a);
            assert_eq!(Op::apply(Op::identity(), a.clone()), *a);

            for b in elements {
                assert_eq!(
                    Op::apply(a.clone(), b.clone()),
                    Op::apply(b.clone(), a.clone())
                );

                for c in elements {
                    assert_eq!(
                        Op::apply(Op::apply(a.clone(), b.clone()), c.clone()),
                        Op::apply(a.clone(), Op::apply(b.clone(), c.clone()))
                    );
                }
            }
        }
    }

    /// Checks that `inverse` undoes `Op` on both sides.
    fn assert_inverse_law<Op: Inverse>(elements: &[Op::Domain]) {
        for a in elements {
            assert_eq!(Op::apply(a.clone(), Op::inverse(a.clone())), Op::identity());
            assert_eq!(Op::apply(Op::inverse(a.clone()), a.clone()), Op::identity());
        }
    }

    #[test]
    fn natural_addition_and_multiplication_are_commutative_monoids() {
        assert_commutative_monoid_laws::<NAdd>(&naturals());
        assert_commutative_monoid_laws::<NMul>(&naturals());
    }

    #[test]
    fn integer_addition_and_multiplication_are_commutative_monoids() {
        assert_commutative_monoid_laws::<ZAdd>(&integers());
        assert_commutative_monoid_laws::<ZMul>(&integers());
    }

    #[test]
    fn rational_addition_and_multiplication_are_commutative_monoids() {
        assert_commutative_monoid_laws::<QAdd>(&rationals());
        assert_commutative_monoid_laws::<QMul>(&rationals());
    }

    #[test]
    fn negation_inverts_addition_and_reciprocal_inverts_multiplication() {
        assert_inverse_law::<ZAdd>(&integers());
        assert_inverse_law::<QAdd>(&rationals());
        assert_inverse_law::<QMul>(&rationals()[1..]);
    }

    #[test]
    fn multiplication_distributes_over_addition() {
        for a in &rationals() {
            for b in &rationals() {
                for c in &rationals() {
                    assert_eq!(
                        QMul::apply(a.clone(), QAdd::apply(b.clone(), c.clone())),
                        QAdd::apply(
                            QMul::apply(a.clone(), b.clone()),
                            QMul::apply(a.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }
}
