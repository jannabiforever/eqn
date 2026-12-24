//! Ordered fields: fields whose elements are positive, zero or negative,
//! with the operations respecting the order.

use std::cmp::Ordering;

use eqn_core::set::Z;

use super::Field;
use crate::monoid::ordered::OrderedMonoid;
use crate::number::{Q, QAdd, QMul};
use crate::ring::RingElem;
use crate::ring::additive::AdditiveMonoid;

/// An ordered field: a field with a sign on its elements, such that the
/// sign of `-a` is the opposite of the sign of `a`, a sum of two
/// positive elements is positive, and a product of two positive
/// elements is positive.
///
/// # Mental model
///
/// Numbers on a line: the rationals and the real algebraic numbers. Every
/// element is on one side of zero or at it, and the answer is exact, so
/// `x - x` has sign zero and not "something small". The complex numbers and
/// the finite fields have no such sign, and the compiler refuses them where
/// one is asked for.
///
/// # Why this shape
///
/// The structure is a sign, and the order is derived from it: `a < b` is
/// the sign of `a - b`. A sign is one function that the rest follows from,
/// where an order would be a relation to implement for every pair, and the
/// compatibility laws read as equations on signs. The order is a property
/// of the field's structure, not of its elements, so it is a trait of the
/// structure `(Add, Mul)`.
///
/// The laws cannot be checked by the compiler, so each instance has a test.
///
/// # Examples
///
/// ```
/// use std::cmp::Ordering;
///
/// use eqn_algebra::field::ordered::OrderedField;
/// use eqn_algebra::number::{Q, QAdd, QMul};
///
/// type Rationals = (QAdd, QMul);
///
/// let half = "1/2".parse::<Q>().unwrap();
/// let third = "1/3".parse::<Q>().unwrap();
///
/// assert_eq!(Rationals::sign(&half), Ordering::Greater);
/// assert_eq!(Rationals::order(&third, &half), Ordering::Less);
/// ```
///
/// # See also
///
/// [`Interval`](crate::interval::Interval) is a closed interval of an
/// ordered field.
pub trait OrderedField: Field {
    /// The order of `a` against zero.
    fn sign(a: &RingElem<Self>) -> Ordering;

    /// The order of `a` and `b`, the sign of `a - b`.
    fn order(a: &RingElem<Self>, b: &RingElem<Self>) -> Ordering {
        Self::sign(&Self::add(a.clone(), Self::negate(b.clone())))
    }

    /// The least of `a` and `b`.
    fn least(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self> {
        match Self::order(&a, &b) {
            Ordering::Greater => b,
            _ => a,
        }
    }

    /// The greatest of `a` and `b`.
    fn greatest(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self> {
        match Self::order(&a, &b) {
            Ordering::Less => b,
            _ => a,
        }
    }

    /// The distance of `a` from zero, `a` or `-a` by its sign.
    fn absolute(a: RingElem<Self>) -> RingElem<Self> {
        match Self::sign(&a) {
            Ordering::Less => Self::negate(a),
            _ => a,
        }
    }
}

/// The order of the rationals, by the sign of the numerator of the
/// reduced fraction, whose denominator is positive.
impl OrderedField for (QAdd, QMul) {
    fn sign(a: &Q) -> Ordering {
        a.representative().numerator().cmp(&Z::from(0))
    }
}

/// The order of an ordered field, on the elements of its additive
/// monoid.
impl<F: OrderedField> OrderedMonoid for AdditiveMonoid<F> {
    fn order(a: &RingElem<F>, b: &RingElem<F>) -> Ordering {
        F::order(a, b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monoid::Monoid;
    use crate::ring::{Ring, SemiRing};

    type Rationals = (QAdd, QMul);

    fn samples() -> Vec<Q> {
        [
            "0", "1", "-1", "1/2", "-1/2", "3/7", "-22/7", "100", "-1/1000",
        ]
        .into_iter()
        .map(|s| s.parse().unwrap())
        .collect()
    }

    #[test]
    fn the_sign_of_a_negation_is_the_opposite_sign() {
        for a in samples() {
            assert_eq!(
                Rationals::sign(&Rationals::negate(a.clone())),
                Rationals::sign(&a).reverse()
            );
        }
    }

    #[test]
    fn the_sign_of_zero_is_equal_and_of_no_other_rational_is() {
        for a in samples() {
            assert_eq!(
                Rationals::sign(&a) == Ordering::Equal,
                a == Rationals::zero()
            );
        }
    }

    #[test]
    fn sums_and_products_of_positive_rationals_are_positive() {
        let positive: Vec<Q> = samples()
            .into_iter()
            .filter(|a| Rationals::sign(a).is_gt())
            .collect();
        for a in &positive {
            for b in &positive {
                assert!(Rationals::sign(&Rationals::add(a.clone(), b.clone())).is_gt());
                assert!(Rationals::sign(&Rationals::multiply(a.clone(), b.clone())).is_gt());
            }
        }
    }

    #[test]
    fn the_order_of_rationals_is_total_and_translation_invariant() {
        for a in samples() {
            for b in samples() {
                assert_eq!(Rationals::order(&a, &b), Rationals::order(&b, &a).reverse());
                for c in samples() {
                    assert_eq!(
                        Rationals::order(
                            &Rationals::add(a.clone(), c.clone()),
                            &Rationals::add(b.clone(), c.clone())
                        ),
                        Rationals::order(&a, &b)
                    );
                }
            }
        }
    }

    #[test]
    fn the_order_of_rationals_agrees_with_the_order_of_their_decimal_values() {
        let values = [
            ("1/3", 1.0 / 3.0),
            ("-22/7", -22.0 / 7.0),
            ("1/2", 0.5),
            ("-1/1000", -0.001),
        ];
        for (a, x) in values {
            for (b, y) in values {
                assert_eq!(
                    Rationals::order(&a.parse().unwrap(), &b.parse().unwrap()),
                    x.partial_cmp(&y).unwrap()
                );
            }
        }
    }

    #[test]
    fn multiplying_by_a_positive_rational_preserves_the_order() {
        for a in samples() {
            for b in samples() {
                for c in samples().into_iter().filter(|c| Rationals::sign(c).is_gt()) {
                    assert_eq!(
                        Rationals::order(
                            &Rationals::multiply(a.clone(), c.clone()),
                            &Rationals::multiply(b.clone(), c)
                        ),
                        Rationals::order(&a, &b)
                    );
                }
            }
        }
    }

    #[test]
    fn least_and_greatest_are_the_ends_of_the_order() {
        for a in samples() {
            for b in samples() {
                let least = Rationals::least(a.clone(), b.clone());
                let greatest = Rationals::greatest(a.clone(), b.clone());
                assert!(Rationals::order(&least, &a).is_le());
                assert!(Rationals::order(&least, &b).is_le());
                assert!(Rationals::order(&greatest, &a).is_ge());
                assert!(Rationals::order(&greatest, &b).is_ge());
            }
        }
    }

    #[test]
    fn the_absolute_value_is_nonnegative_and_squares_to_the_same_square() {
        for a in samples() {
            let absolute = Rationals::absolute(a.clone());
            assert!(Rationals::sign(&absolute).is_ge());
            assert_eq!(
                Rationals::multiply(absolute.clone(), absolute),
                Rationals::multiply(a.clone(), a)
            );
        }
    }

    #[test]
    fn the_additive_order_is_translation_invariant_in_the_additive_monoid() {
        type Sum = AdditiveMonoid<Rationals>;
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    assert_eq!(
                        <Sum as OrderedMonoid>::order(
                            &Sum::apply(a.clone(), c.clone()),
                            &Sum::apply(b.clone(), c)
                        ),
                        <Sum as OrderedMonoid>::order(&a, &b)
                    );
                }
            }
        }
    }
}
