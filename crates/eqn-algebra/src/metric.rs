//! Distances: a set with a decision of whether two of its elements are
//! within a given bound of each other.

use std::marker::PhantomData;

use eqn_core::set::Set;

use crate::field::ordered::OrderedField;
use crate::monoid::MonoidElem;
use crate::monoid::ordered::OrderedMonoid;
use crate::ring::RingElem;
use crate::ring::additive::AdditiveMonoid;

/// The values a distance takes.
pub type DistanceValue<D> = MonoidElem<<D as Distance>::Value>;

/// A distance on a set: a decision of whether `d(a, b) <= epsilon`.
///
/// # Mental model
///
/// How far apart two elements are, asked as a yes or no question about a
/// bound, because the answer to "how far" may be a number that cannot be
/// written down (the distance between `1/2` and `0` in the `3`-adic
/// metric is a power of `3`, and the modulus of a Gaussian rational is
/// a square root) while "is it at most `epsilon`" is decidable.
///
/// # Why this shape
///
/// A distance is structure on a set, not a property of it: the same
/// rationals are measured by the absolute value and by a `p`-adic
/// valuation. So the distance is a type of its own that names its domain,
/// the way a [`BinaryOperator`](eqn_core::op::BinaryOperator) names its
/// domain, and a function is a static function of the type. The values
/// are in an ordered commutative monoid, because what a distance is asked
/// to do (compare and add bounds) is all a monoid with an order can do.
///
/// The laws that make a distance a metric are the marker [`Metric`]. They
/// cannot be checked by the compiler, so each instance has a test: every
/// element is within every nonnegative bound of itself, within zero is
/// equality, the question is symmetric, and bounds add along a path.
///
/// # Examples
///
/// ```
/// use eqn_algebra::metric::{Absolute, Distance};
/// use eqn_algebra::number::{Q, QAdd, QMul};
///
/// type Error = Absolute<(QAdd, QMul)>;
///
/// let (a, b) = ("1/3".parse::<Q>().unwrap(), "1/2".parse::<Q>().unwrap());
/// assert!(Error::within(&a, &b, &"1/6".parse().unwrap()));
/// assert!(!Error::within(&a, &b, &"1/7".parse().unwrap()));
/// ```
///
/// # See also
///
/// [`Estimate`](crate::estimate::Estimate) is a region of a set described
/// by a center and a distance bound.
pub trait Distance {
    /// The set whose elements are measured.
    type Domain: Set;

    /// The structure the distances are values of.
    type Value: OrderedMonoid;

    /// Whether `d(a, b) <= epsilon`. The bound `epsilon` is at least the
    /// identity of the values.
    fn within(a: &Self::Domain, b: &Self::Domain, epsilon: &DistanceValue<Self>) -> bool;
}

/// A distance that is a metric: `d(a, b) = 0` exactly when `a = b`, `d` is
/// symmetric, and `d(a, c) <= d(a, b) + d(b, c)`.
pub trait Metric: Distance {}

/// The absolute value of the difference on an ordered field, `|a - b|`.
///
/// This is the usual distance of the rationals, and of the real algebraic
/// numbers, both ordered fields.
#[derive_where::derive_where(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Absolute<F: OrderedField>(PhantomData<F>);

impl<F: OrderedField> Distance for Absolute<F> {
    type Domain = RingElem<F>;
    type Value = AdditiveMonoid<F>;

    fn within(a: &RingElem<F>, b: &RingElem<F>, epsilon: &RingElem<F>) -> bool {
        let difference = F::add(a.clone(), F::negate(b.clone()));
        <Self::Value as OrderedMonoid>::order(&F::absolute(difference), epsilon).is_le()
    }
}

impl<F: OrderedField> Metric for Absolute<F> {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::number::{Q, QAdd, QMul};
    use crate::ring::SemiRing;

    type Rationals = (QAdd, QMul);
    type Error = Absolute<Rationals>;

    fn samples() -> Vec<Q> {
        ["0", "1", "-1", "1/2", "-3/2", "3/7", "-22/7", "100"]
            .into_iter()
            .map(|s| s.parse().unwrap())
            .collect()
    }

    fn bounds() -> Vec<Q> {
        ["0", "1/10", "1/2", "1", "7/3", "50"]
            .into_iter()
            .map(|s| s.parse().unwrap())
            .collect()
    }

    #[test]
    fn every_rational_is_within_every_nonnegative_bound_of_itself() {
        for a in samples() {
            for e in bounds() {
                assert!(Error::within(&a, &a, &e));
            }
        }
    }

    #[test]
    fn two_rationals_within_zero_of_each_other_are_equal() {
        for a in samples() {
            for b in samples() {
                assert_eq!(Error::within(&a, &b, &Rationals::zero()), a == b);
            }
        }
    }

    #[test]
    fn the_absolute_distance_is_symmetric() {
        for a in samples() {
            for b in samples() {
                for e in bounds() {
                    assert_eq!(Error::within(&a, &b, &e), Error::within(&b, &a, &e));
                }
            }
        }
    }

    #[test]
    fn bounds_add_along_a_path_in_the_absolute_distance() {
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    for e1 in bounds() {
                        for e2 in bounds() {
                            if Error::within(&a, &b, &e1) && Error::within(&b, &c, &e2) {
                                assert!(Error::within(
                                    &a,
                                    &c,
                                    &Rationals::add(e1.clone(), e2.clone())
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_larger_bound_admits_every_pair_a_smaller_bound_admits() {
        for a in samples() {
            for b in samples() {
                let admitting: Vec<bool> =
                    bounds().iter().map(|e| Error::within(&a, &b, e)).collect();
                assert!(admitting.windows(2).all(|w| !w[0] || w[1]));
            }
        }
    }

    #[test]
    fn one_third_and_one_half_are_one_sixth_apart() {
        let (a, b): (Q, Q) = ("1/3".parse().unwrap(), "1/2".parse().unwrap());
        assert!(Error::within(&a, &b, &"1/6".parse().unwrap()));
        assert!(!Error::within(&a, &b, &"1/7".parse().unwrap()));
    }
}
