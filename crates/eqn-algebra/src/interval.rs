//! Closed intervals of an ordered field.

use std::cmp::Ordering;

use eqn_core::set::Set;

use crate::estimate::Estimate;
use crate::field::ordered::OrderedField;
use crate::metric::Absolute;
use crate::ring::RingElem;

/// A closed interval `[lower, upper]` of an ordered field `F`, with
/// `lower <= upper`.
///
/// # Mental model
///
/// A number that is known to lie between two others. Adding two intervals
/// adds the unknowns' bounds, and multiplying them takes the extremes of
/// the four products, so the result holds every sum or product of a
/// number from each. An interval is a set of elements of `F`, not an
/// element, and its operations are the exact images of the operations of
/// the field: there is no rounding, and no outward widening, because the
/// endpoints are field elements.
///
/// # Why this shape
///
/// Equality is that of the endpoints, so two intervals are equal when they
/// are the same set, which is what [`Set`] asks of a type. The operations
/// are exact, so they keep the laws they have as operations on sets: sum
/// and product are associative and commutative, and the intervals are
/// not a ring, because the product is only subdistributive over the sum.
/// A method that keeps a stronger claim than that, such as a solution
/// being inside, is a claim on top of an interval and not a property of
/// it.
///
/// The ends are demanded as `lower <= upper`, a hypothesis about values,
/// which is a documented panic for [`Interval::new`] and `None` for
/// [`Interval::checked_new`].
///
/// # Examples
///
/// ```
/// use eqn_algebra::interval::Interval;
/// use eqn_algebra::number::{Q, QAdd, QMul};
///
/// type Rationals = (QAdd, QMul);
/// let q = |s: &str| s.parse::<Q>().unwrap();
///
/// let a = Interval::<Rationals>::new(q("-1"), q("2"));
/// let b = Interval::<Rationals>::new(q("3"), q("5"));
///
/// assert_eq!(a.clone().sum(&b), Interval::new(q("2"), q("7")));
/// assert_eq!(a.clone().product(&b), Interval::new(q("-5"), q("10")));
/// assert!(a.contains(&q("0")));
/// assert!(!b.contains_zero());
/// ```
///
/// An interval whose ends are out of order is not an interval:
///
/// ```
/// use eqn_algebra::interval::Interval;
/// use eqn_algebra::number::{Q, QAdd, QMul};
///
/// let (one, two) = ("1".parse::<Q>().unwrap(), "2".parse::<Q>().unwrap());
/// assert!(Interval::<(QAdd, QMul)>::checked_new(two, one).is_none());
/// ```
///
/// # See also
///
/// [`Estimate`] describes an interval as a center and a radius.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct Interval<F: OrderedField> {
    lower: RingElem<F>,
    upper: RingElem<F>,
}

impl<F: OrderedField> Set for Interval<F> {}

impl<F: OrderedField> Interval<F> {
    /// The interval `[lower, upper]`, or `None` if `upper < lower`.
    pub fn checked_new(lower: RingElem<F>, upper: RingElem<F>) -> Option<Self> {
        F::order(&lower, &upper)
            .is_le()
            .then_some(Self { lower, upper })
    }

    /// The interval `[lower, upper]`.
    ///
    /// # Panics
    ///
    /// Panics if `upper < lower`.
    pub fn new(lower: RingElem<F>, upper: RingElem<F>) -> Self {
        Self::checked_new(lower, upper).expect("the lower end of an interval is at most its upper")
    }

    /// The interval `[a, a]` that holds only `a`.
    pub fn point(a: RingElem<F>) -> Self {
        Self {
            lower: a.clone(),
            upper: a,
        }
    }

    /// The lower end.
    pub fn lower(&self) -> &RingElem<F> {
        &self.lower
    }

    /// The upper end.
    pub fn upper(&self) -> &RingElem<F> {
        &self.upper
    }

    /// The pair of ends.
    pub fn into_ends(self) -> (RingElem<F>, RingElem<F>) {
        (self.lower, self.upper)
    }

    /// Whether the interval holds one element.
    pub fn is_point(&self) -> bool {
        self.lower == self.upper
    }

    /// `upper - lower`.
    pub fn width(&self) -> RingElem<F> {
        F::add(self.upper.clone(), F::negate(self.lower.clone()))
    }

    /// `(lower + upper) / 2`.
    pub fn midpoint(&self) -> RingElem<F> {
        F::multiply(
            F::add(self.lower.clone(), self.upper.clone()),
            F::invert(F::from_usize(2)),
        )
    }

    /// Whether `a` lies in the interval.
    pub fn contains(&self, a: &RingElem<F>) -> bool {
        F::order(&self.lower, a).is_le() && F::order(a, &self.upper).is_le()
    }

    /// Whether `0` lies in the interval.
    pub fn contains_zero(&self) -> bool {
        self.contains(&F::zero())
    }

    /// The side of zero on which the whole interval lies, or `None` if it
    /// holds zero.
    pub fn definite_sign(&self) -> Option<Ordering> {
        match (F::sign(&self.lower), F::sign(&self.upper)) {
            (Ordering::Greater, _) => Some(Ordering::Greater),
            (_, Ordering::Less) => Some(Ordering::Less),
            _ => None,
        }
    }

    /// Whether the two intervals have an element in common.
    pub fn meets(&self, other: &Self) -> bool {
        F::order(&self.lower, &other.upper).is_le() && F::order(&other.lower, &self.upper).is_le()
    }

    /// The elements in both intervals, or `None` if there are none.
    pub fn intersection(&self, other: &Self) -> Option<Self> {
        Self::checked_new(
            F::greatest(self.lower.clone(), other.lower.clone()),
            F::least(self.upper.clone(), other.upper.clone()),
        )
    }

    /// The least interval that holds both.
    pub fn hull(&self, other: &Self) -> Self {
        Self {
            lower: F::least(self.lower.clone(), other.lower.clone()),
            upper: F::greatest(self.upper.clone(), other.upper.clone()),
        }
    }

    /// The two halves `[lower, m]` and `[m, upper]` at the midpoint `m`.
    pub fn bisected(&self) -> (Self, Self) {
        let middle = self.midpoint();
        (
            Self {
                lower: self.lower.clone(),
                upper: middle.clone(),
            },
            Self {
                lower: middle,
                upper: self.upper.clone(),
            },
        )
    }

    /// `{a + b}` for `a` in `self` and `b` in `other`.
    pub fn sum(self, other: &Self) -> Self {
        Self {
            lower: F::add(self.lower, other.lower.clone()),
            upper: F::add(self.upper, other.upper.clone()),
        }
    }

    /// `{-a}` for `a` in `self`.
    pub fn negative(self) -> Self {
        Self {
            lower: F::negate(self.upper),
            upper: F::negate(self.lower),
        }
    }

    /// `{a b}` for `a` in `self` and `b` in `other`.
    pub fn product(self, other: &Self) -> Self {
        let corners = [
            F::multiply(self.lower.clone(), other.lower.clone()),
            F::multiply(self.lower.clone(), other.upper.clone()),
            F::multiply(self.upper.clone(), other.lower.clone()),
            F::multiply(self.upper, other.upper.clone()),
        ];
        let (first, rest) = corners.split_first().expect("four corners");
        let (lower, upper) = rest
            .iter()
            .fold((first.clone(), first.clone()), |(l, u), c| {
                (F::least(l, c.clone()), F::greatest(u, c.clone()))
            });
        Self { lower, upper }
    }
}

/// An interval is a center and a radius, and an element is within the
/// radius of the center exactly when it is in the interval.
impl<F: OrderedField> Estimate for Interval<F> {
    type Metric = Absolute<F>;

    fn center(&self) -> RingElem<F> {
        self.midpoint()
    }

    fn epsilon(&self) -> RingElem<F> {
        F::multiply(self.width(), F::invert(F::from_usize(2)))
    }

    fn contains(&self, point: &RingElem<F>) -> bool {
        Interval::contains(self, point)
    }

    fn into_exact(self) -> Result<RingElem<F>, Self> {
        match self.is_point() {
            true => Ok(self.lower),
            false => Err(self),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::metric::Distance;
    use crate::number::{Q, QAdd, QMul};
    use crate::ring::{Ring, SemiRing};

    type Rationals = (QAdd, QMul);
    type I = Interval<Rationals>;

    fn q(s: &str) -> Q {
        s.parse().unwrap()
    }

    fn samples() -> Vec<I> {
        [
            ("0", "0"),
            ("-1", "2"),
            ("3", "5"),
            ("-7/2", "-1/3"),
            ("1/2", "1/2"),
            ("-4", "4"),
        ]
        .into_iter()
        .map(|(l, u)| I::new(q(l), q(u)))
        .collect()
    }

    fn elements(i: &I) -> Vec<Q> {
        let (l, u) = (i.lower().clone(), i.upper().clone());
        vec![
            l.clone(),
            i.midpoint(),
            u.clone(),
            Rationals::multiply(l, q("2/3")).clone(),
        ]
        .into_iter()
        .filter(|a| i.contains(a))
        .collect()
    }

    #[test]
    fn an_interval_with_ends_out_of_order_is_refused() {
        assert!(I::checked_new(q("1"), q("0")).is_none());
        assert!(I::checked_new(q("0"), q("0")).is_some());
    }

    #[test]
    fn the_sum_of_intervals_holds_every_sum_of_their_elements() {
        for a in samples() {
            for b in samples() {
                let sum = a.clone().sum(&b);
                for x in elements(&a) {
                    for y in elements(&b) {
                        assert!(sum.contains(&Rationals::add(x.clone(), y)));
                    }
                }
            }
        }
    }

    #[test]
    fn the_product_of_intervals_holds_every_product_of_their_elements() {
        for a in samples() {
            for b in samples() {
                let product = a.clone().product(&b);
                for x in elements(&a) {
                    for y in elements(&b) {
                        assert!(product.contains(&Rationals::multiply(x.clone(), y)));
                    }
                }
            }
        }
    }

    #[test]
    fn the_product_of_intervals_is_exactly_the_hull_of_the_four_corner_products() {
        let product = I::new(q("-1"), q("2")).product(&I::new(q("-3"), q("5")));
        assert_eq!(product, I::new(q("-6"), q("10")));
    }

    #[test]
    fn sum_and_product_of_intervals_are_associative_and_commutative() {
        for a in samples() {
            for b in samples() {
                assert_eq!(a.clone().sum(&b), b.clone().sum(&a));
                assert_eq!(a.clone().product(&b), b.clone().product(&a));
                for c in samples() {
                    assert_eq!(a.clone().sum(&b).sum(&c), a.clone().sum(&b.clone().sum(&c)));
                    assert_eq!(
                        a.clone().product(&b).product(&c),
                        a.clone().product(&b.clone().product(&c))
                    );
                }
            }
        }
    }

    #[test]
    fn the_product_of_intervals_is_only_subdistributive_over_the_sum() {
        let a = I::new(q("-1"), q("1"));
        let (b, c) = (I::new(q("1"), q("1")), I::new(q("-1"), q("-1")));
        let joined = a.clone().product(&b.clone().sum(&c));
        let separate = a.clone().product(&b).sum(&a.product(&c));
        assert_eq!(joined, I::point(q("0")));
        assert_ne!(joined, separate);
        assert_eq!(separate, I::new(q("-2"), q("2")));
    }

    #[test]
    fn the_negative_of_an_interval_holds_exactly_the_negatives() {
        for a in samples() {
            let negative = a.clone().negative();
            assert_eq!(negative.clone().negative(), a);
            for x in elements(&a) {
                assert!(negative.contains(&Rationals::negate(x)));
            }
        }
    }

    #[test]
    fn the_intersection_holds_exactly_the_elements_of_both() {
        for a in samples() {
            for b in samples() {
                let intersection = a.intersection(&b);
                assert_eq!(intersection.is_some(), a.meets(&b));
                for x in elements(&a).into_iter().chain(elements(&b)) {
                    assert_eq!(
                        intersection.as_ref().is_some_and(|i| i.contains(&x)),
                        a.contains(&x) && b.contains(&x)
                    );
                }
            }
        }
    }

    #[test]
    fn the_hull_holds_both_intervals() {
        for a in samples() {
            for b in samples() {
                let hull = a.hull(&b);
                for x in elements(&a).into_iter().chain(elements(&b)) {
                    assert!(hull.contains(&x));
                }
            }
        }
    }

    #[test]
    fn the_halves_of_an_interval_cover_it_and_meet_at_the_midpoint() {
        for a in samples() {
            let (left, right) = a.bisected();
            assert_eq!(left.hull(&right), a);
            assert_eq!(left.upper(), right.lower());
            assert_eq!(left.upper(), &a.midpoint());
        }
    }

    #[test]
    fn a_definite_sign_exists_exactly_when_zero_is_outside() {
        for a in samples() {
            assert_eq!(a.definite_sign().is_none(), a.contains_zero());
        }
    }

    #[test]
    fn the_center_and_radius_of_an_interval_describe_it_exactly() {
        for a in samples() {
            let two = Rationals::from_usize(2);
            assert_eq!(Rationals::multiply(a.epsilon(), two), a.width());
            assert!(Estimate::contains(&a, &a.center()));
        }
    }

    #[test]
    fn a_point_of_an_interval_is_within_its_radius_of_its_center() {
        for a in samples() {
            for x in elements(&a) {
                assert!(Absolute::<Rationals>::within(&a.center(), &x, &a.epsilon()));
            }
        }
    }

    #[test]
    fn a_point_outside_an_interval_is_beyond_its_radius_of_its_center() {
        for a in samples() {
            for x in [q("-100"), q("100"), q("7/3"), q("-5")] {
                assert_eq!(
                    Estimate::contains(&a, &x),
                    Absolute::<Rationals>::within(&a.center(), &x, &a.epsilon())
                );
            }
        }
    }

    #[test]
    fn an_interval_is_exact_exactly_when_it_is_a_point() {
        for a in samples() {
            assert_eq!(a.is_exact(), a.is_point());
            match a.clone().into_exact() {
                Ok(center) => assert_eq!(I::point(center), a),
                Err(back) => assert_eq!(back, a),
            }
        }
    }
}
