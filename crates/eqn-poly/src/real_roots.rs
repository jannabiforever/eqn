//! The real roots of a polynomial over the rationals, counted and isolated
//! by Sturm sequences, without naming them.
//!
//! # Mental model
//!
//! A polynomial has finitely many real roots, and where they are can be
//! told by counting, never by solving. A Sturm sequence is the remainder
//! sequence of Euclid's algorithm run on a polynomial and its derivative,
//! with the signs of the remainders flipped; the number of sign changes
//! along the sequence at a point drops by one each time the point passes a
//! root. Two evaluations then say how many roots lie between two points, and
//! halving an interval until each part holds one root separates them.
//!
//! # Why this shape
//!
//! Every answer here is exact: a count is an integer and an interval has
//! rational ends that are never roots, so an interval that holds one root
//! holds exactly one. The routines work on the square-free part of the
//! polynomial, so repeated roots are counted once, and the roots are those
//! of the polynomial and not of a multiple of it. Nothing is rounded, so what
//! is certified stays certified when an interval is narrowed.
//!
//! [`crate::real_algebraic`] names a root by its minimal polynomial and its
//! place among the isolating intervals found here, which is why the two
//! share one implementation.
//!
//! # Examples
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::univariate::Univariate;
//!
//! let f = "(x - 1)^2 (x + 2) (x^2 + 1)"
//!     .parse::<Polynomial<(QAdd, QMul)>>()
//!     .unwrap();
//! let f = Univariate::try_from(f).unwrap();
//!
//! // `x = 1` is a double root and is counted once, and `x^2 + 1` has no real root.
//! assert_eq!(f.real_root_count(), 2);
//! let intervals = f.isolating_intervals();
//! assert_eq!(intervals.len(), 2);
//! assert!(intervals.iter().all(|i| f.real_root_count_in(i) == 1));
//! ```
//!
//! # See also
//!
//! [`crate::real_algebraic::RealAlgebraic`] holds a root exactly, and
//! [`eqn_algebra::interval::Interval`] is what an isolating interval is.

use std::cmp::Ordering;

use eqn_algebra::field::Field;
use eqn_algebra::field::ordered::OrderedField;
use eqn_algebra::interval::Interval;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::{Ring, SemiRing};

use crate::univariate::Univariate;

type Rationals = (QAdd, QMul);

impl Univariate<Rationals> {
    /// A bound `B` with `|z| < B` for every complex root `z`, as
    /// `1 + \sum_i |c_i / c_n|` over the lower coefficients, or `None` for
    /// the zero polynomial.
    pub fn checked_root_bound(&self) -> Option<Q> {
        let (leading, lower) = self.coefficients().split_last()?;
        let inverse = Rationals::invert(leading.clone());
        Some(lower.iter().fold(Rationals::one(), |bound, c| {
            Rationals::add(
                bound,
                Rationals::absolute(Rationals::multiply(c.clone(), inverse.clone())),
            )
        }))
    }

    /// A bound `B` with `|z| < B` for every complex root `z`, as
    /// `1 + \sum_i |c_i / c_n|` over the lower coefficients.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero. [`Self::checked_root_bound`] returns `None`
    /// instead.
    pub fn root_bound(&self) -> Q {
        self.checked_root_bound()
            .expect("the zero polynomial has every number as a root")
    }

    /// The number of distinct real roots, or `None` for the zero
    /// polynomial.
    pub fn checked_real_root_count(&self) -> Option<usize> {
        let bound = self.checked_root_bound()?;
        let square_free = self.square_free_part();
        let sequence = square_free.sturm_sequence();
        Some(
            Self::variations(&sequence, &Rationals::negate(bound.clone()))
                - Self::variations(&sequence, &bound),
        )
    }

    /// The number of distinct real roots.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero. [`Self::checked_real_root_count`] returns
    /// `None` instead.
    pub fn real_root_count(&self) -> usize {
        self.checked_real_root_count()
            .expect("the zero polynomial has every number as a root")
    }

    /// The number of distinct real roots in the closed interval `region`,
    /// or `None` for the zero polynomial.
    pub fn checked_real_root_count_in(&self, region: &Interval<Rationals>) -> Option<usize> {
        self.checked_root_bound()?;
        let square_free = self.square_free_part();
        let sequence = square_free.sturm_sequence();
        // NOTE: the sign changes at a root are those just above it, so the
        // difference counts the roots in the half-open interval
        // `(lower, upper]`, and a root at `lower` is added by hand.
        let half_open = Self::variations(&sequence, region.lower())
            - Self::variations(&sequence, region.upper());
        let at_lower = square_free.eval(region.lower().clone()) == Rationals::zero();
        Some(half_open + usize::from(at_lower))
    }

    /// The number of distinct real roots in the closed interval `region`.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero. [`Self::checked_real_root_count_in`]
    /// returns `None` instead.
    pub fn real_root_count_in(&self, region: &Interval<Rationals>) -> usize {
        self.checked_real_root_count_in(region)
            .expect("the zero polynomial has every number as a root")
    }

    /// Closed intervals in increasing order, each holding exactly one
    /// distinct real root and none having a root as an end, so that every
    /// real root lies in exactly one. Neighbors may share an end; or `None`
    /// for the zero polynomial.
    pub fn checked_isolating_intervals(&self) -> Option<Vec<Interval<Rationals>>> {
        self.checked_root_bound()?;
        Some(self.square_free_part().isolating_intervals_of_square_free())
    }

    /// Closed intervals in increasing order, each holding exactly one
    /// distinct real root and none having a root as an end, so that every
    /// real root lies in exactly one. Neighbors may share an end.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero. [`Self::checked_isolating_intervals`]
    /// returns `None` instead.
    pub fn isolating_intervals(&self) -> Vec<Interval<Rationals>> {
        self.checked_isolating_intervals()
            .expect("the zero polynomial has every number as a root")
    }

    /// The root that `isolating` holds, in a part of it no wider than
    /// `width`, which is positive; or `None` if `isolating` is not an
    /// interval of the kind that [`Self::isolating_intervals`] returns for
    /// `self`, with the ends of opposite sign.
    ///
    /// The result is a point if a bisection lands on the root.
    pub fn checked_narrowed(
        &self,
        isolating: Interval<Rationals>,
        width: &Q,
    ) -> Option<Interval<Rationals>> {
        self.checked_root_bound()?;
        let square_free = self.square_free_part();
        let sign_at = |a: &Q| Rationals::sign(&square_free.eval(a.clone()));
        let (lower, upper) = (sign_at(isolating.lower()), sign_at(isolating.upper()));
        if lower.is_eq() || upper.is_eq() || lower == upper {
            return None;
        }
        let mut region = isolating;
        while Rationals::order(&region.width(), width).is_gt() && !region.is_point() {
            let middle = square_free.split_point(region.lower(), region.upper());
            region = match sign_at(&middle) {
                Ordering::Equal => Interval::point(middle),
                sign if sign == lower => Interval::new(middle, region.upper().clone()),
                _ => Interval::new(region.lower().clone(), middle),
            };
        }
        Some(region)
    }

    /// The root that `isolating` holds, in a part of it no wider than
    /// `width`, which is positive.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero, or if `isolating` is not an interval of the
    /// kind that [`Self::isolating_intervals`] returns for `self`.
    /// [`Self::checked_narrowed`] returns `None` instead.
    pub fn narrowed(&self, isolating: Interval<Rationals>, width: &Q) -> Interval<Rationals> {
        self.checked_narrowed(isolating, width)
            .expect("the interval isolates a root of the polynomial")
    }

    /// The isolating intervals of the nonzero square-free `self`.
    pub(crate) fn isolating_intervals_of_square_free(&self) -> Vec<Interval<Rationals>> {
        let bound = self.root_bound();
        let sequence = self.sturm_sequence();
        let lower = Rationals::negate(bound.clone());
        let below = Self::variations(&sequence, &lower);
        let above = Self::variations(&sequence, &bound);
        let mut found = Vec::new();
        self.isolate(&sequence, (lower, below), (bound, above), &mut found);
        found
    }

    /// The polynomial divided by the gcd with its derivative: the same real
    /// roots, each simple.
    pub(crate) fn square_free_part(&self) -> Self {
        let (gcd, ..) = self.clone().extended_gcd(self.clone().derive());
        self.clone().div_rem(&gcd).0
    }

    /// The Sturm sequence of the square-free `self`: `self`, its
    /// derivative, and then the negated remainders.
    pub(crate) fn sturm_sequence(&self) -> Vec<Self> {
        let mut sequence = vec![self.clone(), self.clone().derive()];
        while !sequence[sequence.len() - 1].is_zero() {
            let [.., previous, last] = sequence.as_slice() else {
                unreachable!("the sequence starts with two members");
            };
            let next = -(previous.clone() % last);
            sequence.push(next);
        }
        sequence.pop();
        sequence
    }

    /// The number of sign changes of the sequence at `point`, zeros left
    /// out.
    pub(crate) fn variations(sequence: &[Self], point: &Q) -> usize {
        let signs: Vec<Ordering> = sequence
            .iter()
            .map(|f| Rationals::sign(&f.eval(point.clone())))
            .filter(|sign| sign.is_ne())
            .collect();
        signs.windows(2).filter(|pair| pair[0] != pair[1]).count()
    }

    /// A point strictly between `lower` and `upper` that is not a root of
    /// `self`.
    fn split_point(&self, lower: &Q, upper: &Q) -> Q {
        let mut point = Interval::<Rationals>::new(lower.clone(), upper.clone()).midpoint();
        while self.eval(point.clone()) == Rationals::zero() {
            point = Interval::<Rationals>::new(point, upper.clone()).midpoint();
        }
        point
    }

    /// Isolating intervals of the real roots of the square-free `self`
    /// in `(lower, upper]`, in increasing order, whose ends are not roots.
    /// The counts are the variations of its Sturm `sequence` at the ends.
    pub(crate) fn isolate(
        &self,
        sequence: &[Self],
        (lower, below): (Q, usize),
        (upper, above): (Q, usize),
        found: &mut Vec<Interval<Rationals>>,
    ) {
        match below - above {
            0 => {}
            1 => found.push(Interval::new(lower, upper)),
            _ => {
                let middle = self.split_point(&lower, &upper);
                let between = Self::variations(sequence, &middle);
                self.isolate(sequence, (lower, below), (middle.clone(), between), found);
                self.isolate(sequence, (middle, between), (upper, above), found);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Polynomial;

    fn poly(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn q(src: &str) -> Q {
        src.parse().unwrap()
    }

    fn samples() -> Vec<Univariate<Rationals>> {
        [
            "x^2 - 2",
            "x^3 - x",
            "(x - 1)^2 (x + 2)",
            "(x - 1)^3 (x^2 + 1)",
            "x^5 - 5 x^3 + 4 x",
            "x^4 + 1",
            "2 x - 1",
            "7",
            "x^3 - 3 x + 1",
            "(3 x - 1) (2 x - 1) (x + 5)",
            "x^7 - x^6 - 5 x^5 + 3 x^4 + 6 x^3 - 2 x^2 - x",
        ]
        .into_iter()
        .map(poly)
        .collect()
    }

    #[test]
    fn real_root_counts_agree_with_the_known_roots() {
        for (src, count) in [
            ("x^2 - 2", 2),
            ("x^3 - x", 3),
            ("(x - 1)^2 (x + 2)", 2),
            ("(x - 1)^3 (x^2 + 1)", 1),
            ("x^4 + 1", 0),
            ("7", 0),
            ("x^5 - 5 x^3 + 4 x", 5),
            ("x^3 - 3 x + 1", 3),
        ] {
            assert_eq!(poly(src).real_root_count(), count, "{src}");
        }
    }

    #[test]
    fn every_root_lies_below_the_root_bound() {
        for f in samples() {
            let bound = f.root_bound();
            let window = Interval::<Rationals>::new(Rationals::negate(bound.clone()), bound);
            assert_eq!(f.real_root_count_in(&window), f.real_root_count());
        }
    }

    #[test]
    fn the_isolating_intervals_are_as_many_as_the_real_roots_and_each_holds_one() {
        for f in samples() {
            let intervals = f.isolating_intervals();
            assert_eq!(intervals.len(), f.real_root_count());
            for interval in &intervals {
                assert_eq!(f.real_root_count_in(interval), 1);
            }
        }
    }

    #[test]
    fn the_isolating_intervals_are_increasing_and_meet_at_most_at_an_end() {
        for f in samples() {
            let intervals = f.isolating_intervals();
            for pair in intervals.windows(2) {
                assert!(Rationals::order(pair[0].upper(), pair[1].lower()).is_le());
            }
        }
    }

    #[test]
    fn no_isolating_interval_has_a_root_as_an_end() {
        for f in [
            "x^3 - x",
            "x^5 - 5 x^3 + 4 x",
            "(3 x - 1) (2 x - 1) (x + 5)",
        ]
        .map(poly)
        {
            for interval in f.isolating_intervals() {
                assert_ne!(f.eval(interval.lower().clone()), Rationals::zero());
                assert_ne!(f.eval(interval.upper().clone()), Rationals::zero());
            }
        }
    }

    #[test]
    fn a_root_at_the_middle_of_the_bound_is_not_split_across_two_intervals() {
        // NOTE: the bound of `x^2 - x` is `2`, so the first split is at `0`, a
        // root.
        let f = poly("x^2 - x");
        assert_eq!(f.isolating_intervals().len(), 2);
        let f = poly("4 x^4 - x^3 - 16 x^2 + 4 x");
        assert_eq!(f.isolating_intervals().len(), 4);
    }

    #[test]
    fn a_region_counts_its_roots_with_a_root_at_its_lower_end() {
        let f = poly("x^3 - x");
        let count = |l: &str, u: &str| f.real_root_count_in(&Interval::new(q(l), q(u)));
        assert_eq!(count("-1", "1"), 3);
        assert_eq!(count("0", "1"), 2);
        assert_eq!(count("0", "0"), 1);
        assert_eq!(count("1/2", "5"), 1);
        assert_eq!(count("2", "5"), 0);
    }

    #[test]
    fn narrowing_keeps_the_root_inside_and_stops_at_the_width() {
        let f = poly("x^2 - 2");
        let width = q("1/1000");
        for interval in f.isolating_intervals() {
            let narrowed = f.narrowed(interval.clone(), &width);
            assert!(Rationals::order(&narrowed.width(), &width).is_le());
            assert_eq!(f.real_root_count_in(&narrowed), 1);
            assert!(interval.intersection(&narrowed) == Some(narrowed));
        }
    }

    #[test]
    fn narrowing_lands_on_a_rational_root_as_a_point() {
        let f = poly("(2 x - 1) (x - 3)");
        let width = q("1/1000000");
        let narrowed: Vec<_> = f
            .isolating_intervals()
            .into_iter()
            .map(|i| f.narrowed(i, &width))
            .collect();
        assert!(narrowed[0].contains(&q("1/2")));
        assert!(narrowed[1].contains(&q("3")));
    }

    #[test]
    fn an_interval_that_does_not_isolate_a_simple_root_is_refused() {
        let f = poly("x^2 - 2");
        assert!(
            f.checked_narrowed(Interval::new(q("-3"), q("3")), &q("1"))
                .is_none()
        );
        assert!(
            f.checked_narrowed(Interval::new(q("0"), q("1")), &q("1"))
                .is_none()
        );
    }

    #[test]
    fn the_zero_polynomial_has_no_count_and_no_bound() {
        let zero = Univariate::<Rationals>::zero();
        assert!(zero.checked_root_bound().is_none());
        assert!(zero.checked_real_root_count().is_none());
        assert!(zero.checked_isolating_intervals().is_none());
    }
}
