//! Residuated idempotent semirings and the linear systems over them, the
//! one-sided `A \otimes x = b` and the two-sided
//! `A \otimes x = B \otimes x`, with the completed max-plus and min-plus
//! semirings on `\mathbb{Z} \cup \{-\infty, +\infty\}` as the instances.
//!
//! # Mental model
//!
//! Replace "add" by "take the larger" and "multiply" by "add": the
//! product of a matrix and a vector is then `(A x)_i = \max_j (a_{ij} +
//! x_j)`. Read `a_{ij}` as a delay from event `j` to event `i` and `x_j`
//! as the time event `j` happens: `A x` is when each event `i` is
//! enabled, the last of its arrivals. Because "larger" is idempotent
//! there is no subtraction, so a system `A x = b` cannot be solved by
//! elimination; what exists instead is a greatest `x` with `A x \le b`,
//! the latest start times that still meet every deadline, and the system
//! is solvable exactly when that vector meets the deadlines with
//! equality. The min-plus semiring is the same picture with the order
//! reversed.
//!
//! # Why this shape
//!
//! The trait asks for the one operation that makes the picture work, the
//! residual, as a law of the order (`x \le a \backslash b` exactly when
//! `a x \le b`), not as a formula for a number type. Everything on
//! matrices is then derived from it, so a new instance, for another
//! ordered group, brings one-sided systems with it by implementing the
//! residual alone, and two-sided systems when it is discretely ordered.
//!
//! Systems with the unknown on both sides are solved only over a
//! discretely ordered group, because the method descends by whole steps
//! of the group and stops, which is what makes the answer exact rather
//! than approximate.
//!
//! # Examples
//!
//! The latest start times that meet the deadlines, and a system with no
//! solution, where even the latest start that stays within every deadline
//! misses one of them:
//!
//! ```
//! use eqn_algebra::matrix::Matrix;
//! use eqn_algebra::tropical::{ExtendedInteger, MaxPlus};
//! use eqn_core::set::Z;
//!
//! fn at(n: i32) -> ExtendedInteger {
//!     ExtendedInteger::Finite(Z::from(n))
//! }
//!
//! let delays = Matrix::<MaxPlus>::from_rows(vec![vec![at(0), at(1)], vec![at(2), at(-1)]]);
//!
//! // Events must be enabled at times 3 and 4: both start at time 2.
//! let deadlines = [at(3), at(4)];
//! assert_eq!(
//!     delays.greatest_solution(&deadlines),
//!     Some(vec![at(2), at(2)])
//! );
//! assert_eq!(delays.apply(&[at(2), at(2)]), deadlines);
//!
//! // Times 2 and 5 cannot both be met exactly: the residual stays within
//! // both deadlines but reaches only the first.
//! assert_eq!(delays.greatest_solution(&[at(2), at(5)]), None);
//! assert_eq!(delays.residual(&[at(2), at(5)]), vec![at(2), at(1)]);
//! ```
//!
//! The unknown on both sides, `A x = B x`, asks for times at which two
//! timetables agree:
//!
//! ```
//! use eqn_algebra::matrix::Matrix;
//! use eqn_algebra::tropical::{ExtendedInteger, MaxPlus};
//! use eqn_core::set::Z;
//!
//! fn at(n: i32) -> ExtendedInteger {
//!     ExtendedInteger::Finite(Z::from(n))
//! }
//!
//! let a =
//!     Matrix::<MaxPlus>::from_rows(vec![vec![at(0), at(3), at(-1)], vec![at(2), at(0), at(4)]]);
//! let b =
//!     Matrix::<MaxPlus>::from_rows(vec![vec![at(1), at(1), at(0)], vec![at(-2), at(5), at(0)]]);
//!
//! let x = a.two_sided_solution(&b).unwrap();
//! assert_eq!(x, vec![at(0), at(-2), at(-1)]);
//! assert_eq!(a.apply(&x), b.apply(&x));
//! ```
//!
//! Being an idempotent semiring is not enough: the residual has to be
//! declared. The truth values under "or" and "and" declare none, so they
//! are refused where one is needed:
//!
//! ```compile_fail,E0277
//! use eqn_algebra::lattice::{And, Or};
//! use eqn_algebra::tropical::ResiduatedSemiRing;
//!
//! fn needs_residuals<S: ResiduatedSemiRing>() {}
//! needs_residuals::<(Or, And)>();
//! ```
//!
//! # See also
//!
//! [`crate::matrix::Matrix`] for the matrices the systems are written in,
//! and [`crate::ring::IdempotentSemiRing`] for the order that the
//! residual is a law of. The lattices of [`crate::lattice`] are the other
//! idempotent semirings of the crate.

use eqn_core::op::{BinaryOperator, Commutative};
use eqn_core::set::{Set, Z};

use crate::matrix::Matrix;
use crate::ring::{IdempotentSemiRing, RingElem};

/// A commutative idempotent semiring with residuals: for all `a` and `b`
/// there is a greatest `x` with `a \otimes x \le b` in the natural
/// order, written `a \backslash b`. So
///
/// `x \le a \backslash b` exactly when `a \otimes x \le b`.
///
/// The order has binary meets and a greatest element, which the residual
/// of a matrix needs.
pub trait ResiduatedSemiRing: IdempotentSemiRing<Multiplication: Commutative> {
    /// The residual `a \backslash b`.
    fn residual(a: &RingElem<Self>, b: &RingElem<Self>) -> RingElem<Self>;

    /// The greatest lower bound of `a` and `b` in the natural order.
    fn meet(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self>;

    /// The greatest element of the natural order.
    fn top() -> RingElem<Self>;
}

impl<S: ResiduatedSemiRing> Matrix<S> {
    /// The vector `A \otimes x`.
    ///
    /// # Panics
    ///
    /// If `x` has a length other than the number of columns.
    pub fn apply(&self, x: &[RingElem<S>]) -> Vec<RingElem<S>> {
        assert_eq!(x.len(), self.col_count(), "one entry of x per column");
        self.rows()
            .iter()
            .map(|row| {
                row.iter()
                    .zip(x)
                    .map(|(a, x)| S::multiply(a.clone(), x.clone()))
                    .fold(S::zero(), S::add)
            })
            .collect()
    }

    /// The principal solution `A \backslash b`: the greatest `x` with
    /// `A \otimes x \le b`, whose entry `j` is the meet over the rows `i`
    /// of `a_{ij} \backslash b_i`.
    ///
    /// # Panics
    ///
    /// If `b` has a length other than the number of rows.
    pub fn residual(&self, b: &[RingElem<S>]) -> Vec<RingElem<S>> {
        assert_eq!(b.len(), self.row_count(), "one entry of b per row");
        (0..self.col_count())
            .map(|j| {
                self.rows()
                    .iter()
                    .zip(b)
                    .map(|(row, b)| S::residual(&row[j], b))
                    .fold(S::top(), S::meet)
            })
            .collect()
    }

    /// The greatest solution of `A \otimes x = b`, which is the principal
    /// solution when that solves the system; `None` when the system has
    /// no solution.
    ///
    /// # Panics
    ///
    /// If `b` has a length other than the number of rows.
    pub fn greatest_solution(&self, b: &[RingElem<S>]) -> Option<Vec<RingElem<S>>> {
        let principal = self.residual(b);
        (self.apply(&principal) == b).then_some(principal)
    }
}

/// A residuated semiring that completes a discretely ordered group: the
/// natural order is total, the elements other than zero and the greatest
/// one form a group under multiplication, and only finitely many elements
/// lie between any two elements of that group.
pub trait DiscreteTropicalSemiRing: ResiduatedSemiRing {
    /// Whether `a` lies in the group, which is every element other than
    /// zero and the greatest one.
    fn is_unit(a: &RingElem<Self>) -> bool {
        *a != Self::zero() && *a != Self::top()
    }

    /// The inverse `1 / a` of a unit, which is the residual
    /// `a \backslash 1`.
    fn inverse(a: &RingElem<Self>) -> RingElem<Self> {
        Self::residual(a, &Self::one())
    }
}

impl<S: DiscreteTropicalSemiRing> Matrix<S> {
    /// The greatest `x \le bound` with `A \otimes x = B \otimes x`, where
    /// `A` is this matrix and `B` is `other`. The solutions are closed
    /// under every join, and the zero vector is one of them, so there is
    /// a greatest solution below every bound.
    ///
    /// The bound decides which solutions count. Below a bound of units no
    /// solution has the greatest element among its coordinates, and the
    /// answer is the zero vector exactly when that is the only solution
    /// without the greatest element among its coordinates.
    ///
    /// The number of steps grows with the spread of the units among the
    /// entries and the bound, not only with the shape.
    ///
    /// # Panics
    ///
    /// If the two matrices differ in shape, or `bound` has a length other
    /// than the number of columns.
    pub fn greatest_two_sided_solution(
        &self,
        other: &Self,
        bound: &[RingElem<S>],
    ) -> Vec<RingElem<S>> {
        assert!(
            self.row_count() == other.row_count() && self.col_count() == other.col_count(),
            "the two sides of a system have the same shape"
        );
        assert_eq!(
            bound.len(),
            self.col_count(),
            "one entry of the bound per column"
        );
        let floor = self.two_sided_floor(other, bound);
        let mut x = bound.to_vec();
        loop {
            // NOTE: `x \le A \backslash (B \otimes x)` says
            // `A \otimes x \le B \otimes x`, so the fixed points of this
            // descending step are the solutions, and it never passes below
            // a solution it started above. Cutting a unit below the floor
            // down to zero keeps both properties and makes the descent
            // finite.
            let below_other = self.residual(&other.apply(&x));
            let below_self = other.residual(&self.apply(&x));
            let next: Vec<_> = x
                .iter()
                .cloned()
                .zip(below_other)
                .zip(below_self)
                .map(|((x, a), b)| S::meet(x, S::meet(a, b)))
                .map(|x| {
                    if S::is_unit(&x) && !S::le(&floor, &x) {
                        S::zero()
                    } else {
                        x
                    }
                })
                .collect();
            if next == x {
                return x;
            }
            x = next;
        }
    }

    /// A solution of `A \otimes x = B \otimes x` whose coordinates are
    /// units or zero, not all of them zero, where `A` is this matrix and
    /// `B` is `other`: the greatest solution below the vector of ones.
    /// `None` when there is no such solution.
    ///
    /// # Panics
    ///
    /// If the two matrices differ in shape.
    pub fn two_sided_solution(&self, other: &Self) -> Option<Vec<RingElem<S>>> {
        let ones = vec![S::one(); self.col_count()];
        let greatest = self.greatest_two_sided_solution(other, &ones);
        greatest.iter().any(|x| *x != S::zero()).then_some(greatest)
    }

    /// An element that every unit coordinate of the greatest solution of
    /// `A \otimes x = B \otimes x` below `bound` is above.
    ///
    /// In that solution every unit coordinate is joined to one that
    /// equals its bound by a chain of links, the two ends of a link being
    /// coordinates at which one row attains its two sides: otherwise the
    /// coordinates not so joined could all be raised one step, and the
    /// result would be a greater solution below the bound. Along a link
    /// the coordinate changes by the quotient of two unit entries, and a
    /// chain has fewer links than there are columns.
    fn two_sided_floor(&self, other: &Self, bound: &[RingElem<S>]) -> RingElem<S> {
        let units = self
            .rows()
            .iter()
            .chain(other.rows())
            .flatten()
            .filter(|entry| S::is_unit(entry));
        let highest = units.clone().cloned().reduce(S::add);
        let lowest = units.cloned().reduce(S::meet);
        let link = match (highest, lowest) {
            (Some(highest), Some(lowest)) => S::residual(&highest, &lowest),
            _ => S::one(),
        };
        let lowest_bound = bound
            .iter()
            .filter(|entry| S::is_unit(entry))
            .cloned()
            .fold(S::top(), S::meet);
        (1..self.col_count()).fold(lowest_bound, |floor, _| S::multiply(floor, link.clone()))
    }
}

// ================================================================================
// Max-plus
// ================================================================================

/// The integers with a least element `-\infty` and a greatest element
/// `+\infty`, in their order.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ExtendedInteger {
    /// `-\infty`, below every integer.
    NegativeInfinity,
    /// An integer.
    Finite(Z),
    /// `+\infty`, above every integer.
    PositiveInfinity,
}

impl Set for ExtendedInteger {}

/// The integer, or `-oo` and `+oo` for the two infinities.
impl std::fmt::Display for ExtendedInteger {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NegativeInfinity => f.write_str("-oo"),
            Self::Finite(n) => n.fmt(f),
            Self::PositiveInfinity => f.write_str("+oo"),
        }
    }
}

impl ExtendedInteger {
    /// The sum, with `-\infty` absorbing: `-\infty + a = -\infty` for
    /// every `a`, and `+\infty + a = +\infty` for every other `a`.
    fn plus(self, other: Self) -> Self {
        match (self, other) {
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) => Self::NegativeInfinity,
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) => Self::PositiveInfinity,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a + b),
        }
    }

    /// The sum, with `+\infty` absorbing: `+\infty + a = +\infty` for
    /// every `a`, and `-\infty + a = -\infty` for every other `a`.
    fn upper_plus(self, other: Self) -> Self {
        match (self, other) {
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) => Self::PositiveInfinity,
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) => Self::NegativeInfinity,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a + b),
        }
    }
}

/// The opposite, which exchanges the two infinities. It reverses the
/// order, so it carries the max-plus semiring onto the min-plus semiring
/// and back.
impl std::ops::Neg for ExtendedInteger {
    type Output = Self;

    fn neg(self) -> Self {
        match self {
            Self::NegativeInfinity => Self::PositiveInfinity,
            Self::Finite(n) => Self::Finite(-n),
            Self::PositiveInfinity => Self::NegativeInfinity,
        }
    }
}

/// The larger of two extended integers, the addition of the max-plus
/// semiring.
#[derive(BinaryOperator)]
#[operator(domain = ExtendedInteger, symbol = "max", apply = Ord::max, identity = ExtendedInteger::NegativeInfinity, associative, commutative, idempotent)]
pub struct ExtendedIntegerMax;

/// The sum of two extended integers with `-\infty` absorbing, the
/// multiplication of the max-plus semiring.
#[derive(BinaryOperator)]
#[operator(domain = ExtendedInteger, symbol = "+", apply = ExtendedInteger::plus, identity = ExtendedInteger::Finite(Z::ZERO), associative, commutative)]
pub struct ExtendedIntegerPlus;

/// The completed max-plus semiring
/// `(\mathbb{Z} \cup \{\pm\infty\}, \max, +)`.
pub type MaxPlus = (ExtendedIntegerMax, ExtendedIntegerPlus);

/// `a \backslash b = b - a` for integers, extended so that the residual
/// is the greatest `x` with `a + x \le b` in every case.
impl ResiduatedSemiRing for MaxPlus {
    fn residual(a: &ExtendedInteger, b: &ExtendedInteger) -> ExtendedInteger {
        use ExtendedInteger::{Finite, NegativeInfinity, PositiveInfinity};

        match (a, b) {
            (NegativeInfinity, _) | (_, PositiveInfinity) => PositiveInfinity,
            (PositiveInfinity, _) | (_, NegativeInfinity) => NegativeInfinity,
            (Finite(a), Finite(b)) => Finite(b - a),
        }
    }

    fn meet(a: ExtendedInteger, b: ExtendedInteger) -> ExtendedInteger {
        a.min(b)
    }

    fn top() -> ExtendedInteger {
        ExtendedInteger::PositiveInfinity
    }
}

/// The units are the integers under addition.
impl DiscreteTropicalSemiRing for MaxPlus {}

// ================================================================================
// Min-plus
// ================================================================================

/// The smaller of two extended integers, the addition of the min-plus
/// semiring.
#[derive(BinaryOperator)]
#[operator(domain = ExtendedInteger, symbol = "min", apply = Ord::min, identity = ExtendedInteger::PositiveInfinity, associative, commutative, idempotent)]
pub struct ExtendedIntegerMin;

/// The sum of two extended integers with `+\infty` absorbing, the
/// multiplication of the min-plus semiring.
#[derive(BinaryOperator)]
#[operator(domain = ExtendedInteger, symbol = "+", apply = ExtendedInteger::upper_plus, identity = ExtendedInteger::Finite(Z::ZERO), associative, commutative)]
pub struct ExtendedIntegerUpperPlus;

/// The completed min-plus semiring
/// `(\mathbb{Z} \cup \{\pm\infty\}, \min, +)`. Its natural order is the
/// reverse of the order of the extended integers: its zero is `+\infty`,
/// its greatest element is `-\infty`, and a greatest solution is the one
/// with the smallest integers.
pub type MinPlus = (ExtendedIntegerMin, ExtendedIntegerUpperPlus);

/// `a \backslash b = b - a` for integers, extended so that the residual
/// is the least extended integer `x` with `a + x \ge b` in every case.
impl ResiduatedSemiRing for MinPlus {
    fn residual(a: &ExtendedInteger, b: &ExtendedInteger) -> ExtendedInteger {
        use ExtendedInteger::{Finite, NegativeInfinity, PositiveInfinity};

        match (a, b) {
            (PositiveInfinity, _) | (_, NegativeInfinity) => NegativeInfinity,
            (NegativeInfinity, _) | (_, PositiveInfinity) => PositiveInfinity,
            (Finite(a), Finite(b)) => Finite(b - a),
        }
    }

    fn meet(a: ExtendedInteger, b: ExtendedInteger) -> ExtendedInteger {
        a.max(b)
    }

    fn top() -> ExtendedInteger {
        ExtendedInteger::NegativeInfinity
    }
}

/// The units are the integers under addition.
impl DiscreteTropicalSemiRing for MinPlus {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring::SemiRing;

    fn finite(n: i32) -> ExtendedInteger {
        ExtendedInteger::Finite(Z::from(n))
    }

    #[test]
    fn extended_integers_print_the_infinities_as_oo() {
        let printed: Vec<_> = [
            ExtendedInteger::NegativeInfinity,
            finite(-3),
            finite(0),
            ExtendedInteger::PositiveInfinity,
        ]
        .iter()
        .map(ExtendedInteger::to_string)
        .collect();

        assert_eq!(printed, ["-oo", "-3", "0", "+oo"]);
        let matrix =
            Matrix::<MaxPlus>::from_rows(vec![vec![finite(1), ExtendedInteger::NegativeInfinity]]);
        assert_eq!(matrix.to_string(), "[[1, -oo]]");
    }

    /// The two infinities and the integers from `low` to `high`.
    fn extended(low: i32, high: i32) -> Vec<ExtendedInteger> {
        let mut extended = vec![
            ExtendedInteger::NegativeInfinity,
            ExtendedInteger::PositiveInfinity,
        ];
        extended.extend((low..=high).map(finite));
        extended
    }

    fn samples() -> Vec<ExtendedInteger> {
        extended(-2, 2)
    }

    fn matrix<S: SemiRing<Domain = ExtendedInteger>>(rows: &[&[ExtendedInteger]]) -> Matrix<S> {
        Matrix::from_rows(rows.iter().map(|row| row.to_vec()).collect())
    }

    /// Every vector of length `n` with entries among `entries`.
    fn vectors(n: usize, entries: &[ExtendedInteger]) -> Vec<Vec<ExtendedInteger>> {
        (0..n).fold(vec![Vec::new()], |vectors, _| {
            vectors
                .iter()
                .flat_map(|v| {
                    entries.iter().map(move |entry| {
                        let mut v = v.clone();
                        v.push(entry.clone());
                        v
                    })
                })
                .collect()
        })
    }

    /// Whether `x \le y` in every coordinate, in the natural order.
    fn below<S: DiscreteTropicalSemiRing>(x: &[RingElem<S>], y: &[RingElem<S>]) -> bool {
        x.iter().zip(y).all(|(x, y)| S::le(x, y))
    }

    fn check_the_laws_of_a_commutative_idempotent_semiring<S>()
    where
        S: ResiduatedSemiRing<Domain = ExtendedInteger>,
    {
        for a in samples() {
            assert_eq!(S::add(a.clone(), a.clone()), a);
            assert_eq!(S::add(a.clone(), S::zero()), a);
            assert_eq!(S::multiply(a.clone(), S::one()), a);
            assert_eq!(S::multiply(a.clone(), S::zero()), S::zero());
            for b in samples() {
                assert_eq!(
                    S::multiply(a.clone(), b.clone()),
                    S::multiply(b.clone(), a.clone())
                );
                for c in samples() {
                    assert_eq!(
                        S::multiply(S::multiply(a.clone(), b.clone()), c.clone()),
                        S::multiply(a.clone(), S::multiply(b.clone(), c.clone()))
                    );
                    assert_eq!(
                        S::multiply(a.clone(), S::add(b.clone(), c.clone())),
                        S::add(
                            S::multiply(a.clone(), b.clone()),
                            S::multiply(a.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn max_plus_is_a_commutative_idempotent_semiring() {
        check_the_laws_of_a_commutative_idempotent_semiring::<MaxPlus>();
        for a in samples() {
            for b in samples() {
                assert_eq!(MaxPlus::le(&a, &b), a <= b);
            }
        }
    }

    #[test]
    fn min_plus_is_a_commutative_idempotent_semiring_ordered_in_reverse() {
        check_the_laws_of_a_commutative_idempotent_semiring::<MinPlus>();
        for a in samples() {
            for b in samples() {
                assert_eq!(MinPlus::le(&a, &b), a >= b);
            }
        }
    }

    fn check_the_residual_the_meet_and_the_top<S>()
    where
        S: ResiduatedSemiRing<Domain = ExtendedInteger>,
    {
        for a in samples() {
            assert!(S::le(&a, &S::top()));
            for b in samples() {
                let residual = S::residual(&a, &b);
                let meet = S::meet(a.clone(), b.clone());
                for x in samples() {
                    assert_eq!(
                        S::le(&x, &residual),
                        S::le(&S::multiply(a.clone(), x.clone()), &b),
                        "{a:?} \\ {b:?} against {x:?}"
                    );
                    assert_eq!(S::le(&x, &meet), S::le(&x, &a) && S::le(&x, &b));
                }
            }
        }
    }

    #[test]
    fn an_element_is_below_the_residual_exactly_when_its_product_is_below() {
        check_the_residual_the_meet_and_the_top::<MaxPlus>();
        check_the_residual_the_meet_and_the_top::<MinPlus>();
    }

    #[test]
    fn the_opposite_carries_max_plus_onto_min_plus() {
        assert_eq!(-MaxPlus::zero(), MinPlus::zero());
        assert_eq!(-MaxPlus::one(), MinPlus::one());
        assert_eq!(-MaxPlus::top(), MinPlus::top());
        for a in samples() {
            assert_eq!(-(-a.clone()), a);
            for b in samples() {
                assert_eq!(
                    -MaxPlus::add(a.clone(), b.clone()),
                    MinPlus::add(-a.clone(), -b.clone())
                );
                assert_eq!(
                    -MaxPlus::multiply(a.clone(), b.clone()),
                    MinPlus::multiply(-a.clone(), -b.clone())
                );
                assert_eq!(
                    -MaxPlus::residual(&a, &b),
                    MinPlus::residual(&-a.clone(), &-b.clone())
                );
            }
        }
    }

    fn check_that_the_units_are_a_group_in_a_total_order<S>()
    where
        S: DiscreteTropicalSemiRing<Domain = ExtendedInteger>,
    {
        for a in samples() {
            assert_eq!(S::is_unit(&a), matches!(a, ExtendedInteger::Finite(_)));
            if S::is_unit(&a) {
                assert_eq!(S::multiply(a.clone(), S::inverse(&a)), S::one());
            }
            for b in samples() {
                assert!(S::le(&a, &b) || S::le(&b, &a));
                if S::is_unit(&a) && S::is_unit(&b) {
                    assert!(S::is_unit(&S::multiply(a.clone(), b.clone())));
                }
            }
        }
    }

    #[test]
    fn the_integers_are_the_units_of_max_plus_and_of_min_plus() {
        check_that_the_units_are_a_group_in_a_total_order::<MaxPlus>();
        check_that_the_units_are_a_group_in_a_total_order::<MinPlus>();
    }

    fn check_the_principal_solution_against_every_vector<S>(systems: &[Matrix<S>])
    where
        S: DiscreteTropicalSemiRing<Domain = ExtendedInteger>,
    {
        for a in systems {
            for b in vectors(a.row_count(), &samples()) {
                let solutions: Vec<_> = vectors(a.col_count(), &samples())
                    .into_iter()
                    .filter(|x| a.apply(x) == b)
                    .collect();
                match a.greatest_solution(&b) {
                    Some(greatest) => {
                        assert_eq!(a.apply(&greatest), b);
                        for x in &solutions {
                            assert!(below::<S>(x, &greatest));
                        }
                    }
                    None => assert!(solutions.is_empty(), "{a:?} x = {b:?}"),
                }
            }
        }
    }

    #[test]
    fn the_principal_solution_solves_the_system_whenever_anything_does() {
        let n = ExtendedInteger::NegativeInfinity;
        check_the_principal_solution_against_every_vector::<MaxPlus>(&[
            matrix(&[&[finite(0), finite(1)], &[finite(2), finite(-1)]]),
            matrix(&[&[finite(1), n.clone()], &[n.clone(), n.clone()]]),
            matrix(&[
                &[finite(0), finite(0)],
                &[finite(1), finite(-2)],
                &[n.clone(), finite(2)],
            ]),
        ]);
        let p = ExtendedInteger::PositiveInfinity;
        check_the_principal_solution_against_every_vector::<MinPlus>(&[
            matrix(&[&[finite(0), finite(1)], &[finite(2), finite(-1)]]),
            matrix(&[&[finite(1), p.clone()], &[p.clone(), p.clone()]]),
            matrix(&[
                &[finite(0), finite(0)],
                &[finite(1), finite(-2)],
                &[p.clone(), n.clone()],
            ]),
        ]);
    }

    #[test]
    fn a_system_with_incompatible_rows_has_no_solution() {
        let a: Matrix<MaxPlus> = matrix(&[&[finite(0)], &[finite(0)]]);

        assert_eq!(a.greatest_solution(&[finite(1), finite(2)]), None);
        assert_eq!(
            a.greatest_solution(&[finite(3), finite(3)]),
            Some(vec![finite(3)])
        );
    }

    #[test]
    fn the_greatest_min_plus_solution_has_the_smallest_integers() {
        let a: Matrix<MinPlus> = matrix(&[&[finite(0), finite(0)]]);
        let b = [finite(3)];

        assert_eq!(a.greatest_solution(&b), Some(vec![finite(3), finite(3)]));
        assert_eq!(a.apply(&[finite(3), finite(7)]), b);
        assert_ne!(a.apply(&[finite(2), finite(7)]), b);
    }

    /// Compares the greatest solution of `A \otimes x = B \otimes x` below
    /// each bound with the solutions among `candidates`.
    fn check_the_greatest_two_sided_solution<S>(
        a: &Matrix<S>,
        b: &Matrix<S>,
        bounds: &[Vec<ExtendedInteger>],
        candidates: &[Vec<ExtendedInteger>],
    ) where
        S: DiscreteTropicalSemiRing<Domain = ExtendedInteger>,
    {
        let solutions: Vec<_> = candidates
            .iter()
            .filter(|x| a.apply(x) == b.apply(x))
            .collect();
        for bound in bounds {
            let greatest = a.greatest_two_sided_solution(b, bound);

            assert_eq!(a.apply(&greatest), b.apply(&greatest), "{a} x = {b} x");
            assert!(below::<S>(&greatest, bound));
            for x in solutions.iter().filter(|x| below::<S>(x, bound)) {
                assert!(
                    below::<S>(x, &greatest),
                    "{a} x = {b} x below {bound:?} misses {x:?}"
                );
            }
        }
    }

    #[test]
    fn the_greatest_two_sided_solution_is_above_every_solution_below_the_bound() {
        let entries = [ExtendedInteger::NegativeInfinity, finite(0), finite(1)];
        let rows: Vec<_> = vectors(4, &entries)
            .into_iter()
            .map(|row| {
                let (a, b) = row.split_at(2);
                (a.to_vec(), b.to_vec())
            })
            .collect();
        let bounds = [
            vec![finite(0), finite(0)],
            vec![finite(1), ExtendedInteger::PositiveInfinity],
            vec![ExtendedInteger::NegativeInfinity, finite(0)],
            vec![
                ExtendedInteger::PositiveInfinity,
                ExtendedInteger::PositiveInfinity,
            ],
        ];
        let candidates = vectors(2, &extended(-4, 2));

        for (i, (a_first, b_first)) in rows.iter().enumerate() {
            for (a_second, b_second) in &rows[i..] {
                let a: Matrix<MaxPlus> = matrix(&[a_first, a_second]);
                let b: Matrix<MaxPlus> = matrix(&[b_first, b_second]);
                check_the_greatest_two_sided_solution(&a, &b, &bounds, &candidates);
            }
        }
    }

    #[test]
    fn the_greatest_two_sided_solution_is_exact_on_wider_and_infinite_entries() {
        let n = ExtendedInteger::NegativeInfinity;
        let p = ExtendedInteger::PositiveInfinity;
        let bounds = [
            vec![finite(0), finite(0), finite(0)],
            vec![finite(2), finite(-1), p.clone()],
            vec![p.clone(), n.clone(), finite(1)],
        ];
        let candidates = vectors(3, &extended(-12, 3));

        let max_plus: [(Matrix<MaxPlus>, Matrix<MaxPlus>); 4] = [
            (
                matrix(&[
                    &[finite(3), finite(0), n.clone()],
                    &[finite(0), finite(-2), finite(1)],
                ]),
                matrix(&[
                    &[finite(0), finite(2), finite(0)],
                    &[finite(-3), finite(1), n.clone()],
                ]),
            ),
            (
                matrix(&[
                    &[finite(0), n.clone(), finite(0)],
                    &[n.clone(), finite(2), finite(0)],
                ]),
                matrix(&[
                    &[finite(3), n.clone(), n.clone()],
                    &[n.clone(), finite(0), finite(-3)],
                ]),
            ),
            (
                matrix(&[&[p.clone(), finite(0), finite(1)]]),
                matrix(&[&[finite(0), finite(3), p.clone()]]),
            ),
            (
                matrix(&[
                    &[finite(0), finite(0), finite(0)],
                    &[finite(0), finite(0), finite(0)],
                    &[finite(0), finite(0), finite(0)],
                ]),
                matrix(&[
                    &[finite(1), finite(0), finite(0)],
                    &[finite(0), finite(1), finite(0)],
                    &[finite(0), finite(0), finite(1)],
                ]),
            ),
        ];
        for (a, b) in &max_plus {
            check_the_greatest_two_sided_solution(a, b, &bounds, &candidates);
        }

        let candidates = vectors(3, &extended(-3, 12));
        let min_plus: [(Matrix<MinPlus>, Matrix<MinPlus>); 2] = [
            (
                matrix(&[
                    &[finite(3), finite(0), p.clone()],
                    &[finite(0), finite(-2), finite(1)],
                ]),
                matrix(&[
                    &[finite(0), finite(2), finite(0)],
                    &[finite(-3), finite(1), p.clone()],
                ]),
            ),
            (
                matrix(&[&[n.clone(), finite(0), finite(1)]]),
                matrix(&[&[finite(0), finite(3), n.clone()]]),
            ),
        ];
        for (a, b) in &min_plus {
            check_the_greatest_two_sided_solution(a, b, &bounds, &candidates);
        }
    }

    #[test]
    fn a_coordinate_that_no_solution_supports_falls_to_zero() {
        let n = ExtendedInteger::NegativeInfinity;
        let a: Matrix<MaxPlus> = matrix(&[&[finite(0), n.clone()]]);
        let b: Matrix<MaxPlus> = matrix(&[&[finite(1), n.clone()]]);

        assert_eq!(
            a.greatest_two_sided_solution(&b, &[finite(0), finite(0)]),
            [n.clone(), finite(0)]
        );
        assert_eq!(a.two_sided_solution(&b), Some(vec![n, finite(0)]));
    }

    #[test]
    fn a_shift_by_one_fixes_only_zero_and_the_greatest_element() {
        let a: Matrix<MaxPlus> = matrix(&[&[finite(0)]]);
        let b: Matrix<MaxPlus> = matrix(&[&[finite(1)]]);

        assert_eq!(a.two_sided_solution(&b), None);
        assert_eq!(
            a.greatest_two_sided_solution(&b, &[ExtendedInteger::PositiveInfinity]),
            [ExtendedInteger::PositiveInfinity]
        );
    }

    #[test]
    fn two_rows_that_ask_each_unknown_to_exceed_the_other_have_no_solution() {
        let a: Matrix<MaxPlus> = matrix(&[&[finite(0), finite(0)], &[finite(0), finite(0)]]);
        let b: Matrix<MaxPlus> = matrix(&[&[finite(1), finite(0)], &[finite(0), finite(1)]]);

        assert_eq!(a.two_sided_solution(&b), None);
        assert_eq!(
            a.two_sided_solution(&matrix(&[&[finite(1), finite(0)], &[finite(0), finite(0)]])),
            Some(vec![finite(-1), finite(0)])
        );
    }

    #[test]
    fn min_plus_two_sided_solutions_are_the_opposites_of_max_plus_ones() {
        let rows = [
            [[0, 3, -1], [2, 0, 4]],
            [[1, 1, 0], [-2, 5, 0]],
            [[0, 0, 0], [0, 0, 0]],
        ];
        let max_plus = |rows: &[[i32; 3]; 2]| -> Matrix<MaxPlus> {
            Matrix::from_rows(rows.iter().map(|row| row.map(finite).to_vec()).collect())
        };
        let min_plus = |rows: &[[i32; 3]; 2]| -> Matrix<MinPlus> {
            Matrix::from_rows(
                rows.iter()
                    .map(|row| row.map(|entry| -finite(entry)).to_vec())
                    .collect(),
            )
        };
        for a in &rows {
            for b in &rows {
                let opposite: Option<Vec<_>> = max_plus(a)
                    .two_sided_solution(&max_plus(b))
                    .map(|x| x.into_iter().map(std::ops::Neg::neg).collect());
                assert_eq!(min_plus(a).two_sided_solution(&min_plus(b)), opposite);
            }
        }
    }
}
