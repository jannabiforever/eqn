//! The numbers a construction is evaluated in.
//!
//! A construction is one description and two evaluations. While a point is
//! being dragged the coordinates are `f64`, which is fast and drifts. At rest
//! they are [`Constructible`] (or [`RealAlgebraic`]), which is exact. All
//! implement [`Scalar`], so the geometry in [`crate::shape`] is written once.
//!
//! A construction only ever takes square roots, so the exact scalar is
//! [`Constructible`]: an element of a tower of square roots, whose arithmetic
//! stays at degree `2^n` and is far cheaper than a real algebraic number's.
//! Its square roots are adjoined to a tower that all the numbers of one
//! evaluation share, which is the [`Scalar::Context`].

use std::cmp::Ordering;

use eqn_algebra::field::fraction::Fraction;
use eqn_algebra::number::{Q, ZAdd, ZMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_core::set::Z;
use eqn_poly::constructible::{Constructible, SquareRootTower};
use eqn_poly::real_algebraic::RealAlgebraic;
use num_traits::ToPrimitive;

/// The rational `numerator / denominator`, which must not have a zero
/// denominator.
pub fn ratio(numerator: i64, denominator: i64) -> Q {
    Q::new(Fraction::new(Z::from(numerator), Z::from(denominator)))
}

/// A field with a square root and a sign, enough for lines and circles.
pub trait Scalar: Clone {
    /// What the numbers of one evaluation share, which a square root may
    /// extend: the tower of [`Constructible`], and nothing for the rest.
    type Context;

    /// A fresh context for one evaluation.
    fn context() -> Self::Context;

    /// The rational `q` as a scalar.
    fn rational(q: &Q) -> Self;

    /// `self + other`.
    fn plus(&self, other: &Self) -> Self;

    /// `self - other`.
    fn minus(&self, other: &Self) -> Self;

    /// `self * other`.
    fn times(&self, other: &Self) -> Self;

    /// `1 / self`, or `None` at zero.
    fn reciprocal(&self) -> Option<Self>;

    /// The principal square root, or `None` below zero.
    fn square_root(&self, context: &Self::Context) -> Option<Self>;

    /// The sign. Exact for [`RealAlgebraic`]; for `f64`, anything within
    /// [`FLOAT_TOLERANCE`] of zero counts as zero, so a tangent still touches.
    fn sign(&self) -> Ordering;

    /// The integer `n` as a scalar.
    fn integer(n: i64) -> Self;

    /// `self / other`, or `None` if `other` is zero.
    fn quotient(&self, other: &Self) -> Option<Self> {
        other.reciprocal().map(|r| self.times(&r))
    }

    /// Whether the sign is zero.
    fn is_zero(&self) -> bool {
        self.sign() == Ordering::Equal
    }
}

/// How close to zero an `f64` must be to count as zero.
pub const FLOAT_TOLERANCE: f64 = 1e-9;

impl Scalar for f64 {
    type Context = ();

    fn context() -> Self::Context {}

    fn rational(q: &Q) -> Self {
        let fraction = q.representative();
        let numerator = fraction.numerator().to_f64().unwrap_or(f64::NAN);
        let denominator = fraction.denominator().to_f64().unwrap_or(f64::NAN);
        numerator / denominator
    }

    fn plus(&self, other: &Self) -> Self {
        self + other
    }

    fn minus(&self, other: &Self) -> Self {
        self - other
    }

    fn times(&self, other: &Self) -> Self {
        self * other
    }

    fn reciprocal(&self) -> Option<Self> {
        (self.abs() > FLOAT_TOLERANCE).then(|| 1.0 / self)
    }

    fn square_root(&self, _: &()) -> Option<Self> {
        match self.sign() {
            Ordering::Less => None,
            _ => Some(self.max(0.0).sqrt()),
        }
    }

    fn sign(&self) -> Ordering {
        if self.abs() <= FLOAT_TOLERANCE {
            Ordering::Equal
        } else if *self < 0.0 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }

    fn integer(n: i64) -> Self {
        n as f64
    }
}

impl Scalar for RealAlgebraic {
    type Context = ();

    fn context() -> Self::Context {}

    fn rational(q: &Q) -> Self {
        Self::from(q.clone())
    }

    fn plus(&self, other: &Self) -> Self {
        self.clone().sum(other.clone())
    }

    fn minus(&self, other: &Self) -> Self {
        self.clone().sum(other.clone().negative())
    }

    fn times(&self, other: &Self) -> Self {
        self.clone().product(other.clone())
    }

    fn reciprocal(&self) -> Option<Self> {
        self.clone().checked_reciprocal()
    }

    fn square_root(&self, _: &()) -> Option<Self> {
        RealAlgebraic::square_root(self)
    }

    fn sign(&self) -> Ordering {
        RealAlgebraic::sign(self)
    }

    fn integer(n: i64) -> Self {
        Self::from(ratio(n, 1))
    }
}

impl Scalar for Constructible {
    type Context = SquareRootTower;

    fn context() -> Self::Context {
        SquareRootTower::new()
    }

    fn rational(q: &Q) -> Self {
        Self::from(q.clone())
    }

    fn plus(&self, other: &Self) -> Self {
        self.clone().sum(other.clone())
    }

    fn minus(&self, other: &Self) -> Self {
        self.clone().sum(other.clone().negative())
    }

    fn times(&self, other: &Self) -> Self {
        self.clone().product(other.clone())
    }

    fn reciprocal(&self) -> Option<Self> {
        self.clone().checked_reciprocal()
    }

    fn square_root(&self, tower: &SquareRootTower) -> Option<Self> {
        match self.as_rational() {
            Some(q) if self.sign() == Ordering::Greater => Some(rational_square_root(&q, tower)),
            _ => tower.square_root(self),
        }
    }

    fn sign(&self) -> Ordering {
        Constructible::sign(self)
    }

    fn integer(n: i64) -> Self {
        Self::from(n)
    }
}

/// The square root of the positive rational `q`, as `(s / d) \sqrt{m}` with
/// `m` an integer without square factors, so that `\sqrt{3/4}` reads
/// `1/2 \sqrt{3}` and the roots `\sqrt{12}` and `\sqrt{27}` share the one
/// level `\sqrt{3}` of the tower.
///
/// With `q = n / d`, `\sqrt{q} = \sqrt{n d} / d`, and `n d = s^2 m`.
fn rational_square_root(q: &Q, tower: &SquareRootTower) -> Constructible {
    let fraction = q.representative();
    let (numerator, denominator) = (fraction.numerator().clone(), fraction.denominator().clone());
    let product = &numerator * &denominator;
    let mut square_part = Z::from(1);
    let mut free_part = Z::from(1);
    for (prime, multiplicity) in
        <(ZAdd, ZMul) as UniqueFactorizationDomain>::factor(product).factors
    {
        for _ in 0..multiplicity.get() / 2 {
            square_part = &square_part * &prime;
        }
        if multiplicity.get() % 2 == 1 {
            free_part = &free_part * &prime;
        }
    }
    let scale = Constructible::from(Q::new(Fraction::new(square_part, denominator)));
    if free_part == Z::from(1) {
        return scale;
    }
    let root = tower
        .square_root(&Constructible::from(Q::new(Fraction::new(
            free_part,
            Z::from(1),
        ))))
        .expect("the square root of a positive integer exists");
    scale.product(root)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root(numerator: i64, denominator: i64, tower: &SquareRootTower) -> Constructible {
        Constructible::rational(&ratio(numerator, denominator))
            .square_root(tower)
            .expect("the number is positive")
    }

    #[test]
    fn the_root_of_a_rational_is_written_with_a_square_free_radicand() {
        let tower = Constructible::context();
        assert_eq!(root(3, 4, &tower).to_string(), "1/2*sqrt(3)");
        assert_eq!(root(230_187, 1024, &tower).to_string(), "277/32*sqrt(3)");
    }

    #[test]
    fn roots_of_rationals_with_the_same_square_free_part_share_a_level() {
        let tower = Constructible::context();
        let twelve = root(12, 1, &tower);
        let twenty_seven = root(27, 1, &tower);
        assert_eq!(tower.depth(), 1);
        assert_eq!(
            twelve.times(&Constructible::integer(3)),
            twenty_seven.times(&Constructible::integer(2))
        );
    }

    #[test]
    fn the_root_of_a_rational_square_is_rational() {
        let tower = Constructible::context();
        assert_eq!(root(9, 4, &tower).to_string(), "3/2");
        assert_eq!(tower.depth(), 0);
    }

    #[test]
    fn the_root_of_a_negative_number_does_not_exist() {
        let tower = Constructible::context();
        let minus_two = Constructible::integer(-2);
        assert!(minus_two.square_root(&tower).is_none());
    }
}
