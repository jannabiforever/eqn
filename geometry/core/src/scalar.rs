//! The numbers a construction is evaluated in.
//!
//! A construction is one description and two evaluations. While a point is
//! being dragged the coordinates are `f64`, which is fast and drifts. At rest
//! they are [`RealAlgebraic`], which is slow and exact. Both implement
//! [`Scalar`], so the geometry in [`crate::shape`] is written once.

use std::cmp::Ordering;

use eqn_algebra::field::fraction::Fraction;
use eqn_algebra::number::Q;
use eqn_core::set::Z;
use eqn_poly::real_algebraic::RealAlgebraic;
use num_traits::ToPrimitive;

/// The rational `numerator / denominator`, which must not have a zero
/// denominator.
pub fn ratio(numerator: i64, denominator: i64) -> Q {
    Q::new(Fraction::new(Z::from(numerator), Z::from(denominator)))
}

/// A field with a square root and a sign, enough for lines and circles.
pub trait Scalar: Clone {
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
    fn square_root(&self) -> Option<Self>;

    /// The sign. Exact for [`RealAlgebraic`]; for `f64`, anything within
    /// [`FLOAT_TOLERANCE`] of zero counts as zero, so a tangent still touches.
    fn sign(&self) -> Ordering;

    /// A nearby `f64`, for drawing.
    fn approximate(&self) -> f64;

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

    fn square_root(&self) -> Option<Self> {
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

    fn approximate(&self) -> f64 {
        *self
    }

    fn integer(n: i64) -> Self {
        n as f64
    }
}

impl Scalar for RealAlgebraic {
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

    fn square_root(&self) -> Option<Self> {
        RealAlgebraic::square_root(self)
    }

    fn sign(&self) -> Ordering {
        RealAlgebraic::sign(self)
    }

    fn approximate(&self) -> f64 {
        let interval = self.enclosed_within(&ratio(1, 1_000_000_000));
        let low = f64::rational(interval.lower());
        let high = f64::rational(interval.upper());
        (low + high) / 2.0
    }

    fn integer(n: i64) -> Self {
        Self::from(ratio(n, 1))
    }
}
