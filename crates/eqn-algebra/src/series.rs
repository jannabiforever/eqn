use std::ops::{Add, Mul, Neg, Sub};

use eqn_core::set::Set;

use crate::field::Field;
use crate::ring::{CommutativeRing, RingElem};

/// A Laurent series `\sum_{n} c_n x^n` over a commutative ring `R`, known up
/// to a term `O(x^N)`.
///
/// A value stores the coefficients `c_n` from its first nonzero one up to its
/// last nonzero one, and an order `N` or none. With an order the series is
/// known modulo `x^N R[[x]]`: every coefficient below `N` is stored, and
/// nothing is claimed beyond. Without one the series is exactly the finite
/// sum, a Laurent polynomial. The order is part of the value: `0` and
/// `O(x^3)` are different elements.
///
/// The arithmetic tracks the order, so a result is stated exactly as far as
/// its operands determine it. That is the sense in which the operations are
/// laws: on series without negative exponents, truncating to an order
/// `n \ge 0` is a ring map to `R[x] / (x^n)`, so `a + b` and `a b` truncated
/// to `n` depend on `a` and `b` truncated to `n` alone. The operations are
/// not declared as a ring structure, because `a - a` is `O(x^N)` and not the
/// zero of the carrier, so additive inverses hold only after truncation.
///
/// # Mental model
///
/// A power series as a calculator keeps it: finitely many coefficients and
/// an honest statement of where they stop. `1 + x + O(x^3)` says "the
/// coefficients up to `x^2` are these, and I know nothing of the rest".
/// Every operation carries that frontier along, so an answer never claims
/// more than the inputs gave, and a result known to `O(x^N)` can be used as
/// the input of the next step without any bookkeeping.
///
/// # Why this shape
///
/// The unknown tail is part of the value, not a parameter of the
/// computation. A routine that took a fixed precision would have to guess
/// how far each intermediate result may be trusted, and would silently
/// return wrong coefficients when it guessed too high; a series that
/// carries its order cannot. The price is that `a - a` is `O(x^N)`, not
/// `0`, which is why these operations are methods and operators on the
/// type and not a declared ring structure: a ring law would be false.
///
/// The coefficients are in a commutative ring, since the product of
/// series reorders them; inversion and division need a field, and ask for
/// the precision they should be carried to, because the inverse of an
/// exact series is not finite.
///
/// # Examples
///
/// Inversion over the rationals: `1 / (1 - x)` is the geometric series,
/// known up to the order that was asked for.
///
/// ```
/// use eqn_algebra::field::fraction::Fraction;
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_algebra::series::Series;
/// use eqn_core::set::Z;
///
/// type Rationals = (QAdd, QMul);
///
/// fn q(n: i64) -> Q {
///     Q::new(Fraction::new(Z::from(n), Z::from(1)))
/// }
///
/// let one_minus_x = Series::<Rationals>::new(0, vec![q(1), q(-1)], None);
/// let geometric = one_minus_x.inverse(5);
///
/// assert_eq!(geometric, Series::new(0, vec![q(1); 5], Some(5)));
/// assert_eq!(geometric.coefficient(4), Some(q(1)));
/// assert_eq!(geometric.coefficient(5), None);
/// ```
///
/// The frontier moves with the operation. A product is known as far as
/// its factors determine it, a derivative loses one order, and a series
/// minus itself is the unknown, not zero:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::series::Series;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
///
/// let z = |n: i64| Z::from(n);
/// let a = Series::<Integers>::new(0, vec![z(1), z(1)], Some(3));
/// let b = Series::<Integers>::new(0, vec![z(1), z(-1)], None);
///
/// let product = a.clone() * b;
/// assert_eq!(product, Series::new(0, vec![z(1), z(0), z(-1)], Some(3)));
/// assert_eq!(a.clone().derive().order(), Some(2));
/// assert_eq!(a.clone() - a, Series::big_o(3));
/// ```
///
/// Composition substitutes one series into another, which is how the
/// expansions of `\exp`, `\sin` and `\log` in `eqn-analysis` compose with
/// the expansion of their argument:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::series::Series;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
///
/// let z = |n: i64| Z::from(n);
/// let one_plus_x = Series::<Integers>::new(0, vec![z(1), z(1)], Some(3));
/// let square = Series::<Integers>::x().pow(2);
///
/// // 1 + x^2 + O(x^6)
/// assert_eq!(
///     one_plus_x.compose(&square),
///     Series::new(0, vec![z(1), z(0), z(1)], Some(6))
/// );
/// ```
///
/// The coefficients must be commutative, because the product reorders
/// them:
///
/// ```compile_fail,E0277
/// use eqn_algebra::matrix::square::MatrixRing;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::series::Series;
///
/// let _ = Series::<MatrixRing<(ZAdd, ZMul), 2>>::zero();
/// ```
///
/// # See also
///
/// [`crate::field::Field`] for the coefficients that allow division, and
/// `eqn-analysis` for expansions of elementary functions built on this
/// type.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct Series<R: CommutativeRing> {
    valuation: isize,
    coefficients: Vec<RingElem<R>>,
    order: Option<isize>,
}

impl<R: CommutativeRing> Series<R> {
    /// The series with `coefficients[i]` at the exponent `valuation + i`, up
    /// to `O(x^order)`. Coefficients at exponents of `order` and above are
    /// dropped, and zero coefficients at the ends are not kept, so equal
    /// series are equal values.
    pub fn new(valuation: isize, mut coefficients: Vec<RingElem<R>>, order: Option<isize>) -> Self {
        if let Some(order) = order {
            // NOTE: the length of a vector in memory is far below `isize::MAX`.
            let known = (order - valuation).clamp(0, coefficients.len() as isize);
            coefficients.truncate(known as usize);
        }
        let zero = R::zero();
        while coefficients.last() == Some(&zero) {
            coefficients.pop();
        }
        let leading_zeros = coefficients.iter().take_while(|c| **c == zero).count();
        coefficients.drain(..leading_zeros);
        let valuation = match coefficients.is_empty() {
            true => 0,
            // NOTE: as for the length, a count of zeros is far below `isize::MAX`.
            false => valuation + leading_zeros as isize,
        };
        Self {
            valuation,
            coefficients,
            order,
        }
    }

    /// The exact series `0`.
    pub fn zero() -> Self {
        Self::new(0, Vec::new(), None)
    }

    /// The exact series `1`.
    pub fn one() -> Self {
        Self::constant(R::one())
    }

    /// The exact series `c`.
    pub fn constant(c: RingElem<R>) -> Self {
        Self::new(0, vec![c], None)
    }

    /// The exact series `c x^n`.
    pub fn monomial(c: RingElem<R>, n: isize) -> Self {
        Self::new(n, vec![c], None)
    }

    /// The exact series `x`.
    pub fn x() -> Self {
        Self::monomial(R::one(), 1)
    }

    /// The unknown `O(x^N)` and nothing else.
    pub fn big_o(order: isize) -> Self {
        Self::new(0, Vec::new(), Some(order))
    }

    /// The exponent of the first nonzero coefficient, if one is stored.
    pub fn valuation(&self) -> Option<isize> {
        (!self.coefficients.is_empty()).then_some(self.valuation)
    }

    /// The exponent `N` of the term `O(x^N)`, or none for an exact series.
    pub fn order(&self) -> Option<isize> {
        self.order
    }

    /// The exponent below which the series vanishes: the valuation of a
    /// series with a nonzero coefficient, else its order. None for the
    /// exact series `0`.
    pub fn vanishing_order(&self) -> Option<isize> {
        self.valuation().or(self.order)
    }

    /// The nonzero coefficients with their exponents, lowest exponent first.
    pub fn terms(&self) -> impl Iterator<Item = (isize, &RingElem<R>)> {
        // NOTE: the length of a vector in memory is far below `isize::MAX`.
        let exponents = (0..self.coefficients.len() as isize).map(|i| self.valuation + i);
        exponents
            .zip(&self.coefficients)
            .filter(|(_, c)| **c != R::zero())
    }

    /// The coefficient of `x^n`, or none when `n` lies in the unknown `O(x^N)`.
    pub fn coefficient(&self, n: isize) -> Option<RingElem<R>> {
        match self.order {
            Some(order) if n >= order => None,
            _ => Some(self.stored(n)),
        }
    }

    /// The series known only up to `O(x^order)`, or less if it already was.
    pub fn truncated(self, order: isize) -> Self {
        let order = Self::lesser(self.order, Some(order));
        Self::new(self.valuation, self.coefficients, order)
    }

    /// `self^n`, with `self^0` the exact series `1`.
    pub fn pow(self, mut n: usize) -> Self {
        let mut base = self;
        let mut power = Self::one();
        while n > 0 {
            if n & 1 == 1 {
                power = power * base.clone();
            }
            n >>= 1;
            if n > 0 {
                base = base.clone() * base;
            }
        }
        power
    }

    /// The formal derivative, `\sum_n n c_n x^{n - 1}` known up to
    /// `O(x^{N - 1})`.
    pub fn derive(self) -> Self {
        let order = self.order.map(|order| order - 1);
        let derivative = self
            .coefficients
            .iter()
            .enumerate()
            // NOTE: the length of a vector in memory is far below `isize::MAX`.
            .map(|(i, c)| R::multiply(Self::integer(self.valuation + i as isize), c.clone()))
            .collect();
        Self::new(self.valuation - 1, derivative, order)
    }

    /// The composite `\sum_k a_k g^k` of `self = \sum_k a_k x^k` with `g`.
    ///
    /// # Panics
    ///
    /// Panics if `self` has a term of negative exponent, or if `g` is not
    /// known to vanish at `x = 0`, that is, if its vanishing order is below
    /// `1`.
    pub fn compose(&self, inner: &Self) -> Self {
        assert!(
            self.vanishing_order().is_none_or(|n| n >= 0),
            "only a power series can be composed"
        );
        assert!(
            inner.vanishing_order().is_none_or(|n| n >= 1),
            "the inner series must vanish at 0"
        );
        let end = self.valuation + self.coefficients.len() as isize;
        let composite = (0..end).rev().fold(Self::zero(), |sum, n| {
            sum * inner.clone() + Self::constant(self.stored(n))
        });
        // NOTE: `g^N` is `O(x^{N v})` for `g` of valuation `v`, and the
        // unknown `O(x^N)` of `self` composes to that.
        let unknown = self
            .order
            .zip(inner.vanishing_order())
            .map(|(order, v)| order * v);
        match unknown {
            Some(order) => composite + Self::big_o(order),
            None => composite,
        }
    }

    /// The smaller of two orders, where none is larger than every order.
    fn lesser(a: Option<isize>, b: Option<isize>) -> Option<isize> {
        match (a, b) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }

    /// The coefficient of `x^n` as stored, zero outside the stored range.
    fn stored(&self, n: isize) -> RingElem<R> {
        n.checked_sub(self.valuation)
            .and_then(|i| usize::try_from(i).ok())
            .and_then(|i| self.coefficients.get(i))
            .cloned()
            .unwrap_or_else(R::zero)
    }

    /// The image of the integer `n` in `R`.
    fn integer(n: isize) -> RingElem<R> {
        let magnitude = R::from_usize(n.unsigned_abs());
        match n < 0 {
            true => R::negate(magnitude),
            false => magnitude,
        }
    }
}

impl<F: Field> Series<F> {
    /// The inverse `1 / self`, known up to `O(x^order)` or less if `self`
    /// is known less far. An exact monomial has an exact inverse.
    ///
    /// # Panics
    ///
    /// Panics if no coefficient of `self` is known to be nonzero.
    pub fn inverse(self, order: isize) -> Self {
        let valuation = self
            .valuation()
            .expect("the inverse of a series needs a nonzero coefficient");
        if self.order.is_none() && self.coefficients.len() == 1 {
            return Self::monomial(F::invert(self.coefficients[0].clone()), -valuation);
        }
        // NOTE: `self = c x^v (1 + u)`, and the inverse is
        // `c^{-1} x^{-v} \sum_k (-u)^k`, whose coefficients `b_k` satisfy
        // `b_k = -c^{-1} \sum_{j = 1}^k a_j b_{k - j}` for the coefficients
        // `a_j` of `x^{v + j}` in `self`.
        let unit = F::invert(self.coefficients[0].clone());
        let known = Self::lesser(self.order.map(|o| o - valuation), Some(order + valuation))
            .expect("the order is given");
        if known <= 0 {
            return Self::big_o(known - valuation);
        }
        let known = known as usize;
        let mut inverse: Vec<RingElem<F>> = Vec::with_capacity(known);
        inverse.push(unit.clone());
        for k in 1..known {
            let sum = (1..=k).fold(F::zero(), |sum, j| {
                F::add(
                    sum,
                    F::multiply(self.stored(valuation + j as isize), inverse[k - j].clone()),
                )
            });
            inverse.push(F::negate(F::multiply(unit.clone(), sum)));
        }
        Self::new(-valuation, inverse, Some(known as isize - valuation))
    }

    /// The quotient `self / divisor`, known up to `O(x^order)` or less if
    /// the operands are known less far.
    ///
    /// # Panics
    ///
    /// Panics if `self` is not exactly zero and no coefficient of `divisor`
    /// is known to be nonzero.
    pub fn quotient(self, divisor: Self, order: isize) -> Self {
        match self.vanishing_order() {
            None => Self::zero(),
            Some(v) => (self * divisor.inverse(order - v)).truncated(order),
        }
    }
}

impl<R: CommutativeRing> Set for Series<R> {}

/// The sum, known as far as both operands are.
impl<R: CommutativeRing> Add for Series<R> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        let order = Self::lesser(self.order, other.order);
        let ends = |s: &Self| (s.valuation, s.valuation + s.coefficients.len() as isize);
        let range = match (self.valuation(), other.valuation()) {
            (None, None) => return Self::new(0, Vec::new(), order),
            (Some(_), None) => ends(&self),
            (None, Some(_)) => ends(&other),
            (Some(_), Some(_)) => {
                let (a, b) = (ends(&self), ends(&other));
                (a.0.min(b.0), a.1.max(b.1))
            }
        };
        let coefficients = (range.0..range.1)
            .map(|n| R::add(self.stored(n), other.stored(n)))
            .collect();
        Self::new(range.0, coefficients, order)
    }
}

/// The negative, known as far as `self` is.
impl<R: CommutativeRing> Neg for Series<R> {
    type Output = Self;

    fn neg(self) -> Self {
        Self::new(
            self.valuation,
            self.coefficients.into_iter().map(R::negate).collect(),
            self.order,
        )
    }
}

/// The difference, known as far as both operands are.
impl<R: CommutativeRing> Sub for Series<R> {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        self + -other
    }
}

/// The product, known as far as the factors determine it: for `a` known up
/// to `O(x^M)` and `b` known up to `O(x^L)`, the errors `a O(x^L)` and
/// `b O(x^M)` leave it known up to `O(x^N)`, where `N` is the lesser of
/// `L` plus the order of vanishing of `a` and `M` plus that of `b`.
impl<R: CommutativeRing> Mul for Series<R> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        let (low_a, low_b) = (self.vanishing_order(), other.vanishing_order());
        let through = |low: Option<isize>, order: Option<isize>| low.zip(order).map(|(l, o)| l + o);
        let order = Self::lesser(through(low_a, other.order), through(low_b, self.order));
        let (Some(_), Some(_)) = (self.valuation(), other.valuation()) else {
            return Self::new(0, Vec::new(), order);
        };
        let start = self.valuation + other.valuation;
        // NOTE: coefficients at or above the order are dropped by `new`, so
        // the terms that would land there are not computed.
        let limit = order.map_or(usize::MAX, |o| (o - start).max(0) as usize);
        let length = (self.coefficients.len() + other.coefficients.len() - 1).min(limit);
        let mut product = vec![R::zero(); length];
        for (i, a) in self.coefficients.iter().enumerate().take(length) {
            for (j, b) in other.coefficients.iter().enumerate().take(length - i) {
                product[i + j] = R::add(product[i + j].clone(), R::multiply(a.clone(), b.clone()));
            }
        }
        Self::new(start, product, order)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::field::fraction::Fraction;
    use crate::number::{Q, QAdd, QMul, ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);
    type Rationals = (QAdd, QMul);

    fn z(n: i64) -> Z {
        Z::from(n)
    }

    fn q(numerator: i64, denominator: i64) -> Q {
        Q::new(Fraction::new(z(numerator), z(denominator)))
    }

    fn integers(valuation: isize, coefficients: &[i64], order: Option<isize>) -> Series<Integers> {
        Series::new(
            valuation,
            coefficients.iter().map(|&c| z(c)).collect(),
            order,
        )
    }

    fn rationals(
        valuation: isize,
        coefficients: &[i64],
        order: Option<isize>,
    ) -> Series<Rationals> {
        Series::new(
            valuation,
            coefficients.iter().map(|&c| q(c, 1)).collect(),
            order,
        )
    }

    fn samples() -> Vec<Series<Integers>> {
        vec![
            Series::zero(),
            Series::one(),
            Series::x(),
            integers(0, &[1, 2, 3], None),
            integers(-2, &[1, 0, -1, 4], Some(3)),
            integers(1, &[2, -3, 1, 5], Some(6)),
            integers(0, &[1, -1], Some(4)),
            Series::big_o(2),
        ]
    }

    #[test]
    fn equal_series_have_equal_representations() {
        assert_eq!(integers(-3, &[0, 0, 5, 0], None), integers(-1, &[5], None));
        assert_eq!(integers(4, &[0, 0], None), Series::zero());
        assert_eq!(
            integers(0, &[1, 2, 3], Some(2)),
            integers(0, &[1, 2], Some(2))
        );
        assert_ne!(Series::<Integers>::zero(), Series::big_o(3));
    }

    #[test]
    fn exact_series_multiply_as_laurent_polynomials() {
        let a = integers(-1, &[1, 1], None);
        let b = integers(0, &[1, -1], None);
        assert_eq!(a * b, integers(-1, &[1, 0, -1], None));
    }

    #[test]
    fn a_product_is_known_up_to_the_least_order_of_its_error_terms() {
        let a = integers(2, &[1], Some(5));
        let b = integers(-1, &[1], Some(1));
        // `x^2 O(x^1)` and `x^{-1} O(x^5)` give `O(x^3)` and `O(x^4)`.
        assert_eq!(a * b, integers(1, &[1], Some(3)));
        assert_eq!(
            Series::<Integers>::big_o(4) * Series::zero(),
            Series::zero()
        );
    }

    #[test]
    fn a_difference_with_itself_is_the_unknown_not_zero() {
        let a = integers(1, &[2, 3], Some(4));
        assert_eq!(a.clone() - a, Series::big_o(4));
    }

    #[test]
    fn addition_and_multiplication_are_commutative_and_associative() {
        for a in samples() {
            for b in samples() {
                assert_eq!(a.clone() + b.clone(), b.clone() + a.clone());
                assert_eq!(a.clone() * b.clone(), b.clone() * a.clone());
                for c in samples() {
                    assert_eq!(
                        (a.clone() + b.clone()) + c.clone(),
                        a.clone() + (b.clone() + c.clone())
                    );
                    assert_eq!(
                        (a.clone() * b.clone()) * c.clone(),
                        a.clone() * (b.clone() * c.clone())
                    );
                }
            }
        }
    }

    #[test]
    fn multiplication_distributes_over_addition_up_to_the_common_order() {
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    let left = a.clone() * (b.clone() + c.clone());
                    let right = a.clone() * b.clone() + a.clone() * c.clone();
                    let order = Series::<Integers>::lesser(left.order(), right.order());
                    match order {
                        Some(n) => assert_eq!(left.truncated(n), right.truncated(n)),
                        None => assert_eq!(left, right),
                    }
                }
            }
        }
    }

    #[test]
    fn truncation_is_a_ring_map_on_the_power_series() {
        let power_series = || {
            samples()
                .into_iter()
                .filter(|s| s.vanishing_order().is_none_or(|n| n >= 0))
        };
        for a in power_series() {
            for b in power_series() {
                for n in [0, 2, 5] {
                    let (ta, tb) = (a.clone().truncated(n), b.clone().truncated(n));
                    assert_eq!(
                        (a.clone() + b.clone()).truncated(n),
                        (ta.clone() + tb.clone()).truncated(n)
                    );
                    assert_eq!((a.clone() * b.clone()).truncated(n), (ta * tb).truncated(n));
                }
            }
        }
    }

    #[test]
    fn negation_is_the_additive_inverse_up_to_the_order() {
        for a in samples() {
            let difference = a.clone() + -a.clone();
            assert_eq!(
                difference.truncated(7),
                Series::big_o(a.order().map_or(7, |o| o.min(7)))
            );
        }
    }

    #[test]
    fn a_power_is_the_repeated_product() {
        let a = integers(-1, &[1, 2], Some(4));
        assert_eq!(a.clone().pow(0), Series::one());
        assert_eq!(a.clone().pow(3), a.clone() * a.clone() * a.clone());
        assert_eq!(
            integers(0, &[1, 1], None).pow(3),
            integers(0, &[1, 3, 3, 1], None)
        );
    }

    #[test]
    fn the_inverse_of_one_minus_x_is_the_geometric_series() {
        let a = rationals(0, &[1, -1], None);
        assert_eq!(a.inverse(5), rationals(0, &[1, 1, 1, 1, 1], Some(5)));
    }

    #[test]
    fn an_exact_monomial_has_an_exact_inverse() {
        let a = Series::<Rationals>::monomial(q(2, 1), -3);
        assert_eq!(a.inverse(8), Series::monomial(q(1, 2), 3));
    }

    #[test]
    fn the_product_with_the_inverse_is_one_up_to_the_order() {
        let samples = [
            rationals(0, &[1, 2, 3], None),
            rationals(-2, &[2, 0, -1, 4], Some(3)),
            rationals(1, &[3, -3, 1, 5], Some(6)),
            rationals(0, &[-1, 1], Some(4)),
        ];
        for a in samples {
            let product = a.clone() * a.clone().inverse(6);
            let order = product.order().expect("the inverse is not exact");
            assert_eq!(product.truncated(order), Series::one().truncated(order));
        }
    }

    #[test]
    fn the_inverse_loses_the_orders_that_the_input_does_not_determine() {
        // `a = x^{-2} (2 + 0 x + ... )` known to 5 terms is `O(x^3)`, and
        // the inverse is `x^2 (1/2 + ...)` known to 5 terms, so `O(x^7)`.
        let a = rationals(-2, &[2, 0, -1, 4], Some(3));
        assert_eq!(a.clone().inverse(100).order(), Some(7));
        assert_eq!(a.inverse(4).order(), Some(4));
    }

    #[test]
    fn a_quotient_is_the_product_with_the_inverse() {
        let a = rationals(1, &[1, 1], None);
        let b = rationals(1, &[1, -1], None);
        assert_eq!(a.quotient(b, 4), rationals(0, &[1, 2, 2, 2], Some(4)));
    }

    #[test]
    fn the_derivative_follows_the_leibniz_rule_up_to_the_order() {
        for a in samples() {
            for b in samples() {
                let left = (a.clone() * b.clone()).derive();
                let right = a.clone().derive() * b.clone() + a.clone() * b.clone().derive();
                let order = Series::<Integers>::lesser(left.order(), right.order());
                match order {
                    Some(n) => assert_eq!(left.truncated(n), right.truncated(n)),
                    None => assert_eq!(left, right),
                }
            }
        }
    }

    #[test]
    fn the_derivative_lowers_exponents_and_the_order_by_one() {
        let a = integers(-2, &[1, 0, -1, 4], Some(3));
        // `x^{-2} - 1 + 4 x` gives `-2 x^{-3} + 4`, known up to `O(x^2)`.
        assert_eq!(a.derive(), integers(-3, &[-2, 0, 0, 4], Some(2)));
    }

    #[test]
    fn composition_substitutes_the_inner_series() {
        let outer = integers(0, &[1, 2, 3], None);
        let inner = integers(1, &[1, 1], None);
        assert_eq!(outer.compose(&inner), integers(0, &[1, 2, 5, 6, 3], None));
    }

    #[test]
    fn composition_carries_the_unknown_of_both_series() {
        let outer = integers(0, &[1, 1], Some(3));
        let inner = integers(2, &[1], Some(5));
        // `O(g^3)` is `O(x^6)`, and `g` itself is known to `O(x^5)`.
        assert_eq!(outer.compose(&inner), integers(0, &[1, 0, 1], Some(5)));
    }

    #[test]
    fn composition_is_associative_up_to_the_order() {
        let a = rationals(0, &[1, 2, 3], Some(6));
        let b = rationals(1, &[1, -1, 2], Some(7));
        let c = rationals(2, &[1, 3], Some(8));
        let left = a.compose(&b).compose(&c);
        let right = a.compose(&b.compose(&c));
        let order = Series::<Rationals>::lesser(left.order(), right.order()).unwrap();
        assert_eq!(left.truncated(order), right.truncated(order));
    }

    #[test]
    #[should_panic(expected = "the inner series must vanish at 0")]
    fn composition_with_a_series_that_does_not_vanish_at_zero_panics() {
        let _ = integers(0, &[1, 1], None).compose(&integers(0, &[1], None));
    }

    #[test]
    #[should_panic(expected = "needs a nonzero coefficient")]
    fn the_inverse_of_zero_panics() {
        let _ = Series::<Rationals>::big_o(3).inverse(5);
    }
}
