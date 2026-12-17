//! Indefinite integrals of rational functions over the rationals: the
//! polynomial part termwise, the rational part by Hermite reduction, and
//! the logarithms whose coefficients are rational numbers.

use eqn_algebra::differential::DifferentialRing;
use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::SemiRing;
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_core::quotient::Quotient;

use crate::algebraic::Algebraic;
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;
type Function = Frac<Polynomials>;

/// An antiderivative of a rational function `f` over the rationals, in
/// the form
///
/// `\int f = rational + \sum_i c_i \log v_i + \int remainder`.
///
/// The `c_i` are distinct nonzero rationals and the `v_i` are monic,
/// square-free and pairwise coprime. `remainder` is zero exactly when the
/// integral is elementary over the rationals without new constants;
/// otherwise it is a proper fraction with a square-free denominator whose
/// integral is a sum of logarithms with irrational coefficients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RationalIntegral {
    /// The rational function in the antiderivative.
    pub rational: Function,
    /// The terms `c_i \log v_i`.
    pub logarithms: Vec<(Q, Univariate<Rationals>)>,
    /// The part of the integrand that is left to integrate.
    pub remainder: Function,
}

impl RationalIntegral {
    /// `numerator / denominator`.
    fn fraction(numerator: Univariate<Rationals>, denominator: Univariate<Rationals>) -> Function {
        Quotient::new(Fraction::new(numerator, denominator))
    }

    /// The antiderivative of a polynomial with constant term zero.
    fn of_polynomial(p: &Univariate<Rationals>) -> Univariate<Rationals> {
        let terms = p.coefficients().iter().enumerate().map(|(k, c)| {
            let divisor = Rationals::invert(Rationals::from_usize(k + 1));
            Rationals::multiply(c.clone(), divisor)
        });
        Univariate::new(std::iter::once(Rationals::zero()).chain(terms).collect())
    }

    /// `(s, t)` with `s a + t b = c` and `\deg s < \deg b`, for coprime
    /// `a` and `b`.
    fn diophantine(
        a: &Univariate<Rationals>,
        b: &Univariate<Rationals>,
        c: &Univariate<Rationals>,
    ) -> (Univariate<Rationals>, Univariate<Rationals>) {
        let (_, u, _) = a.clone().extended_gcd(b.clone());
        let s = (u * c.clone()).div_rem(b).1;
        let t = (c.clone() - s.clone() * a.clone()).div_rem(b).0;
        (s, t)
    }

    /// Hermite reduction of the proper fraction `a / d`, by Mack's linear
    /// version: `(g, r, s)` with `a / d = g' + r / s`, `s` the square-free
    /// part of `d` and `\deg r < \deg s`.
    fn hermite(
        mut a: Univariate<Rationals>,
        d: &Univariate<Rationals>,
    ) -> (Function, Univariate<Rationals>, Univariate<Rationals>) {
        let mut g = Functions::zero();
        let mut repeated = Polynomials::gcd(d.clone(), d.clone().derive());
        let square_free = d.clone().div_rem(&repeated).0;
        while repeated.degree() > Some(0) {
            let deeper = Polynomials::gcd(repeated.clone(), repeated.clone().derive());
            let layer = repeated.clone().div_rem(&deeper).0;
            // NOTE: `-s \cdot d'_- / d_-` is a polynomial, coprime to the
            // square-free part of `d_-`.
            let twist = -(square_free.clone() * repeated.clone().derive())
                .div_rem(&repeated)
                .0;
            let (b, c) = Self::diophantine(&twist, &layer, &a);
            a = c - (b.clone().derive() * square_free.clone()).div_rem(&layer).0;
            g = Functions::add(g, Self::fraction(b, repeated));
            repeated = deeper;
        }
        (g, a, square_free)
    }

    /// The antiderivative of `f`.
    pub fn of(f: Function) -> Self {
        let fraction = f.into_representative();
        let (polynomial, proper) = fraction.numerator().clone().div_rem(fraction.denominator());
        let (reduced, numerator, denominator) = Self::hermite(proper, fraction.denominator());
        let rational = Functions::add(
            Quotient::new(Fraction::integral(Self::of_polynomial(&polynomial))),
            reduced,
        );

        // NOTE: `r / s = \sum_j a_j / p_j` over the irreducible factors
        // `p_j` of the square-free `s`, with `a_j = r (s / p_j)^{-1}` modulo
        // `p_j`. The term is `c p_j' / p_j`, the derivative of
        // `c \log p_j`, exactly when `a_j = c p_j'` for a constant `c`.
        let mut logarithms: Vec<(Q, Univariate<Rationals>)> = Vec::new();
        let mut remainder = Functions::zero();
        if !numerator.is_zero() {
            for (factor, _) in Polynomials::factor(denominator.clone()).factors {
                let cofactor = denominator.clone().div_rem(&factor).0;
                let (_, inverse, _) = cofactor.extended_gcd(factor.clone());
                let part = (numerator.clone() * inverse).div_rem(&factor).1;
                let derivative = factor.clone().derive();
                let constant = part
                    .leading()
                    .zip(derivative.leading())
                    .map(|(a, b)| Rationals::multiply(a.clone(), Rationals::invert(b.clone())));
                match constant {
                    None => {}
                    Some(c) if Univariate::constant(c.clone()) * derivative == part => {
                        match logarithms.iter_mut().find(|(known, _)| *known == c) {
                            Some((_, argument)) => *argument = argument.clone() * factor,
                            None => logarithms.push((c, factor)),
                        }
                    }
                    Some(_) => {
                        remainder = Functions::add(remainder, Self::fraction(part, factor));
                    }
                }
            }
        }
        Self {
            rational,
            logarithms,
            remainder,
        }
    }

    /// `p(z)` by Horner's rule.
    fn value_at(p: &Univariate<Rationals>, z: &Algebraic) -> Algebraic {
        p.coefficients()
            .iter()
            .rev()
            .fold(Algebraic::zero(), |sum, c| {
                sum * z.clone() + Algebraic::from(c.clone())
            })
    }

    /// The integral of `remainder` as the terms `c \log(x - a)`, given
    /// as the pairs `(c, a)`: `a` runs over the complex roots of the
    /// denominator `s` and `c = r(a) / s'(a)` is the residue of
    /// `remainder = r / s` at `a`. Empty exactly when the integral is
    /// complete.
    pub fn algebraic_logarithms(&self) -> Vec<(Algebraic, Algebraic)> {
        let fraction = self.remainder.clone().into_representative();
        let numerator = fraction.numerator();
        if numerator.is_zero() {
            return Vec::new();
        }
        let slope = fraction.denominator().clone().derive();
        Algebraic::roots_of(fraction.denominator())
            .into_iter()
            .map(|root| {
                let residue =
                    Self::value_at(numerator, &root) * Self::value_at(&slope, &root).reciprocal();
                (residue, root)
            })
            .collect()
    }

    /// Whether nothing is left to integrate.
    pub fn is_complete(&self) -> bool {
        self.remainder == Functions::zero()
    }

    /// The derivative of the antiderivative, which is the integrand:
    /// `rational' + \sum_i c_i v_i' / v_i + remainder`.
    pub fn derivative(&self) -> Function {
        self.logarithms.iter().fold(
            Functions::add(
                Functions::derive(self.rational.clone(), &()),
                self.remainder.clone(),
            ),
            |sum, (c, v)| {
                let term = Self::fraction(
                    Univariate::constant(c.clone()) * v.clone().derive(),
                    v.clone(),
                );
                Functions::add(sum, term)
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Polynomial;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn function(numerator: &str, denominator: &str) -> Function {
        RationalIntegral::fraction(over_q(numerator), over_q(denominator))
    }

    fn rational(numerator: &str, denominator: &str) -> Q {
        Rationals::multiply(
            over_q(numerator).eval(Rationals::zero()),
            Rationals::invert(over_q(denominator).eval(Rationals::zero())),
        )
    }

    fn integrands() -> Vec<Function> {
        vec![
            function("0", "1"),
            function("3 x^2 + 1", "1"),
            function("1", "x"),
            function("1", "x^2"),
            function("x^5 + 2", "x^2 - 1"),
            function("1", "x^2 + 1"),
            function("x", "(x^2 + 1)^2"),
            function(
                "x^7 - 24 x^4 - 4 x^2 + 8 x - 8",
                "x^8 + 6 x^6 + 12 x^4 + 8 x^2",
            ),
            function("36", "x^5 - 2 x^4 - 2 x^3 + 4 x^2 + x - 2"),
            function("x^4 + 1", "x^3 (x - 1)^2 (x^2 + 2)"),
            function("2 x + 1", "x^2 + x + 1"),
            function("1", "x^3 - 2"),
        ]
    }

    #[test]
    fn differentiating_an_integral_gives_back_the_integrand() {
        for f in integrands() {
            assert_eq!(RationalIntegral::of(f.clone()).derivative(), f, "{f:?}");
        }
    }

    #[test]
    fn what_is_left_to_integrate_is_a_proper_fraction_with_square_free_denominator() {
        for f in integrands() {
            let left = RationalIntegral::of(f).remainder.into_representative();
            let denominator = left.denominator().clone();
            assert!(left.numerator().degree() < denominator.degree().max(Some(0)));
            assert_eq!(
                Polynomials::gcd(denominator.clone(), denominator.derive()),
                Univariate::one()
            );
        }
    }

    #[test]
    fn a_polynomial_integrates_termwise() {
        let integral = RationalIntegral::of(function("3 x^2 + 1", "1"));

        assert_eq!(integral.rational, function("x^3 + x", "1"));
        assert!(integral.logarithms.is_empty());
        assert!(integral.is_complete());
    }

    #[test]
    fn the_reciprocal_integrates_to_the_logarithm() {
        let integral = RationalIntegral::of(function("1", "x"));

        assert_eq!(integral.rational, function("0", "1"));
        assert_eq!(integral.logarithms, [(rational("1", "1"), over_q("x"))]);
        assert!(integral.is_complete());
    }

    #[test]
    fn a_repeated_pole_integrates_to_a_rational_function() {
        let integral = RationalIntegral::of(function("x", "(x^2 + 1)^2"));

        assert_eq!(integral.rational, function("0 - 1", "2 x^2 + 2"));
        assert!(integral.logarithms.is_empty());
        assert!(integral.is_complete());
    }

    #[test]
    fn logarithms_with_one_coefficient_are_gathered() {
        // NOTE: `2 x / (x^2 - 1) = 1 / (x - 1) + 1 / (x + 1)`.
        let integral = RationalIntegral::of(function("2 x", "x^2 - 1"));

        assert_eq!(
            integral.logarithms,
            [(rational("1", "1"), over_q("x^2 - 1"))]
        );
        assert!(integral.is_complete());
    }

    #[test]
    fn partial_fractions_give_logarithms_with_rational_coefficients() {
        // NOTE: `1 / (x^2 - 1) = (1/2) / (x - 1) - (1/2) / (x + 1)`.
        let integral = RationalIntegral::of(function("1", "x^2 - 1"));

        assert_eq!(integral.logarithms.len(), 2);
        assert!(
            integral
                .logarithms
                .contains(&(rational("1", "2"), over_q("x - 1")))
        );
        assert!(
            integral
                .logarithms
                .contains(&(rational("0 - 1", "2"), over_q("x + 1")))
        );
        assert!(integral.is_complete());
    }

    #[test]
    fn the_logarithmic_derivative_of_an_irreducible_integrates_to_its_logarithm() {
        let integral = RationalIntegral::of(function("2 x + 1", "x^2 + x + 1"));

        assert_eq!(
            integral.logarithms,
            [(rational("1", "1"), over_q("x^2 + x + 1"))]
        );
        assert!(integral.is_complete());
    }

    #[test]
    fn the_arctangent_is_left_to_integrate() {
        let integral = RationalIntegral::of(function("1", "x^2 + 1"));

        assert_eq!(integral.rational, function("0", "1"));
        assert!(integral.logarithms.is_empty());
        assert_eq!(integral.remainder, function("1", "x^2 + 1"));
    }

    #[test]
    fn the_algebraic_logarithms_differentiate_to_what_was_left() {
        // NOTE: `r / s` and `\sum c / (x - a)` are proper fractions with
        // the denominator `s`, so they are equal when they agree at
        // `\deg s` points.
        for f in [
            function("1", "x^2 + 1"),
            function("1", "x^2 - 2"),
            function("x + 1", "x^2 + x + 1"),
            function("1", "x^3 - 2"),
        ] {
            let integral = RationalIntegral::of(f.clone());
            let logarithms = integral.algebraic_logarithms();
            let left = integral.remainder.clone().into_representative();
            let degree = left.denominator().degree().unwrap();
            assert_eq!(logarithms.len(), degree, "{f:?}");
            for point in 3..3 + degree {
                let q = Rationals::from_usize(point);
                let expected = Rationals::multiply(
                    left.numerator().eval(q.clone()),
                    Rationals::invert(left.denominator().eval(q.clone())),
                );
                let sum = logarithms.iter().fold(Algebraic::zero(), |sum, (c, a)| {
                    let shifted = Algebraic::from(q.clone()) + -a.clone();
                    sum + c.clone() * shifted.reciprocal()
                });
                assert_eq!(sum, Algebraic::from(expected), "{f:?}");
            }
        }
    }

    #[test]
    fn a_complete_integral_has_no_algebraic_logarithms() {
        let integral = RationalIntegral::of(function("2 x + 1", "x^2 + x + 1"));
        assert!(integral.is_complete());
        assert!(integral.algebraic_logarithms().is_empty());
    }
}
