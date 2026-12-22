//! Indefinite integrals of rational functions over the rationals: the
//! polynomial part termwise, the rational part by Hermite reduction, and
//! the logarithms whose coefficients are rational numbers.
//!
//! # Mental model
//!
//! The integral of a rational function has three kinds of term, and each
//! comes from a different part of the denominator. A polynomial integrates
//! termwise. A repeated factor in the denominator integrates to a rational
//! function, as `1 / x^2` does to `-1 / x`, and Hermite reduction peels
//! those off until what is left has a square-free denominator. That
//! remainder has simple poles, and a simple pole with residue `c` at `a`
//! integrates to `c \log(x - a)`: all the logarithms in an integral come
//! from there, with the residues as coefficients.
//!
//! # Why this shape
//!
//! The result, [`RationalIntegral`], is not a closed formula but the
//! three parts, separately: a rational function, the logarithms whose
//! coefficients are rational, and a remainder that is zero exactly when the
//! integral needs no further constants. The integral of `1 / (x^2 + 1)`
//! is `\arctan x`, a sum of logarithms with the coefficients `\pm i / 2`,
//! which is not over the rationals, so it is left as a remainder and its
//! logarithms are available separately, over the algebraic numbers,
//! by [`RationalIntegral::algebraic_logarithms`]. The reader sees what
//! was possible with the constants they had, and what more would take.
//!
//! The answer can be checked by differentiating it, so
//! [`RationalIntegral::derivative`] is part of the interface.
//!
//! # Examples
//!
//! A repeated factor gives a rational function, and a simple pole a
//! logarithm:
//!
//! ```
//! use eqn_algebra::field::fraction::{Frac, Fraction};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::integration::RationalIntegral;
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//!
//! fn function(numerator: &str, denominator: &str) -> Frac<UnivariateRing<Rationals>> {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! let double_pole = RationalIntegral::of(function("1", "x^2"));
//! assert_eq!(double_pole.to_string(), "-1/x");
//!
//! let logarithm = RationalIntegral::of(function("2 x + 1", "x^2 + x + 1"));
//! assert_eq!(logarithm.to_string(), "log(x^2 + x + 1)");
//! assert!(logarithm.is_complete());
//! ```
//!
//! Where the residues are not rational the integral is not complete over
//! the rationals, and the logarithms that remain are over the algebraic
//! numbers. Whatever the case, differentiating gives back the integrand:
//!
//! ```
//! use eqn_algebra::field::fraction::{Frac, Fraction};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::integration::RationalIntegral;
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//!
//! fn function(numerator: &str, denominator: &str) -> Frac<UnivariateRing<Rationals>> {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! let f = function("1", "x^2 + 1");
//! let integral = RationalIntegral::of(f.clone());
//!
//! assert!(!integral.is_complete());
//! assert_eq!(integral.algebraic_logarithms().len(), 2);
//! assert_eq!(integral.derivative(), f);
//! ```
//!
//! # See also
//!
//! - [`crate::factor`]: the factoring of the denominator that this module
//!   relies on.
//! - [`crate::algebraic`]: the constants that complete an integral.
//! - [`crate::kovacic`]: Liouvillian solutions, which are exponentials of
//!   integrals of this kind.
//! - `eqn_analysis::integral`: integration from expressions, which calls this
//!   module for rational integrands.

use std::fmt;

use eqn_algebra::differential::DifferentialRing;
use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::SemiRing;
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_core::quotient::Quotient;
use eqn_parser::{Ast, Grammar, ToAst};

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

impl RationalIntegral {
    /// `f` as a syntax tree: the numerator over the denominator, or the
    /// numerator alone over the denominator one.
    fn function_ast(f: &Function) -> Ast {
        let fraction = f.representative();
        match fraction.denominator() == &Polynomials::one() {
            true => fraction.numerator().to_ast(),
            false => Ast::infix(
                "/",
                fraction.numerator().to_ast(),
                fraction.denominator().to_ast(),
            ),
        }
    }

    /// `x - a` as a syntax tree, written `x + b` when `a = -b` prints
    /// with a leading minus sign.
    fn shifted_ast(a: &Algebraic) -> Ast {
        let x = Ast::Ident("x".to_owned());
        if a == &Algebraic::zero() {
            return x;
        }
        match a.to_string().starts_with('-') {
            true => Ast::infix("+", x, a.clone().negative().to_ast()),
            false => Ast::infix("-", x, a.to_ast()),
        }
    }

    /// The terms `c \log(argument)` of the antiderivative after the
    /// rational part: those of `logarithms`, then those of
    /// `algebraic_logarithms`.
    fn logarithm_terms(&self) -> Vec<(Algebraic, Ast)> {
        let rational = self
            .logarithms
            .iter()
            .map(|(c, v)| (Algebraic::from(c.clone()), v.to_ast()));
        let algebraic = self
            .algebraic_logarithms()
            .into_iter()
            .map(|(c, a)| (c, Self::shifted_ast(&a)));
        rational.chain(algebraic).collect()
    }
}

/// The whole antiderivative as a sum: the rational part, then the terms
/// `c*log(v)`, with what `remainder` leaves integrated by
/// [`algebraic_logarithms`](RationalIntegral::algebraic_logarithms).
impl ToAst for RationalIntegral {
    fn notation() -> anyhow::Result<Grammar> {
        Algebraic::notation()
    }

    fn to_ast(&self) -> Ast {
        let mut sum = match self.rational == Functions::zero() {
            true => None,
            false => Some(Self::function_ast(&self.rational)),
        };
        for (coefficient, argument) in self.logarithm_terms() {
            let logarithm = Ast::Call("log".to_owned(), vec![argument]);
            // NOTE: a coefficient that prints with a leading minus sign is
            // subtracted with the sign flipped: `x - 1/2*log(x)`.
            let negative = coefficient.to_string().starts_with('-');
            let magnitude = match negative {
                true => coefficient.clone().negative(),
                false => coefficient.clone(),
            };
            let term = match magnitude == Algebraic::one() {
                true => logarithm.clone(),
                false => Ast::infix("*", magnitude.to_ast(), logarithm.clone()),
            };
            sum = Some(match (sum, negative) {
                (Some(sum), true) => Ast::infix("-", sum, term),
                (Some(sum), false) => Ast::infix("+", sum, term),
                (None, false) => term,
                (None, true) if magnitude == Algebraic::one() => Ast::prefixed("-", logarithm),
                (None, true) => Ast::infix("*", coefficient.to_ast(), logarithm),
            });
        }
        sum.unwrap_or_else(|| Ast::Number("0".to_owned()))
    }
}

/// The syntax of [`ToAst`]: `-1/x + 2*log(x - 1) + 1/2*i*log(x + i)`.
impl fmt::Display for RationalIntegral {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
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

    #[test]
    fn integrals_print_as_a_rational_part_and_logarithms() {
        let printed = |numerator: &str, denominator: &str| {
            RationalIntegral::of(function(numerator, denominator)).to_string()
        };
        assert_eq!(printed("0", "1"), "0");
        assert_eq!(
            printed("1", "x^2 - 2 x + 2"),
            "1/2*i*log(x - (1 - i)) - 1/2*i*log(x - (1 + i))"
        );
        assert_eq!(
            printed("x^3", "x^2 + x + 1"),
            "1/2*x^2 - x + 1/3*sqrt(3)*i*log(x + (1/2 + 1/2*sqrt(3)*i)) - 1/3*sqrt(3)*i*log(x + (1/2 - 1/2*sqrt(3)*i))"
        );
        assert_eq!(printed("3 x^2 + 1", "1"), "x^3 + x");
        assert_eq!(printed("1", "x"), "log(x)");
        assert_eq!(printed("1", "x^2"), "-1/x");
        assert_eq!(printed("2 x + 1", "x^2 + x + 1"), "log(x^2 + x + 1)");
        assert_eq!(printed("2", "x^2 - 1"), "log(x - 1) - log(x + 1)");
        assert_eq!(
            printed("1", "x^2 + 1"),
            "1/2*i*log(x + i) - 1/2*i*log(x - i)"
        );
        assert_eq!(
            printed("1", "x^2 - 2"),
            "-1/4*sqrt(2)*log(x + sqrt(2)) + 1/4*sqrt(2)*log(x - sqrt(2))"
        );
    }
}
