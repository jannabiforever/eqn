//! Named entry points for rewriting a ring expression through the
//! polynomial it denotes: [`Expand`], [`Collect`] and [`Factor`].
//!
//! # Mental model
//!
//! A [`RingExpr`] is a way of writing an element of a polynomial ring, and
//! the same element has many spellings: `(x + 1)^2`, `x^2 + 2*x + 1` and
//! `x*x + x + x + 1`. Each method here evaluates the expression to its
//! [`Polynomial`], where the spelling is gone, and writes that polynomial
//! back in a chosen form: all products multiplied out, grouped by the powers
//! of one symbol, or split into irreducible factors.
//!
//! # Why this shape
//!
//! Every form is a function of the polynomial, never of the spelling, so two
//! expressions that denote the same polynomial give the same result. Each
//! method exists exactly where its hypothesis holds: expanding needs only a
//! commutative ring, collecting needs the coefficients of a symbol to be
//! compared in an integral domain, and factoring needs the polynomial ring to
//! be a unique factorization domain, so asking for the factors of a
//! polynomial over a ring that cannot factor it does not compile.
//!
//! # Examples
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::manipulate::{Collect, Expand, Factor};
//!
//! type E = RingExpr<(ZAdd, ZMul)>;
//!
//! let e = "(x + 1)^2 - (x - 1)^2 + y*x".parse::<E>().unwrap();
//! assert_eq!(e.expand().to_string(), "x*y + 4*x");
//!
//! let e = "a*x^2 + b*x + c*x^2 + x".parse::<E>().unwrap();
//! assert_eq!(
//!     e.collect(&Symbol::new("x")).to_string(),
//!     "(a + c)*x^2 + (b + 1)*x"
//! );
//!
//! let e = "x^3 - x".parse::<E>().unwrap();
//! assert_eq!(e.factor().to_string(), "x*(x + 1)*(x - 1)");
//! ```
//!
//! A rational function has the same doors, on
//! [`Fraction`](eqn_algebra::field::fraction::Fraction): `cancel` divides
//! out the common factor and `apart` splits what is left into partial
//! fractions.
//!
//! ```
//! use eqn_algebra::field::fraction::Fraction;
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Q = (QAdd, QMul);
//! let poly = |src: &str| Univariate::try_from(src.parse::<Polynomial<Q>>().unwrap()).unwrap();
//!
//! let f = Fraction::<UnivariateRing<Q>>::new(poly("x^2 - 1"), poly("x^2 + 2*x + 1"));
//! assert_eq!(f.cancel().to_string(), "(x - 1)/(x + 1)");
//!
//! let f = Fraction::<UnivariateRing<Q>>::new(poly("1"), poly("x^2 - 1"));
//! assert_eq!(f.apart().to_string(), "(1/2)/(x - 1) - (1/2)/(x + 1)");
//! ```
//!
//! # See also
//!
//! - [`Polynomial`]: the form every method passes through.
//! - [`eqn_algebra::field::fraction::Fraction::cancel`] and
//!   [`eqn_algebra::field::fraction::Fraction::apart`]: the same entry points
//!   for rational functions.

use std::fmt;

use eqn_algebra::ring::domain::{IntegralDomain, UniqueFactorizationDomain};
use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

use crate::{Polynomial, PolynomialRing};

/// Multiplying out: an expression written as a sum of terms, each a
/// coefficient times a product of powers of symbols.
pub trait Expand: Sized {
    /// The expression with every product and power multiplied out and like
    /// terms combined, with terms by descending total degree.
    fn expand(self) -> Self;
}

impl<R: CommutativeRing> Expand for RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    fn expand(self) -> Self {
        Polynomial::from(self).printed()
    }
}

/// Grouping by the powers of one symbol.
pub trait Collect: Sized {
    /// The set the symbols are drawn from.
    type Domain: Set;

    /// The expression as `\sum_k c_k s^k`, with the coefficients `c_k`
    /// expanded polynomials in the other symbols, by descending `k` and
    /// without the zero coefficients.
    fn collect(self, symbol: &Symbol<Self::Domain>) -> Self;
}

impl<R: IntegralDomain> Collect for RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    type Domain = R::Domain;

    fn collect(self, symbol: &Symbol<R::Domain>) -> Self {
        let in_symbol = Polynomial::from(self).in_symbol(symbol);
        let mut terms: Vec<Self> = in_symbol
            .into_coefficients()
            .into_iter()
            .enumerate()
            .rev()
            .filter(|(_, coefficient)| *coefficient != Polynomial::zero())
            .map(|(exponent, coefficient)| {
                let power = match exponent {
                    0 => None,
                    1 => Some(Self::Symbol(symbol.clone())),
                    _ => Some(Self::Pow {
                        base: Box::new(Self::Symbol(symbol.clone())),
                        exponent: std::num::NonZeroUsize::new(exponent).expect("nonzero"),
                    }),
                };
                match power {
                    None => coefficient.printed(),
                    Some(power) if coefficient == Polynomial::one() => power,
                    Some(power) => Self::Mul(vec![coefficient.printed(), power]),
                }
            })
            .collect();
        match terms.len() {
            0 => Self::Const(R::zero()),
            1 => terms.pop().expect("one term"),
            _ => Self::Add(
                terms
                    .into_iter()
                    .enumerate()
                    .map(|(i, term)| {
                        if i == 0 {
                            term
                        } else {
                            Polynomial::<R>::subtracted(term)
                        }
                    })
                    .collect(),
            ),
        }
    }
}

/// Splitting into irreducible factors.
pub trait Factor: Sized {
    /// The expression as a unit times a product of powers of irreducible
    /// polynomials, the factors expanded and ordered by degree. Zero is its
    /// own factorization.
    fn factor(self) -> Self;
}

impl<R> Factor for RingExpr<R>
where
    R: CommutativeRing,
    PolynomialRing<R>: UniqueFactorizationDomain<Domain = Polynomial<R>>,
    RingElem<R>: fmt::Display,
{
    fn factor(self) -> Self {
        let polynomial = Polynomial::from(self);
        if polynomial == Polynomial::zero() {
            return Self::Const(R::zero());
        }
        let factorization = PolynomialRing::<R>::factor(polynomial);
        let mut irreducibles = factorization.factors;
        irreducibles.sort_by_cached_key(|(p, _)| (p.total_degree(), p.to_string()));
        let minus_one = Polynomial::constant(R::negate(R::one()));
        let negative = factorization.unit == minus_one;
        let unit = (!negative && factorization.unit != Polynomial::one())
            .then(|| factorization.unit.printed());
        let mut factors: Vec<Self> = unit
            .into_iter()
            .chain(
                irreducibles
                    .into_iter()
                    .map(|(p, multiplicity)| match multiplicity.get() {
                        1 => p.printed(),
                        _ => Self::Pow {
                            base: Box::new(p.printed()),
                            exponent: multiplicity,
                        },
                    }),
            )
            .collect();
        let product = match factors.len() {
            0 => Self::Const(R::one()),
            1 => factors.pop().expect("one factor"),
            _ => Self::Mul(factors),
        };
        match negative {
            true => Self::Neg(Box::new(product)),
            false => product,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{QAdd, QMul, ZAdd, ZMul};

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Rationals = (QAdd, QMul);

    fn z(src: &str) -> RingExpr<Integers> {
        src.parse().unwrap()
    }

    fn polynomial(src: &str) -> Polynomial<Integers> {
        src.parse().unwrap()
    }

    #[test]
    fn expanding_gives_the_same_polynomial_as_the_expression() {
        for src in [
            "(x + 1)^3",
            "(x - y)*(x + y) - x^2",
            "2*(x + 3)^2 - 18",
            "(x + 1)*(x^2 - x + 1) - x^3",
            "0*x",
        ] {
            let expanded = z(src).expand();
            assert_eq!(Polynomial::from(expanded), polynomial(src), "{src}");
        }
    }

    #[test]
    fn expanding_multiplies_out_a_product_of_sums() {
        assert_eq!(z("(x + 1)*(x - 1)").expand().to_string(), "x^2 - 1");
        assert_eq!(z("(x + y)^2").expand().to_string(), "x^2 + 2*x*y + y^2");
    }

    #[test]
    fn expanding_is_idempotent() {
        let once = z("(x + 2*y)^3 - (x - y)*(x + y)").expand();
        assert_eq!(once.clone().expand(), once);
    }

    #[test]
    fn collecting_groups_terms_by_the_power_of_the_symbol() {
        let x = Symbol::new("x");
        assert_eq!(
            z("a*x^2 + b*x + c*x^2 + x").collect(&x).to_string(),
            "(a + c)*x^2 + (b + 1)*x"
        );
        assert_eq!(
            z("x*y + x + y + 1").collect(&x).to_string(),
            "(y + 1)*x + (y + 1)"
        );
    }

    #[test]
    fn collecting_keeps_the_polynomial() {
        let x = Symbol::new("x");
        for src in ["a*x^2 + b*x + c*x^2 + x", "(x + y)^3", "5", "0", "x - x"] {
            assert_eq!(
                Polynomial::from(z(src).collect(&x)),
                polynomial(src),
                "{src}"
            );
        }
    }

    #[test]
    fn collecting_in_a_symbol_that_does_not_occur_gives_the_expansion() {
        let w = Symbol::new("w");
        assert_eq!(z("(x + 1)^2").collect(&w), z("(x + 1)^2").expand());
    }

    #[test]
    fn factoring_splits_a_polynomial_into_irreducibles() {
        assert_eq!(z("x^2 - 1").factor().to_string(), "(x + 1)*(x - 1)");
        assert_eq!(z("x^2 + 2*x + 1").factor().to_string(), "(x + 1)^2");
        assert_eq!(z("x^2 + 1").factor().to_string(), "x^2 + 1");
        assert_eq!(z("x^2 - y^2").factor().to_string(), "(x + y)*(x - y)");
    }

    #[test]
    fn factoring_keeps_the_content_and_the_sign() {
        assert_eq!(z("2*x + 2").factor().to_string(), "2*(x + 1)");
        assert_eq!(z("-x - 1").factor().to_string(), "-(x + 1)");
        assert_eq!(z("0").factor().to_string(), "0");
        assert_eq!(z("7").factor().to_string(), "7");
    }

    #[test]
    fn factoring_keeps_the_polynomial() {
        for src in [
            "x^4 - 1",
            "6*x^2 - 6",
            "x^3 - 3*x*y^2 + y^3 - x",
            "-4*x^2*y",
        ] {
            assert_eq!(Polynomial::from(z(src).factor()), polynomial(src), "{src}");
        }
    }

    #[test]
    fn factoring_depends_on_the_coefficients() {
        let src = "x^2 + 1";
        assert_eq!(z(src).factor().to_string(), "x^2 + 1");
        let over_f5 = src.parse::<RingExpr<PrimeField<5>>>().unwrap();
        assert_eq!(over_f5.factor().to_string(), "(x + 2)*(x + 3)");
    }

    #[test]
    fn factoring_over_the_rationals_scales_by_a_unit() {
        let over_q = "2*x^2 - 2".parse::<RingExpr<Rationals>>().unwrap();
        assert_eq!(over_q.factor().to_string(), "2*(x + 1)*(x - 1)");
    }
}
