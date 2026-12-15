use std::fmt;

use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_core::print::{Latex, Precedence};

use crate::univariate::Univariate;
use crate::{Monomial, Polynomial};

impl<D: eqn_core::set::Set> Monomial<D> {
    /// The total degree: the sum of the exponents.
    fn degree(&self) -> usize {
        self.0.values().map(|e| e.get()).sum()
    }
}

impl<R: CommutativeRing> Polynomial<R> {
    /// The polynomial as the ring expression it prints as: terms by
    /// descending total degree, ties broken by [`Monomial::lex_cmp`], each a
    /// coefficient (left out when it is one) times powers of symbols (`x`
    /// for `x^1`), and the constant term last.
    fn printed(&self) -> RingExpr<R> {
        let mut terms: Vec<_> = self.terms.iter().collect();
        terms.sort_by(|(m, _), (n, _)| n.degree().cmp(&m.degree()).then_with(|| n.lex_cmp(m)));
        let mut sum: Vec<RingExpr<R>> = terms
            .into_iter()
            .map(|(monomial, coefficient)| {
                let powers = monomial.0.iter().map(|(s, &exponent)| {
                    let symbol = RingExpr::Symbol(s.clone());
                    if exponent.get() == 1 {
                        symbol
                    } else {
                        RingExpr::Pow {
                            base: Box::new(symbol),
                            exponent,
                        }
                    }
                });
                let mut factors: Vec<_> = if *coefficient == R::one() {
                    powers.collect()
                } else {
                    std::iter::once(RingExpr::Const(coefficient.clone()))
                        .chain(powers)
                        .collect()
                };
                match factors.len() {
                    1 => factors.pop().unwrap(),
                    _ => RingExpr::Mul(factors),
                }
            })
            .collect();
        if sum.is_empty() || self.constant != R::zero() {
            sum.push(RingExpr::Const(self.constant.clone()));
        }
        match sum.len() {
            1 => sum.pop().unwrap(),
            _ => RingExpr::Add(sum),
        }
    }
}

/// The sum of its terms in the syntax of [`RingExpr`], highest total degree
/// first: `3*x^2*y - x + 1`.
impl<R: CommutativeRing> fmt::Display for Polynomial<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.printed().fmt(f)
    }
}

/// The polynomial in the symbol `x`, highest degree first.
impl<R: CommutativeRing> fmt::Display for Univariate<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Polynomial::from(self.clone()).fmt(f)
    }
}

/// The terms in the order [`Display`](fmt::Display) prints them, rendered
/// as a [`RingExpr`].
impl<R: CommutativeRing> Latex for Polynomial<R>
where
    RingElem<R>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.printed().fmt_latex(f)
    }

    fn latex_precedence(&self) -> Precedence {
        self.printed().latex_precedence()
    }
}

/// The polynomial in the symbol `x`, highest degree first.
impl<R: CommutativeRing> Latex for Univariate<R>
where
    RingElem<R>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Polynomial::from(self.clone()).fmt_latex(f)
    }

    fn latex_precedence(&self) -> Precedence {
        Polynomial::from(self.clone()).latex_precedence()
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_core::set::Z;

    use super::*;
    use crate::finite_field::FiniteField;

    type Integers = (ZAdd, ZMul);

    fn polynomial(text: &str) -> Polynomial<Integers> {
        text.parse::<RingExpr<Integers>>().unwrap().into()
    }

    #[test]
    fn terms_print_by_descending_degree_without_unit_coefficients() {
        assert_eq!(polynomial("1 - x + 3*y*x^2").to_string(), "3*x^2*y - x + 1");
        assert_eq!(polynomial("y^2 + x*y + x^2").to_string(), "x^2 + x*y + y^2");
        assert_eq!(polynomial("x - x").to_string(), "0");
        assert_eq!(polynomial("-2").to_string(), "-2");
    }

    #[test]
    fn a_printed_polynomial_parses_back_to_the_same_polynomial() {
        for text in [
            "1 - x + 3*y*x^2",
            "(x - y)^3",
            "-(x + 1)*(x - 1)",
            "0",
            "x*y*z - 7",
        ] {
            let p = polynomial(text);
            assert_eq!(polynomial(&p.to_string()), p, "{p}");
        }
    }

    #[test]
    fn a_coefficient_equal_to_minus_one_prints_as_a_sign_only_when_it_reads_so() {
        let over_f3: Polynomial<PrimeField<3>> = "x^2 + 2*x + 2".parse().unwrap();
        assert_eq!(over_f3.to_string(), "x^2 + 2*x + 2");
        assert_eq!(polynomial("x^2 - x*y").to_string(), "x^2 - x*y");
    }

    #[test]
    fn a_polynomial_renders_its_printed_terms() {
        assert_eq!(
            polynomial("1 - x + 3*y*x^2").latex().to_string(),
            "3 x^{2} y - x + 1"
        );
        let generator = FiniteField::<2, 3>::generator();
        assert_eq!(
            FiniteField::<2, 3>::pow(generator, 4).latex().to_string(),
            "x^{2} + x"
        );
    }

    #[test]
    fn a_univariate_polynomial_prints_in_x() {
        let p = Univariate::<Integers>::new(vec![Z::from(-1), Z::from(0), Z::from(2)]);
        assert_eq!(p.to_string(), "2*x^2 - 1");
        let generator = FiniteField::<2, 3>::generator();
        assert_eq!(FiniteField::<2, 3>::pow(generator, 3).to_string(), "x + 1");
    }
}
