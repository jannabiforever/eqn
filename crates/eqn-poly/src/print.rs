use std::fmt;

use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_parser::{Ast, Grammar, ToAst};

use crate::univariate::Univariate;
use crate::{Monomial, Polynomial};

impl<D: eqn_core::set::Set> Monomial<D> {
    /// The total degree: the sum of the exponents.
    fn degree(&self) -> usize {
        self.0.values().map(|e| e.get()).sum()
    }
}

impl<R: CommutativeRing> Polynomial<R> {
    /// The largest total degree of a term, zero for a constant.
    pub(crate) fn total_degree(&self) -> usize {
        self.terms.keys().map(Monomial::degree).max().unwrap_or(0)
    }

    /// The polynomial as the ring expression it prints as: terms by
    /// descending total degree, ties broken by [`Monomial::lex_cmp`], each a
    /// coefficient (left out when it is one) times powers of symbols (`x`
    /// for `x^1`), and the constant term last. A coefficient that prints
    /// with a minus sign, other than on the first term, is subtracted as
    /// its negation: `x - 2*y` rather than `x + -2*y`.
    pub(crate) fn printed(&self) -> RingExpr<R>
    where
        RingElem<R>: fmt::Display,
    {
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
            _ => RingExpr::Add(
                sum.into_iter()
                    .enumerate()
                    .map(|(i, term)| if i == 0 { term } else { Self::subtracted(term) })
                    .collect(),
            ),
        }
    }

    /// `term`, as the negation of its magnitude when its coefficient prints
    /// with a minus sign.
    pub(crate) fn subtracted(term: RingExpr<R>) -> RingExpr<R>
    where
        RingElem<R>: fmt::Display,
    {
        let negated = |c: &RingElem<R>| {
            let magnitude = R::negate(c.clone());
            (c.to_string() == format!("-{magnitude}")).then_some(magnitude)
        };
        match term {
            RingExpr::Const(c) => match negated(&c) {
                Some(magnitude) => RingExpr::Neg(Box::new(RingExpr::Const(magnitude))),
                None => RingExpr::Const(c),
            },
            RingExpr::Mul(mut factors) => {
                let magnitude = match factors.first() {
                    Some(RingExpr::Const(c)) => negated(c),
                    _ => None,
                };
                match magnitude {
                    Some(magnitude) => {
                        if magnitude == R::one() {
                            factors.remove(0);
                        } else {
                            factors[0] = RingExpr::Const(magnitude);
                        }
                        let magnitude = match factors.len() {
                            1 => factors.pop().unwrap(),
                            _ => RingExpr::Mul(factors),
                        };
                        RingExpr::Neg(Box::new(magnitude))
                    }
                    None => RingExpr::Mul(factors),
                }
            }
            term => term,
        }
    }
}

/// The terms by descending total degree, as a [`RingExpr`] writes them.
impl<R: CommutativeRing> ToAst for Polynomial<R>
where
    RingElem<R>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        RingExpr::<R>::notation()
    }

    fn to_ast(&self) -> Ast {
        self.printed().to_ast()
    }
}

/// The polynomial in the symbol `x`, highest degree first.
impl<R: CommutativeRing> ToAst for Univariate<R>
where
    RingElem<R>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Polynomial::<R>::notation()
    }

    fn to_ast(&self) -> Ast {
        Polynomial::from(self.clone()).to_ast()
    }
}

/// The sum of its terms in the syntax of [`RingExpr`], highest total degree
/// first: `3*x^2*y - x + 1`.
impl<R: CommutativeRing> fmt::Display for Polynomial<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

/// The polynomial in the symbol `x`, highest degree first.
impl<R: CommutativeRing> fmt::Display for Univariate<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_core::print::ToMath;
    use eqn_core::set::Z;

    use super::*;
    use crate::finite_field::FiniteField;

    type Integers = (ZAdd, ZMul);

    #[test]
    fn a_coefficient_that_is_a_sum_is_one_operand() {
        use eqn_algebra::field::fraction::Fraction;
        use eqn_algebra::number::Q;
        use eqn_algebra::ring::{Ring, SemiRing};

        use crate::algebraic::{Algebraic, AlgebraicNumbers};

        let rational = |n: i64| Algebraic::from(Q::from(Fraction::new(Z::from(n), Z::from(1))));
        let unit = AlgebraicNumbers::add(rational(1), Algebraic::i());
        let conjugate =
            AlgebraicNumbers::add(rational(-1), AlgebraicNumbers::negate(Algebraic::i()));
        let p: Univariate<AlgebraicNumbers> =
            Univariate::new(vec![unit.clone(), conjugate, unit, Algebraic::i()]);

        assert_eq!(p.to_string(), "i*x^3 + (1 + i)*x^2 + (-1 - i)*x + (1 + i)");
    }

    #[test]
    fn a_fraction_of_polynomials_keeps_its_numerator_and_denominator_apart() {
        use eqn_algebra::field::fraction::{Frac, Fraction};
        use eqn_algebra::number::{QAdd, QMul};
        use eqn_core::quotient::Quotient;

        use crate::univariate::UnivariateRing;

        type Rationals = (QAdd, QMul);
        let over_q = |src: &str| {
            Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
        };
        let function = |numerator: &str, denominator: &str| -> Frac<UnivariateRing<Rationals>> {
            Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
        };

        for (numerator, denominator, printed) in [
            ("x + 1", "x^2", "(x + 1)/x^2"),
            ("1", "2*x", "(1/2)/x"),
            ("x", "x - 1", "x/(x - 1)"),
            ("0 - x", "x^2 + 1", "-1*x/(x^2 + 1)"),
            ("3*x^2", "1", "3*x^2"),
            ("2", "x", "2/x"),
        ] {
            assert_eq!(function(numerator, denominator).to_string(), printed);
        }
    }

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
