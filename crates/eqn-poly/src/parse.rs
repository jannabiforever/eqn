use std::str::FromStr;

use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_parser::{Ast, FromAst, FromLiteral, Grammar, ParseError};

use crate::Polynomial;

/// The [`RingExpr`] syntax, read as the polynomial the expression
/// evaluates to.
impl<R> FromAst for Polynomial<R>
where
    R: CommutativeRing,
    RingElem<R>: FromLiteral,
{
    fn grammar() -> anyhow::Result<Grammar> {
        RingExpr::<R>::grammar()
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        RingExpr::<R>::from_ast(ast).map(Self::from)
    }
}

impl<R> FromStr for Polynomial<R>
where
    R: CommutativeRing,
    RingElem<R>: FromLiteral,
{
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};

    use super::*;

    type Rationals = (QAdd, QMul);

    #[test]
    fn a_rational_coefficient_is_written_as_a_quotient_of_numerals() {
        let half = "1/2*x + 1".parse::<Polynomial<Rationals>>().unwrap();
        assert_eq!(half, "(1/2)*x + 1".parse().unwrap());
        assert_eq!(
            "2*x + 4".parse::<Polynomial<Rationals>>().unwrap() * half,
            "x^2 + 4*x + 4".parse().unwrap()
        );
    }

    #[test]
    fn a_polynomial_with_rational_coefficients_reads_back_as_printed() {
        for src in ["-1/2*x^2 + 3/4*x - 5/6", "(1/2)*x*y + 1/3", "x^3 + 1"] {
            let polynomial = src.parse::<Polynomial<Rationals>>().unwrap();
            let printed = RingExpr::from(polynomial.clone()).to_string();
            assert_eq!(
                printed.parse::<Polynomial<Rationals>>().unwrap(),
                polynomial,
                "{src}: {printed}"
            );
        }
    }

    #[test]
    fn dividing_a_symbol_is_not_a_polynomial() {
        assert!("x/2".parse::<Polynomial<Rationals>>().is_err());
        assert!("1/2/3".parse::<Polynomial<Rationals>>().is_err());
    }
}
