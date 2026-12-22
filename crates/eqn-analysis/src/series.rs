//! Laurent expansions of elementary functions of one variable over the
//! rationals.
//!
//! [`ElementaryExpr::series`] expands an expression about a rational point
//! in the variable `t = x - a`, as a [`Series`] known up to a term
//! `O(t^N)`. The functions `exp`, `sin`, `cos` and `log` are composed with
//! the expansion of their argument, so the expansion is a Laurent series
//! when it exists over the rationals, and [`SeriesError`] says why not
//! when it does not.
//!
//! # Mental model
//!
//! A function seen through its Taylor or Laurent coefficients at a point:
//! `\sum_n c_n t^n`, with a finite number of known terms and a stated
//! order after which nothing is claimed. The elementary functions are
//! composed through their own series, so the expansion of `\sin(x) / x` is
//! the expansion of `\sin` divided by that of `x`, with the cancellation
//! that division makes.
//!
//! # Why this shape
//!
//! A series over the rationals has rational coefficients or does not exist,
//! so the cases that would need `e` or `\pi` are errors with names, not
//! approximations. A result that quietly rounded would not be the exact
//! coefficient of anything, and the rest of the library does not round.
//!
//! The order is part of the result, as a `O(t^N)` that is carried through
//! every operation and dropped only when the expression is a Laurent
//! polynomial and its expansion is exact. An expression that cancels leading
//! terms is expanded again with more terms, so the order a caller asks for
//! is the order they get when it can be had.
//!
//! # Examples
//!
//! The series of `\exp` about `0` has the inverse factorials as coefficients,
//! and the known terms rebuild a polynomial that approximates it:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::SemiRing;
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::rewriter::ElementaryRewriter;
//! use eqn_core::rewriter::Expression;
//! use eqn_core::symbol::Symbol;
//!
//! type Rationals = (QAdd, QMul);
//! type Expr = ElementaryExpr<Rationals>;
//! let x = Symbol::new("x");
//! let origin = Rationals::zero();
//!
//! let series = "exp(x)"
//!     .parse::<Expr>()
//!     .unwrap()
//!     .series(&x, &origin, 4)
//!     .unwrap();
//! assert_eq!(series.order(), Some(4));
//!
//! let rewriter = ElementaryRewriter::new();
//! assert_eq!(
//!     Expr::from_series(&series, &x, &origin).rewritten(&rewriter),
//!     "1 + x + x^2 / 2 + x^3 / 6"
//!         .parse::<Expr>()
//!         .unwrap()
//!         .rewritten(&rewriter)
//! );
//! ```
//!
//! A pole is a negative power in a Laurent series, and the expansion of a
//! Laurent polynomial is exact, with no order left over:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::SemiRing;
//! use eqn_analysis::ElementaryExpr;
//! use eqn_core::symbol::Symbol;
//!
//! type Rationals = (QAdd, QMul);
//! type Expr = ElementaryExpr<Rationals>;
//!
//! let series = "(x + 1)^2 / x"
//!     .parse::<Expr>()
//!     .unwrap()
//!     .series(&Symbol::new("x"), &Rationals::zero(), 3)
//!     .unwrap();
//! assert_eq!(series.valuation(), Some(-1));
//! assert_eq!(series.order(), None);
//! ```
//!
//! What is not a Laurent series over the rationals is an error that says
//! why:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::SemiRing;
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::series::SeriesError;
//! use eqn_core::symbol::Symbol;
//!
//! type Rationals = (QAdd, QMul);
//! type Expr = ElementaryExpr<Rationals>;
//! let (x, origin) = (Symbol::new("x"), Rationals::zero());
//!
//! // An essential singularity.
//! let essential = "exp(1 / x)".parse::<Expr>().unwrap().series(&x, &origin, 4);
//! assert_eq!(essential, Err(SeriesError::NotLaurent));
//! // The value of `exp` at `1` is not rational.
//! let irrational = "exp(x + 1)".parse::<Expr>().unwrap().series(&x, &origin, 4);
//! assert_eq!(irrational, Err(SeriesError::ConstantOutsideField));
//! ```
//!
//! # See also
//!
//! [`ElementaryExpr::series`] and [`ElementaryExpr::from_series`] for the two
//! directions, and `eqn_algebra::series::Series` for the type of the result
//! and its arithmetic.

use std::fmt;

use eqn_algebra::field::fraction::Fraction;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_algebra::series::Series;
use eqn_core::rewriter::Rewriter;
use eqn_core::set::Z;
use eqn_core::symbol::Symbol;

use crate::rewriter::ElementaryRewriter;
use crate::{Elementary, ElementaryExpr};

type Rationals = (QAdd, QMul);
type Variable = Symbol<<Rationals as SemiRing>::Domain>;

/// Why an expression has no Laurent expansion over the rationals that
/// [`ElementaryExpr::series`] can state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SeriesError {
    /// The expression holds a symbol other than the variable of expansion.
    FreeSymbol(Variable),
    /// The expansion is not a Laurent series: it has a term `\log t`, or
    /// an essential singularity as `e^{1/t}` has.
    NotLaurent,
    /// A coefficient is a value of `exp`, `sin`, `cos` or `log` at a
    /// nonzero rational, or at a rational other than one for `log`, and
    /// that is not rational.
    ConstantOutsideField,
    /// The expression divides by zero.
    DivisionByZero,
    /// The expression holds an integral, which has no expansion here.
    Unsupported,
    /// The precision that was tried did not determine the requested terms.
    Precision,
}

impl fmt::Display for SeriesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FreeSymbol(symbol) => write!(f, "the symbol `{symbol}` is not the variable"),
            Self::NotLaurent => f.write_str("the expansion is not a Laurent series"),
            Self::ConstantOutsideField => f.write_str("a coefficient is not rational"),
            Self::DivisionByZero => f.write_str("division by zero"),
            Self::Unsupported => f.write_str("integrals have no expansion"),
            Self::Precision => f.write_str("the precision tried does not determine the terms"),
        }
    }
}

impl std::error::Error for SeriesError {}

impl Elementary {
    /// The Taylor series at `0` of the function: of `e^y`, `\sin y` and
    /// `\cos y`, and of `\log (1 + y)` for [`Self::Log`], known up to
    /// `O(y^{working + 1})`.
    fn taylor(self, working: isize) -> Series<Rationals> {
        let mut factorial = Z::from(1);
        let coefficients = (0..=working.max(0) as usize)
            .map(|k| {
                if k > 1 {
                    factorial *= Z::from(k);
                }
                let sign = |negative: bool| Z::from(if negative { -1 } else { 1 });
                let (numerator, denominator) = match self {
                    Self::Exp => (Z::from(1), factorial.clone()),
                    Self::Sin if k % 2 == 1 => (sign(k % 4 == 3), factorial.clone()),
                    Self::Cos if k % 2 == 0 => (sign(k % 4 == 2), factorial.clone()),
                    Self::Log if k > 0 => (sign(k % 2 == 0), Z::from(k)),
                    _ => (Z::from(0), Z::from(1)),
                };
                Q::new(Fraction::new(numerator, denominator))
            })
            .collect();
        Series::new(0, coefficients, Some(working.max(0) + 1))
    }

    /// The function applied to a series, `f(g)`.
    ///
    /// `exp`, `sin` and `cos` need `g` to vanish at `0` and have no pole,
    /// and `log` needs `g = 1 + \ldots`, for the constant coefficient of
    /// the result to be rational.
    fn of_series(
        self,
        argument: Series<Rationals>,
        working: isize,
    ) -> Result<Series<Rationals>, SeriesError> {
        if argument.valuation().is_some_and(|v| v < 0) {
            return Err(SeriesError::NotLaurent);
        }
        let constant = argument.coefficient(0).ok_or(SeriesError::Precision)?;
        match self {
            Self::Log => {
                match argument.valuation() {
                    Some(0) => {}
                    Some(_) => return Err(SeriesError::NotLaurent),
                    None if argument.order().is_none() => return Err(SeriesError::NotLaurent),
                    None => return Err(SeriesError::Precision),
                }
                if constant != Rationals::one() {
                    return Err(SeriesError::ConstantOutsideField);
                }
                Ok(self.taylor(working).compose(&(argument - Series::one())))
            }
            _ => {
                if constant != Rationals::zero() {
                    return Err(SeriesError::ConstantOutsideField);
                }
                Ok(self.taylor(working).compose(&argument))
            }
        }
    }
}

impl ElementaryExpr<Rationals> {
    /// The expansion of the expression in `t = x - point`, known up to
    /// `O(t^order)`: a Laurent series in `t` whose coefficients below the
    /// order are exact. An expression that is a Laurent polynomial in
    /// `t` comes back exactly, without a term `O(t^order)`.
    ///
    /// The order is the exponent of the first unknown term, so
    /// `exp(x)` at `0` to order `3` is `1 + x + x^2 / 2 + O(x^3)`.
    ///
    /// # Errors
    ///
    /// [`SeriesError`] when the expression holds another symbol, a
    /// logarithm of a series that has a pole, a zero or a value other
    /// than one at the point, a function of a series with a pole, or a
    /// function whose value at the point is not rational.
    pub fn series(
        &self,
        x: &Variable,
        point: &Q,
        order: isize,
    ) -> Result<Series<Rationals>, SeriesError> {
        let expression = ElementaryRewriter::new().rewritten_expr(self.clone());
        let mut working = order.max(0) + 8;
        // NOTE: cancellation, as in `sin(x) / x`, and poles use up terms,
        // so a series that falls short of the order is expanded again with
        // more terms.
        for _ in 0..6 {
            match expression.expansion(x, point, working) {
                Ok(series) if series.order().is_none_or(|n| n >= order) => {
                    return Ok(match series.order() {
                        None => series,
                        Some(_) => series.truncated(order),
                    });
                }
                Ok(_) | Err(SeriesError::Precision) => working *= 2,
                Err(error) => return Err(error),
            }
        }
        Err(SeriesError::Precision)
    }

    /// The Laurent polynomial `\sum_n c_n (x - point)^n` of the known terms
    /// of the series, as an expression in `x`.
    pub fn from_series(series: &Series<Rationals>, x: &Variable, point: &Q) -> Self {
        let shifted = match *point == Rationals::zero() {
            true => Self::Symbol(x.clone()),
            false => Self::Add(vec![
                Self::Symbol(x.clone()),
                Self::Const(Rationals::negate(point.clone())),
            ]),
        };
        Self::Add(
            series
                .terms()
                .map(|(n, c)| Self::Mul(vec![Self::Const(c.clone()), shifted.clone().pow(n)]))
                .collect(),
        )
    }

    /// The expansion with `working` terms of the functions and of the
    /// inverses.
    fn expansion(
        &self,
        x: &Variable,
        point: &Q,
        working: isize,
    ) -> Result<Series<Rationals>, SeriesError> {
        match self {
            Self::Const(c) => Ok(Series::constant(c.clone())),
            Self::Symbol(s) if s == x => {
                Ok(Series::new(0, vec![point.clone(), Rationals::one()], None))
            }
            Self::Symbol(s) => Err(SeriesError::FreeSymbol(s.clone())),
            Self::Neg(inner) => Ok(-inner.expansion(x, point, working)?),
            Self::Add(terms) => terms.iter().try_fold(Series::zero(), |sum, term| {
                Ok(sum + term.expansion(x, point, working)?)
            }),
            Self::Mul(factors) => factors.iter().try_fold(Series::one(), |product, factor| {
                Ok(product * factor.expansion(x, point, working)?)
            }),
            Self::Pow { base, exponent } => {
                let base = base.expansion(x, point, working)?;
                let base = match *exponent < 0 {
                    false => base,
                    true if base.valuation().is_some() => base.inverse(working),
                    true if base.order().is_none() => return Err(SeriesError::DivisionByZero),
                    true => return Err(SeriesError::Precision),
                };
                Ok(base.pow(exponent.unsigned_abs()))
            }
            Self::Fn(kind, argument) => {
                kind.of_series(argument.expansion(x, point, working)?, working)
            }
            Self::D { .. } | Self::Integral { .. } => Err(SeriesError::Unsupported),
        }
    }
}

#[cfg(test)]
mod tests {

    use super::*;

    type Expr = ElementaryExpr<Rationals>;

    fn q(numerator: i64, denominator: i64) -> Q {
        Q::new(Fraction::new(Z::from(numerator), Z::from(denominator)))
    }

    fn x() -> Variable {
        Symbol::new("x")
    }

    fn expand(src: &str, point: i64, order: isize) -> Result<Series<Rationals>, SeriesError> {
        src.parse::<Expr>()
            .unwrap()
            .series(&x(), &q(point, 1), order)
    }

    /// The coefficients of `t^n` for `n` from `from` below `to`.
    fn coefficients(series: &Series<Rationals>, from: isize, to: isize) -> Vec<Q> {
        (from..to)
            .map(|n| series.coefficient(n).expect("known"))
            .collect()
    }

    fn rationals(values: &[(i64, i64)]) -> Vec<Q> {
        values.iter().map(|&(n, d)| q(n, d)).collect()
    }

    #[test]
    fn the_exponential_is_the_sum_of_inverse_factorials() {
        let series = expand("exp(x)", 0, 6).unwrap();
        assert_eq!(series.order(), Some(6));
        assert_eq!(
            coefficients(&series, 0, 6),
            rationals(&[(1, 1), (1, 1), (1, 2), (1, 6), (1, 24), (1, 120)])
        );
    }

    #[test]
    fn sine_over_x_cancels_the_pole_it_divides_by() {
        let series = expand("sin(x) / x", 0, 6).unwrap();
        assert_eq!(
            coefficients(&series, 0, 6),
            rationals(&[(1, 1), (0, 1), (-1, 6), (0, 1), (1, 120), (0, 1)])
        );
    }

    #[test]
    fn the_reciprocal_of_sine_has_a_simple_pole_at_zero() {
        let series = expand("1 / sin(x)", 0, 5).unwrap();
        assert_eq!(series.valuation(), Some(-1));
        assert_eq!(
            coefficients(&series, -1, 5),
            rationals(&[(1, 1), (0, 1), (1, 6), (0, 1), (7, 360), (0, 1)])
        );
    }

    #[test]
    fn tangent_is_sine_over_cosine() {
        let series = expand("sin(x) / cos(x)", 0, 8).unwrap();
        assert_eq!(
            coefficients(&series, 0, 8),
            rationals(&[
                (0, 1),
                (1, 1),
                (0, 1),
                (1, 3),
                (0, 1),
                (2, 15),
                (0, 1),
                (17, 315)
            ])
        );
    }

    #[test]
    fn the_logarithm_expands_about_one() {
        let series = expand("log(x)", 1, 5).unwrap();
        assert_eq!(
            coefficients(&series, 0, 5),
            rationals(&[(0, 1), (1, 1), (-1, 2), (1, 3), (-1, 4)])
        );
    }

    #[test]
    fn the_variable_is_shifted_to_the_point_of_expansion() {
        let shifted = expand("exp(x - 1)", 1, 6).unwrap();
        assert_eq!(shifted, expand("exp(x)", 0, 6).unwrap());
    }

    #[test]
    fn a_geometric_series_has_the_same_coefficients_everywhere() {
        let series = expand("1 / (1 - x)", 0, 6).unwrap();
        assert_eq!(coefficients(&series, 0, 6), rationals(&[(1, 1); 6]));
    }

    #[test]
    fn a_laurent_polynomial_is_expanded_exactly() {
        let series = expand("(x + 1)^3 / x^2", 0, 4).unwrap();
        assert_eq!(series.order(), None);
        assert_eq!(
            coefficients(&series, -2, 2),
            rationals(&[(1, 1), (3, 1), (3, 1), (1, 1)])
        );
    }

    #[test]
    fn the_exponential_times_its_inverse_is_one_to_the_order() {
        let series = expand("exp(x) exp(-x)", 0, 6).unwrap();
        assert_eq!(
            coefficients(&series, 0, 6),
            rationals(&[(1, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)])
        );
    }

    #[test]
    fn expanding_a_derivative_is_deriving_the_expansion() {
        let order = 7;
        for src in [
            "exp(x) sin(x)",
            "1 / (1 + x)",
            "log(1 + x)",
            "sin(x) / x",
            "exp(sin(x))",
            "cos(x) / (2 + x)",
            "1 / sin(x)",
        ] {
            let function = src.parse::<Expr>().unwrap();
            let derivative = Expr::d(x(), function.clone());
            let expanded = function.series(&x(), &q(0, 1), order).unwrap();
            let expected = expanded.derive();
            let found = derivative.series(&x(), &q(0, 1), order - 1).unwrap();
            let known = found.order().map_or(order - 1, |n| n.min(order - 1));
            assert_eq!(
                found.truncated(known),
                expected.truncated(known),
                "the expansion of D({src}, x)"
            );
        }
    }

    #[test]
    fn the_known_terms_of_an_exact_expansion_rebuild_the_function() {
        let rewriter = ElementaryRewriter::new();
        let polynomial = "(x - 1)^2 x + 3".parse::<Expr>().unwrap();
        let point = q(1, 1);
        let exact = polynomial.series(&x(), &point, 9).unwrap();
        assert_eq!(exact.order(), None);
        assert_eq!(
            rewriter.rewritten_expr(Expr::from_series(&exact, &x(), &point)),
            rewriter.rewritten_expr(polynomial)
        );
    }

    #[test]
    fn a_function_of_a_pole_is_not_a_laurent_series() {
        assert_eq!(expand("exp(1 / x)", 0, 4), Err(SeriesError::NotLaurent));
        assert_eq!(expand("sin(1 / x^2)", 0, 4), Err(SeriesError::NotLaurent));
    }

    #[test]
    fn the_logarithm_of_a_vanishing_series_has_a_logarithmic_term() {
        assert_eq!(expand("log(x)", 0, 4), Err(SeriesError::NotLaurent));
        assert_eq!(expand("log(x^2 + x^3)", 0, 4), Err(SeriesError::NotLaurent));
    }

    #[test]
    fn a_value_that_is_not_rational_is_refused() {
        assert_eq!(
            expand("exp(x + 1)", 0, 4),
            Err(SeriesError::ConstantOutsideField)
        );
        assert_eq!(
            expand("log(2 + x)", 0, 4),
            Err(SeriesError::ConstantOutsideField)
        );
        assert_eq!(
            expand("cos(x)", 1, 4),
            Err(SeriesError::ConstantOutsideField)
        );
    }

    #[test]
    fn another_symbol_is_refused() {
        assert_eq!(
            expand("exp(x y)", 0, 4),
            Err(SeriesError::FreeSymbol(Symbol::new("y")))
        );
    }

    #[test]
    fn an_integral_is_refused() {
        assert_eq!(
            expand("Int(exp(x), x)", 0, 4),
            Err(SeriesError::Unsupported)
        );
    }
}
