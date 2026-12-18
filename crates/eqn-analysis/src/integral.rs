use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::quotient::Quotient;
use eqn_core::rewriter::Expression;
use eqn_core::symbol::Symbol;
use eqn_poly::integration::RationalIntegral;
use eqn_poly::univariate::{Univariate, UnivariateRing};

use crate::{Elementary, ElementaryExpr};

type Rationals = (QAdd, QMul);
type Functions = FractionField<UnivariateRing<Rationals>>;
type Function = Frac<UnivariateRing<Rationals>>;
type Variable = Symbol<<Rationals as SemiRing>::Domain>;

impl ElementaryExpr<Rationals> {
    /// The rational function of `x` that the expression is, when it is
    /// built from `x` and constants by the field operations. `None` when
    /// it holds another symbol, a function, a derivative or an integral,
    /// or divides by zero.
    pub fn as_rational_function(&self, x: &Variable) -> Option<Function> {
        match self {
            Self::Const(c) => Some(Quotient::new(Fraction::integral(Univariate::constant(
                c.clone(),
            )))),
            Self::Symbol(s) => (s == x).then(|| Quotient::new(Fraction::integral(Univariate::x()))),
            Self::Neg(inner) => inner.as_rational_function(x).map(Functions::negate),
            Self::Add(terms) => terms.iter().try_fold(Functions::zero(), |sum, term| {
                Some(Functions::add(sum, term.as_rational_function(x)?))
            }),
            Self::Mul(factors) => factors
                .iter()
                .try_fold(Functions::one(), |product, factor| {
                    Some(Functions::multiply(
                        product,
                        factor.as_rational_function(x)?,
                    ))
                }),
            Self::Pow { base, exponent } => {
                let base = base.as_rational_function(x)?;
                let base = match *exponent < 0 {
                    true if base == Functions::zero() => return None,
                    true => Functions::invert(base),
                    false => base,
                };
                Some(
                    (0..exponent.unsigned_abs()).fold(Functions::one(), |power, _| {
                        Functions::multiply(power, base.clone())
                    }),
                )
            }
            Self::Fn(..) | Self::D { .. } | Self::Integral { .. } => None,
        }
    }

    /// The polynomial `p` in the variable `x`.
    pub(crate) fn of_polynomial(p: &Univariate<Rationals>, x: &Variable) -> Self {
        Self::Add(
            p.coefficients()
                .iter()
                .enumerate()
                .map(|(k, c)| {
                    // NOTE: degrees of polynomials in memory are far below
                    // `isize::MAX`.
                    let power = Self::Symbol(x.clone()).pow(k as isize);
                    Self::Mul(vec![Self::Const(c.clone()), power])
                })
                .collect(),
        )
    }

    /// The rational function `f` of the variable `x`.
    pub fn of_rational_function(f: &Function, x: &Variable) -> Self {
        let fraction = f.clone().into_representative();
        Self::Mul(vec![
            Self::of_polynomial(fraction.numerator(), x),
            Self::of_polynomial(fraction.denominator(), x).pow(-1),
        ])
    }

    /// An antiderivative in `x`. A rational function of `x` is integrated
    /// as far as [`RationalIntegral`] goes: its rational part, its
    /// logarithms with rational coefficients, and an unevaluated integral
    /// of what is left. Any other expression comes back under an
    /// unevaluated integral.
    pub fn integrated(self, x: &Variable) -> Self {
        let Some(integrand) = self.as_rational_function(x) else {
            return Self::integral(x.clone(), self);
        };
        let integral = RationalIntegral::of(integrand);
        let mut terms = vec![Self::of_rational_function(&integral.rational, x)];
        terms.extend(integral.logarithms.iter().map(|(c, v)| {
            Self::Mul(vec![
                Self::Const(c.clone()),
                Self::elementary(Elementary::Log, Self::of_polynomial(v, x)),
            ])
        }));
        if !integral.is_complete() {
            let left = Self::of_rational_function(&integral.remainder, x);
            terms.push(Self::integral(x.clone(), left));
        }
        Self::Add(terms)
    }

    /// The function `\exp \int u` of `x` for a rational function `u`,
    /// with the integral evaluated as far as [`Self::integrated`] goes:
    /// a solution `y` of `y' = u y`.
    pub fn exponential_of_integral(u: &Function, x: &Variable) -> Self {
        let exponent = Self::of_rational_function(u, x).integrated(x);
        Self::elementary(Elementary::Exp, exponent)
    }

    /// The expression with every unevaluated integral replaced by
    /// [`Self::integrated`] of its integrand, innermost first.
    pub fn with_integrals_evaluated(mut self) -> Self {
        for child in self.children_mut() {
            *child = std::mem::replace(child, Self::Add(Vec::new())).with_integrals_evaluated();
        }
        match self {
            Self::Integral { wrt, inner } => inner.integrated(&wrt),
            other => other,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;
    use eqn_core::print::latex::LatexPrinter;
    use eqn_core::rewriter::Rewriter;

    use super::*;
    use crate::rewriter::ElementaryRewriter;

    type Expr = ElementaryExpr<Rationals>;

    fn expr(src: &str) -> Expr {
        src.parse().unwrap()
    }

    fn rewrite(src: &str) -> Expr {
        ElementaryRewriter::new().rewritten_expr(expr(src))
    }

    fn x() -> Variable {
        Symbol::new("x")
    }

    #[test]
    fn the_derivative_of_an_integral_is_the_integrand() {
        for f in ["x^2", "sin(x) y", "exp(x^2)", "log(x) / x", "x / (x^2 + 1)"] {
            assert_eq!(rewrite(&format!("D(Int({f}, x), x)")), rewrite(f), "{f}");
        }
    }

    #[test]
    fn the_exponential_of_an_integral_has_the_integrand_as_logarithmic_derivative() {
        for src in ["1", "2 * x^-1", "x", "x^2 + 1", "-1 * x^-2", "(x^2 - 2)^-1"] {
            let u = expr(src).as_rational_function(&x()).unwrap();
            let y = Expr::exponential_of_integral(&u, &x());
            let slope = ElementaryRewriter::new().rewritten_expr(Expr::d(x(), y.clone()));
            let expected = Expr::Mul(vec![Expr::of_rational_function(&u, &x()), y]);
            assert_eq!(
                slope,
                ElementaryRewriter::new().rewritten_expr(expected),
                "{src}"
            );
        }
    }

    #[test]
    fn differentiation_in_another_variable_passes_under_the_integral() {
        assert_eq!(
            rewrite("D(Int(sin(x y), x), y)"),
            rewrite("Int(D(sin(x y), y), x)")
        );
        assert_eq!(rewrite("D(Int(exp(x), x), y)"), expr("0"));
    }

    #[test]
    fn an_integral_survives_rewriting_with_its_integrand_normalized() {
        assert_eq!(rewrite("Int(x + x, x)"), rewrite("Int(2 x, x)"));
        assert_eq!(
            rewrite("Int(exp(x), x) + Int(exp(x), x)"),
            rewrite("2 Int(exp(x), x)")
        );
        assert_eq!(rewrite("Int(x - x, x)"), expr("0"));
        assert_ne!(rewrite("Int(exp(x), x)"), rewrite("Int(exp(x), y)"));
    }

    #[test]
    fn an_integral_prints_as_it_parses() {
        let integral = expr("2 * Int(sin(x), x) + 1");

        assert_eq!(integral.to_string().parse::<Expr>().unwrap(), integral);
        assert_eq!(
            expr("Int(sin(x), x)")
                .to_math()
                .printed(&LatexPrinter::default()),
            "\\int \\sin\\left(x\\right) \\, d x"
        );
    }

    #[test]
    fn differentiating_the_integral_of_a_rational_function_gives_it_back() {
        for f in [
            "3 x^2 + 1",
            "1 / x",
            "x / (x^2 + 1)^2",
            "(x^5 + 2) / (x^2 - 1)",
            "1 / (x^2 + 1)",
            "(x^4 + 1) / (x^3 (x - 1)^2 (x^2 + 2))",
        ] {
            let integrand = expr(f);
            let derivative = ElementaryRewriter::new()
                .rewritten_expr(integrand.clone().integrated(&x()).derivative(&x()));
            assert_eq!(
                derivative.as_rational_function(&x()),
                integrand.as_rational_function(&x()),
                "{f}"
            );
        }
    }

    #[test]
    fn the_reciprocal_integrates_to_the_logarithm() {
        let rewriter = ElementaryRewriter::new();

        assert_eq!(
            rewriter.rewritten_expr(expr("1 / x").integrated(&x())),
            rewrite("log(x)")
        );
        assert_eq!(
            rewriter.rewritten_expr(expr("3 x^2 + 1 / x^2").integrated(&x())),
            rewrite("x^3 - 1 / x")
        );
    }

    #[test]
    fn what_is_not_rational_in_the_variable_stays_an_integral() {
        assert_eq!(expr("sin(x)").integrated(&x()), expr("Int(sin(x), x)"));
        assert_eq!(expr("x y").integrated(&x()), expr("Int(x y, x)"));
        assert_eq!(
            expr("1 / (x - x)").integrated(&x()),
            expr("Int(1 / (x - x), x)")
        );
    }

    #[test]
    fn the_integrals_in_an_expression_are_evaluated_where_they_close() {
        let rewriter = ElementaryRewriter::new();
        let evaluated =
            expr("Int(2 x, x) + Int(exp(x), x) * Int(1 / x, x)").with_integrals_evaluated();

        assert_eq!(
            rewriter.rewritten_expr(evaluated),
            rewrite("x^2 + Int(exp(x), x) * log(x)")
        );
    }
}
