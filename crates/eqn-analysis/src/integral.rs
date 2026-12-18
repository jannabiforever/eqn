use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::quotient::Quotient;
use eqn_core::rewriter::{Expression, Rewriter};
use eqn_core::set::Z;
use eqn_core::symbol::Symbol;
use eqn_poly::integration::RationalIntegral;
use eqn_poly::univariate::{Univariate, UnivariateRing};

use crate::rewriter::ElementaryRewriter;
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

    /// The integral of a rational function as an expression in `x`: its
    /// rational part, its logarithms, and an unevaluated integral of what
    /// is left.
    fn of_rational_integral(integral: &RationalIntegral, x: &Variable) -> Self {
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

    /// The product of `factors`, or the factor itself when there is one.
    fn product_of(mut factors: Vec<Self>) -> Self {
        match factors.len() {
            1 => factors.remove(0),
            _ => Self::Mul(factors),
        }
    }

    /// The exponent `u` and the power `k` when the expression is
    /// `\exp(u)^k`.
    fn as_exponential_power(&self) -> Option<(&Self, isize)> {
        match self {
            Self::Fn(Elementary::Exp, u) => Some((u, 1)),
            Self::Pow { base, exponent } => match &**base {
                Self::Fn(Elementary::Exp, u) => Some((u, *exponent)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The derivative in `x`, when it is free of `x`.
    fn constant_slope(&self, x: &Variable) -> Option<Self> {
        let slope = ElementaryRewriter::new().rewritten_expr(Self::d(x.clone(), self.clone()));
        (!slope.contains_symbol(x)).then_some(slope)
    }

    /// `\int p E \, dx = E \sum_j (-1)^j p^{(j)} / a^{j + 1}` for a
    /// polynomial `p` in `x` and a function `E` with `E' = a E`, where
    /// `a` is free of `x` and not zero.
    fn exponential_polynomial_integral(
        p: Univariate<Rationals>,
        exponential: Self,
        a: &Self,
        x: &Variable,
    ) -> Self {
        let mut terms = Vec::new();
        let mut derivative = p;
        while !derivative.is_zero() {
            // NOTE: a polynomial has fewer derivatives than `isize::MAX`.
            let j = terms.len() as isize;
            let term = Self::Mul(vec![
                Self::of_polynomial(&derivative, x),
                a.clone().pow(-(j + 1)),
            ]);
            terms.push(match j % 2 {
                0 => term,
                _ => Self::Neg(Box::new(term)),
            });
            derivative = derivative.derive();
        }
        Self::Mul(vec![exponential, Self::Add(terms)])
    }

    /// An antiderivative in `x` of the product of `factors`, each of
    /// which holds `x`.
    fn product_integrated(factors: Vec<Self>, x: &Variable) -> Self {
        let zero = Self::Const(Rationals::zero());
        let (exponentials, rest): (Vec<Self>, Vec<Self>) = factors
            .into_iter()
            .partition(|factor| factor.as_exponential_power().is_some());
        if exponentials.is_empty() {
            let integrand = Self::product_of(rest);
            if let Some(rational) = integrand.as_rational_function(x) {
                return Self::of_rational_integral(&RationalIntegral::of(rational), x);
            }
            let (primitive, argument) = match &integrand {
                Self::Fn(Elementary::Sin, u) => (
                    Self::Neg(Box::new(Self::elementary(Elementary::Cos, (**u).clone()))),
                    u,
                ),
                Self::Fn(Elementary::Cos, u) => {
                    (Self::elementary(Elementary::Sin, (**u).clone()), u)
                }
                _ => return Self::integral(x.clone(), integrand),
            };
            return match argument.constant_slope(x) {
                Some(a) if a != zero => Self::Mul(vec![primitive, a.pow(-1)]),
                _ => Self::integral(x.clone(), integrand),
            };
        }
        // NOTE: the exponentials stay the factors they are, so that the
        // rewriter cancels them against the same factors elsewhere.
        let rate = Self::Add(
            exponentials
                .iter()
                .filter_map(Self::as_exponential_power)
                .map(|(u, k)| {
                    Self::Mul(vec![
                        Self::Const(Q::new(Fraction::integral(Z::from(k)))),
                        Self::d(x.clone(), u.clone()),
                    ])
                })
                .collect(),
        );
        let rate = ElementaryRewriter::new().rewritten_expr(rate);
        let polynomial = Self::product_of(rest.clone())
            .as_rational_function(x)
            .map(Quotient::into_representative)
            .filter(|fraction| fraction.denominator().degree() == Some(0));
        match polynomial {
            _ if rate == zero => {
                let mut product = exponentials;
                product.push(Self::product_integrated(rest, x));
                Self::Mul(product)
            }
            Some(fraction) if !rate.contains_symbol(x) => {
                let scale = Rationals::invert(fraction.denominator().coefficients()[0].clone());
                let p = Univariate::new(
                    fraction
                        .numerator()
                        .coefficients()
                        .iter()
                        .map(|c| Rationals::multiply(scale.clone(), c.clone()))
                        .collect(),
                );
                Self::exponential_polynomial_integral(p, Self::product_of(exponentials), &rate, x)
            }
            _ => {
                let mut product = exponentials;
                product.extend(rest);
                Self::integral(x.clone(), Self::product_of(product))
            }
        }
    }

    /// An antiderivative in `x`, by linearity: a sum is integrated term
    /// by term and the factors free of `x` come out of the integral.
    /// What is left of a term is integrated when it is
    ///
    /// - a rational function of `x`, as far as [`RationalIntegral`] goes: its
    ///   rational part, its logarithms with rational coefficients, and an
    ///   unevaluated integral of what is left;
    /// - the sine or the cosine of an argument whose derivative in `x` is free
    ///   of `x`;
    /// - a polynomial in `x` times powers of exponentials whose product `E` has
    ///   `E' = a E` with `a` free of `x`.
    ///
    /// Anything else comes back under an unevaluated integral.
    ///
    /// NOTE: sums and products are read as written, so `x (x + y)`
    /// stays an integral and its expansion `x^2 + x y` does not. The
    /// derivative `a` of an argument is divided by as soon as it is not
    /// the zero expression, whatever its other symbols stand for.
    pub fn integrated(self, x: &Variable) -> Self {
        if let Some(integrand) = self.as_rational_function(x) {
            return Self::of_rational_integral(&RationalIntegral::of(integrand), x);
        }
        match self {
            Self::Add(terms) => {
                Self::Add(terms.into_iter().map(|term| term.integrated(x)).collect())
            }
            Self::Neg(inner) => Self::Neg(Box::new(inner.integrated(x))),
            term => {
                let factors = match term {
                    Self::Mul(factors) => factors,
                    factor => vec![factor],
                };
                let (inner, mut outer): (Vec<Self>, Vec<Self>) = factors
                    .into_iter()
                    .partition(|factor| factor.contains_symbol(x));
                outer.push(Self::product_integrated(inner, x));
                Self::product_of(outer)
            }
        }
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
    fn what_is_outside_the_supported_classes_stays_an_integral() {
        let rewriter = ElementaryRewriter::new();
        for f in [
            "sin(x)^2",
            "exp(x^2)",
            "sin(x^2)",
            "exp(x) / x",
            "x sin(x)",
            "1 / (x + y)",
        ] {
            assert_eq!(
                rewriter.rewritten_expr(rewrite(f).integrated(&x())),
                rewrite(&format!("Int({f}, x)")),
                "{f}"
            );
        }
        assert_eq!(
            expr("(x - x)^-1").integrated(&x()),
            expr("Int((x - x)^-1, x)")
        );
    }

    #[test]
    fn differentiating_an_integral_taken_by_linearity_gives_the_integrand_back() {
        let rewriter = ElementaryRewriter::new();
        for f in [
            "x y",
            "y",
            "sin(y)",
            "2 x y + 1",
            "y / (x^2 + 1) - x^2 exp(y)",
            "sin(x)",
            "y cos(3 x + y)",
            "cos(x y)",
            "exp(2 x)",
            "x^2 exp(x)",
            "(x^3 - x) / exp(2 x)",
            "x exp(x) exp(y)",
            "x exp(x) exp(0 - x)",
            "exp(3 x) / exp(x) + y sin(x)",
            "sin(x) * Int(exp(x^2), x) / sin(x)",
        ] {
            let integrand = rewriter.rewritten_expr(expr(f));
            let integral = integrand.clone().integrated(&x());
            assert_eq!(
                rewriter.rewritten_expr(Expr::d(x(), integral)),
                integrand,
                "{f}"
            );
        }
    }

    #[test]
    fn the_supported_classes_integrate_without_an_integral_left() {
        let rewriter = ElementaryRewriter::new();
        for (f, integral) in [
            ("x y", "x^2 y / 2"),
            ("sin(y)", "x sin(y)"),
            ("sin(2 x)", "0 - cos(2 x) / 2"),
            ("y cos(x y)", "sin(x y)"),
            ("exp(3 x)", "exp(3 x) / 3"),
            ("x exp(x)", "x exp(x) - exp(x)"),
            ("x / exp(x)", "0 - x / exp(x) - 1 / exp(x)"),
        ] {
            assert_eq!(
                rewriter.rewritten_expr(rewrite(f).integrated(&x())),
                rewrite(integral),
                "{f}"
            );
        }
    }

    #[test]
    fn the_integrals_in_an_expression_are_evaluated_where_they_close() {
        let rewriter = ElementaryRewriter::new();
        let evaluated =
            expr("Int(2 x, x) + Int(exp(x^2), x) * Int(1 / x, x)").with_integrals_evaluated();

        assert_eq!(
            rewriter.rewritten_expr(evaluated),
            rewrite("x^2 + Int(exp(x^2), x) * log(x)")
        );
    }
}
