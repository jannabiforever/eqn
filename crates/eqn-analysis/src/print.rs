use std::fmt;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::print::plain::Plain;
use eqn_core::print::{Math, ToMath};

use crate::{Elementary, ElementaryExpr};

/// The name a function is called by, which [`FromStr`](std::str::FromStr)
/// reads back.
impl fmt::Display for Elementary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Exp => "exp",
            Self::Log => "log",
            Self::Sin => "sin",
            Self::Cos => "cos",
        })
    }
}

impl<F: Field> ElementaryExpr<F>
where
    RingElem<F>: ToMath,
{
    /// The expression as a factor of a product: `x^-1` after the first
    /// factor is a division by `x`.
    fn factor_math(&self, first: bool) -> Math {
        match self {
            Self::Pow { base, exponent: -1 } if !first => {
                Math::Reciprocal(Box::new(base.to_math()))
            }
            Self::Pow { base, exponent } => {
                Math::Power(Box::new(base.to_math()), Box::new(exponent.to_math()))
            }
            other => other.to_math(),
        }
    }
}

/// Sums, commutative products with divisions, integer powers, the
/// elementary functions applied to their argument, and derivatives. A
/// negative power on its own is a one-factor product, so that a printer may
/// write it as a fraction.
impl<F: Field> ToMath for ElementaryExpr<F>
where
    RingElem<F>: ToMath,
{
    fn to_math(&self) -> Math {
        match self {
            Self::Const(c) => c.to_math(),
            Self::Symbol(s) => s.to_math(),
            Self::Neg(inner) => Math::Neg(Box::new(inner.to_math())),
            Self::Add(v) if v.is_empty() => F::zero().to_math(),
            Self::Mul(v) if v.is_empty() => F::one().to_math(),
            Self::Add(terms) => Math::Sum(terms.iter().map(ToMath::to_math).collect()),
            Self::Mul(factors) => Math::Product {
                factors: factors
                    .iter()
                    .enumerate()
                    .map(|(i, factor)| factor.factor_math(i == 0))
                    .collect(),
                commutative: true,
            },
            Self::Pow { exponent, .. } if *exponent < 0 => Math::Product {
                factors: vec![self.factor_math(true)],
                commutative: true,
            },
            Self::Pow { .. } => self.factor_math(true),
            Self::Fn(kind, arg) => Math::Apply(kind.to_string(), vec![arg.to_math()]),
            Self::D { wrt, inner } => {
                Math::Derivative(Box::new(inner.to_math()), Box::new(wrt.to_math()))
            }
        }
    }
}

/// The [`Plain`] text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<F: Field> fmt::Display for ElementaryExpr<F>
where
    RingElem<F>: ToMath,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_math().write(&Plain, f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_core::print::ToMath;
    use eqn_core::rewriter::Expression;

    use super::*;
    use crate::rewriter::ElementaryRewriter;

    type Expr = ElementaryExpr<(QAdd, QMul)>;

    const PRINTED: [&str; 9] = [
        "x/y",
        "x/y*z",
        "-sin(x)^2 + cos(x)^2",
        "exp(x - 1)*log(x)",
        "D(x^3, x)",
        "1/(x + 1)",
        "x - (y - z)",
        "-(x/y)",
        "2*x - 3",
    ];

    #[test]
    fn printed_expressions_parse_back_to_the_same_tree() {
        for text in PRINTED {
            let expr: Expr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Expr>().unwrap(), expr);
        }
    }

    #[test]
    fn elementary_expressions_render_with_fractions_and_function_names() {
        let latex = |text: &str| text.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(latex("x/y"), "\\frac{x}{y}");
        assert_eq!(latex("-x/(y^2*z)"), "-\\frac{x}{y^{2} z}");
        assert_eq!(latex("1/(x + 1)"), "\\frac{1}{x + 1}");
        assert_eq!(latex("x^-2"), "\\frac{1}{x^{2}}");
        assert_eq!(
            latex("exp(2*x)*sin(theta)^2"),
            "e^{2 x} \\sin\\left(\\theta\\right)^{2}"
        );
        assert_eq!(latex("D(x^3, x)"), "\\frac{d}{d x} x^{3}");
        assert_eq!(latex("D(x + 1, x)"), "\\frac{d}{d x} \\left(x + 1\\right)");
        assert_eq!(latex("x/2 - 3/4"), "\\frac{x}{2} - \\frac{3}{4}");
    }

    #[test]
    fn printed_normal_forms_parse_back_to_the_same_element() {
        let rewriter = ElementaryRewriter::new();
        for text in PRINTED.into_iter().chain(["x/2 + 3/4", "(x + 1)^-2 - x/3"]) {
            let normal = text.parse::<Expr>().unwrap().rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<Expr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }
}
