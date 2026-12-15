use std::fmt;

use eqn_core::print::plain::Plain;
use eqn_core::print::{Math, ToMath};

use super::{Ring, RingElem, RingExpr, SemiRing, SemiRingExpr};

/// Sums, products in order and powers. A sum is an
/// [`Operation`](Math::Operation) on `+`, since a semi-ring has no
/// subtraction to write a negative term with; the empty sum is zero and the
/// empty product one.
impl<SR: SemiRing> ToMath for SemiRingExpr<SR>
where
    RingElem<SR>: ToMath,
{
    fn to_math(&self) -> Math {
        match self {
            Self::Const(c) => c.to_math(),
            Self::Symbol(s) => s.to_math(),
            Self::Add(v) if v.is_empty() => SR::zero().to_math(),
            Self::Mul(v) if v.is_empty() => SR::one().to_math(),
            Self::Add(terms) => Math::Operation(
                SR::ADD_SYMBOL.to_owned(),
                terms.iter().map(ToMath::to_math).collect(),
            ),
            Self::Mul(factors) => Math::Product {
                factors: factors.iter().map(ToMath::to_math).collect(),
                commutative: false,
            },
            Self::Pow { base, exponent } => {
                Math::Power(Box::new(base.to_math()), Box::new(exponent.get().to_math()))
            }
        }
    }
}

/// The [`Plain`] text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<SR: SemiRing> fmt::Display for SemiRingExpr<SR>
where
    RingElem<SR>: ToMath,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_math().write(&Plain, f)
    }
}

/// Sums with negated terms, products in order and powers; the empty sum is
/// zero and the empty product one.
impl<R: Ring> ToMath for RingExpr<R>
where
    RingElem<R>: ToMath,
{
    fn to_math(&self) -> Math {
        match self {
            Self::Const(c) => c.to_math(),
            Self::Symbol(s) => s.to_math(),
            Self::Neg(inner) => Math::Neg(Box::new(inner.to_math())),
            Self::Add(v) if v.is_empty() => R::zero().to_math(),
            Self::Mul(v) if v.is_empty() => R::one().to_math(),
            Self::Add(terms) => Math::Sum(terms.iter().map(ToMath::to_math).collect()),
            Self::Mul(factors) => Math::Product {
                factors: factors.iter().map(ToMath::to_math).collect(),
                commutative: false,
            },
            Self::Pow { base, exponent } => {
                Math::Power(Box::new(base.to_math()), Box::new(exponent.get().to_math()))
            }
        }
    }
}

/// The [`Plain`] text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<R: Ring> fmt::Display for RingExpr<R>
where
    RingElem<R>: ToMath,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_math().write(&Plain, f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;
    use eqn_core::rewriter::Expression;

    use super::*;
    use crate::number::{ZAdd, ZMul};
    use crate::ring::rewriter::{CommutativeRingRewriter, SemiRingRewriter};

    type Integers = (ZAdd, ZMul);
    type Expr = RingExpr<Integers>;
    type SemiExpr = SemiRingExpr<Integers>;

    const PRINTED: [&str; 10] = [
        "x + 2*y",
        "x - 3",
        "-x",
        "-(x*y)",
        "(x + y)^2",
        "x*(y + z)",
        "2 - x - y",
        "x*(-3)",
        "(x - y)*(x + y)*3",
        "-(x + 1)^2 + (x^2)^3",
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
    fn printed_normal_forms_parse_back_to_the_same_element() {
        let rewriter = CommutativeRingRewriter::new();
        for text in PRINTED {
            let normal = text.parse::<Expr>().unwrap().rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<Expr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }

    #[test]
    fn negative_coefficients_print_as_subtraction() {
        let rewriter = CommutativeRingRewriter::new();
        let normal = |text: &str| text.parse::<Expr>().unwrap().rewrite(&rewriter).to_string();
        assert_eq!(normal("(x - y)*(x + y)*3"), "3*x^2 - 3*y^2");
        assert_eq!(normal("-(x*y)"), "-x*y");
        assert_eq!(normal("2 - x - y"), "2 - x - y");
    }

    #[test]
    fn ring_expressions_render_with_juxtaposed_products_and_superscripts() {
        let rewriter = CommutativeRingRewriter::new();
        let latex = |text: &str| text.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(latex("x + 2*y"), "x + 2 y");
        assert_eq!(latex("x*(y + z)*3"), "x \\left(y + z\\right) \\cdot 3");
        assert_eq!(
            latex("-(x + 1)^2 + x^10"),
            "-\\left(x + 1\\right)^{2} + x^{10}"
        );
        assert_eq!(latex("x - y*z"), "x - y z");
        assert_eq!(latex("(-x)^2"), "\\left(-x\\right)^{2}");
        let normal = "(x - y)*(x + y)*3"
            .parse::<Expr>()
            .unwrap()
            .rewrite(&rewriter);
        assert_eq!(normal.latex().to_string(), "3 x^{2} - 3 y^{2}");
        let normal = "-(x*y) - 1".parse::<Expr>().unwrap().rewrite(&rewriter);
        assert_eq!(normal.latex().to_string(), "-1 - x y");
    }

    #[test]
    fn empty_sums_and_products_print_as_the_identities() {
        assert_eq!(Expr::Add(vec![]).to_string(), "0");
        assert_eq!(Expr::Mul(vec![]).to_string(), "1");
        assert_eq!(SemiExpr::Add(vec![]).to_string(), "0");
        assert_eq!(SemiExpr::Mul(vec![]).to_string(), "1");
    }

    #[test]
    fn printed_semiring_expressions_parse_back_to_the_same_tree() {
        let rewriter = SemiRingRewriter::new();
        for text in ["x + 2*y", "(x + y)^2", "x*(y + z)*(-3)", "(x*y)^2 + -1"] {
            let expr: SemiExpr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<SemiExpr>().unwrap(), expr);
            let normal = expr.rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<SemiExpr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }
}
