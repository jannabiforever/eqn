use std::fmt;

use eqn_core::print::plain::Plain;
use eqn_core::print::{Math, ToMath};

use super::{Group, GroupExpr};
use crate::monoid::MonoidElem;

/// In additive notation (the operation spelled `+`) a sum, with inverses as
/// negations and powers as multiples; otherwise a product, with inverses as
/// inverses and powers as powers.
impl<G: Group> ToMath for GroupExpr<G>
where
    MonoidElem<G>: ToMath,
{
    fn to_math(&self) -> Math {
        let additive = G::SYMBOL == "+";
        match self {
            Self::Const(c) => c.to_math(),
            Self::Symbol(s) => s.to_math(),
            Self::Inv(inner) if additive => Math::Neg(Box::new(inner.to_math())),
            Self::Inv(inner) => Math::Inverse(Box::new(inner.to_math())),
            Self::Op(v) if v.is_empty() => G::identity().to_math(),
            Self::Op(v) => {
                let operands = v.iter().map(ToMath::to_math).collect();
                match G::SYMBOL {
                    "+" => Math::Sum(operands),
                    "*" => Math::Product {
                        factors: operands,
                        commutative: false,
                    },
                    symbol => Math::Operation(symbol.to_owned(), operands),
                }
            }
            Self::Pow { base, exponent } if additive => {
                Math::Multiple(Box::new(base.to_math()), Box::new(exponent.to_math()))
            }
            Self::Pow { base, exponent } => {
                Math::Power(Box::new(base.to_math()), Box::new(exponent.to_math()))
            }
        }
    }
}

/// The [`Plain`] text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<G: Group> fmt::Display for GroupExpr<G>
where
    MonoidElem<G>: ToMath,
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
    use crate::field::FpMul;
    use crate::group::rewriter::AbelianGroupRewriter;
    use crate::number::ZAdd;

    type Additive = GroupExpr<(ZAdd,)>;
    type Multiplicative = GroupExpr<(FpMul<7>,)>;

    #[test]
    fn printed_additive_expressions_parse_back_to_the_same_tree() {
        for text in [
            "x + y - z",
            "-x",
            "-(x + y)",
            "x - (y - z)",
            "x^2 + y^-1",
            "(-x)^3",
        ] {
            let expr: Additive = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Additive>().unwrap(), expr);
        }
    }

    #[test]
    fn printed_multiplicative_expressions_parse_back_to_the_same_tree() {
        for text in [
            "x*y/z", "inv(x)", "inv(x*y)", "x/(y/z)", "x^2*y^-1", "inv(x)^3",
        ] {
            let expr: Multiplicative = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Multiplicative>().unwrap(), expr);
        }
    }

    #[test]
    fn inverses_render_as_negation_or_as_the_power_minus_one() {
        let additive: Additive = "x - (y + z) + y^3".parse().unwrap();
        assert_eq!(
            additive.latex().to_string(),
            "x - \\left(y + z\\right) + 3 y"
        );
        let multiplicative: Multiplicative = "inv(x*y)*z^2/w".parse().unwrap();
        assert_eq!(
            multiplicative.latex().to_string(),
            "\\left(x y\\right)^{-1} z^{2} w^{-1}"
        );
    }

    #[test]
    fn printed_normal_forms_parse_back_to_the_same_element() {
        let rewriter = AbelianGroupRewriter::new();
        for text in ["x + y - x + 3", "-(x + y) + 2", "x^2 - x - x", "-3 + x"] {
            let normal = text.parse::<Additive>().unwrap().rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<Additive>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }
}
