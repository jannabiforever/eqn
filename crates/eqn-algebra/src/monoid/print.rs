use std::fmt;

use eqn_core::print::plain::Plain;
use eqn_core::print::{Math, ToMath};

use super::{Monoid, MonoidElem, MonoidExpr};

/// The operands joined by [`Monoid::SYMBOL`]; the empty product is the
/// identity.
impl<M: Monoid> ToMath for MonoidExpr<M>
where
    MonoidElem<M>: ToMath,
{
    fn to_math(&self) -> Math {
        match self {
            Self::Const(c) => c.to_math(),
            Self::Symbol(s) => s.to_math(),
            Self::Op(v) if v.is_empty() => M::identity().to_math(),
            Self::Op(v) => Math::Operation(
                M::SYMBOL.to_owned(),
                v.iter().map(ToMath::to_math).collect(),
            ),
        }
    }
}

/// The [`Plain`] text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<M: Monoid> fmt::Display for MonoidExpr<M>
where
    MonoidElem<M>: ToMath,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_math().write(&Plain, f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;

    use super::*;
    use crate::number::ZAdd;

    type Expr = MonoidExpr<(ZAdd,)>;

    #[test]
    fn printed_expressions_parse_back_to_the_same_tree() {
        for text in [
            "x + 1 + y",
            "x + (y + 2)",
            "-2 + x",
            "x + -2",
            "(x + y) + z",
        ] {
            let expr: Expr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Expr>().unwrap(), expr);
        }
    }

    #[test]
    fn an_additive_monoid_renders_as_a_sum() {
        let expr: Expr = "x + -2 + (y + 1)".parse().unwrap();
        assert_eq!(expr.latex().to_string(), "x - 2 + \\left(y + 1\\right)");
    }

    #[test]
    fn the_empty_product_prints_as_the_identity() {
        assert_eq!(Expr::Op(vec![]).to_string(), "0");
    }
}
