use std::fmt;

use eqn_core::print::{Infix, Precedence};

use super::{Monoid, MonoidElem, MonoidExpr};

impl<M: Monoid> MonoidExpr<M>
where
    MonoidElem<M>: fmt::Display,
{
    /// How tightly the printed expression binds.
    fn precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => Precedence::of_leaf(&c.to_string()),
            Self::Symbol(_) => Precedence::Atom,
            Self::Op(v) if v.is_empty() => Precedence::of_leaf(&M::identity().to_string()),
            Self::Op(v) if v.len() == 1 => v[0].precedence(),
            Self::Op(_) => Precedence::Sum,
        }
    }
}

/// [`Monoid::SYMBOL`] between the operands, in the syntax
/// [`FromStr`](std::str::FromStr) reads; the empty product is the identity.
impl<M: Monoid> fmt::Display for MonoidExpr<M>
where
    MonoidElem<M>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt(f),
            Self::Symbol(s) => s.fmt(f),
            Self::Op(v) if v.is_empty() => M::identity().fmt(f),
            Self::Op(v) => {
                for (i, operand) in v.iter().enumerate() {
                    if i > 0 {
                        Infix(M::SYMBOL).fmt(f)?;
                    }
                    operand.precedence().write(f, Precedence::Prefix, operand)?;
                }
                Ok(())
            }
        }
    }
}

#[cfg(test)]
mod tests {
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
    fn the_empty_product_prints_as_the_identity() {
        assert_eq!(Expr::Op(vec![]).to_string(), "0");
    }
}
