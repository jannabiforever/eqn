use std::fmt;

use eqn_parser::{Ast, Grammar, ToAst};

use super::{Monoid, MonoidElem, MonoidExpr};

/// The operands joined by [`Monoid::SYMBOL`], a nested operation in
/// parentheses; the empty product is the identity.
impl<M> ToAst for MonoidExpr<M>
where
    M: Monoid,
    MonoidElem<M>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn to_ast(&self) -> Ast {
        match self {
            Self::Const(c) => Ast::literal_of(c, "-"),
            Self::Symbol(s) => Ast::Ident(s.name().to_owned()),
            Self::Op(v) if v.is_empty() => Ast::literal_of(&M::identity(), "-"),
            Self::Op(v) => v
                .iter()
                .map(|operand| match operand {
                    Self::Op(inner) if inner.len() > 1 => operand.to_ast().grouped(),
                    operand => operand.to_ast(),
                })
                .reduce(|lhs, rhs| Ast::infix(M::SYMBOL, lhs, rhs))
                .expect("the operation is not empty"),
        }
    }
}

/// The source text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<M> fmt::Display for MonoidExpr<M>
where
    M: Monoid,
    MonoidElem<M>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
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
