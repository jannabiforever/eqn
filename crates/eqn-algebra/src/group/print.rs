use std::fmt;

use eqn_parser::{Ast, Grammar, ToAst};

use super::{Group, GroupExpr};
use crate::monoid::MonoidElem;

impl<G: Group> GroupExpr<G>
where
    MonoidElem<G>: fmt::Display,
{
    /// The inverse of `inner`: `-x` in additive notation, `inv(x)`
    /// otherwise.
    fn inverse_ast(inner: &Self) -> Ast {
        match Self::is_additive() {
            true => Ast::prefixed(G::INVERSE_SYMBOL, inner.operand_ast()),
            false => Ast::Call("inv".to_owned(), vec![inner.to_ast()]),
        }
    }

    /// The expression as an operand of the operation, in parentheses when
    /// it is itself an operation that would otherwise flatten into it.
    fn operand_ast(&self) -> Ast {
        match self {
            Self::Op(v) if v.len() > 1 => self.to_ast().grouped(),
            operand => operand.to_ast(),
        }
    }
}

/// The operands joined by [`Monoid::SYMBOL`](crate::monoid::Monoid::SYMBOL),
/// an inverted one after the first by [`Group::INVERSE_SYMBOL`]; inverses
/// elsewhere as `-x` in additive notation and `inv(x)` otherwise, and
/// powers as `x^n`.
impl<G: Group> ToAst for GroupExpr<G>
where
    MonoidElem<G>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn to_ast(&self) -> Ast {
        match self {
            Self::Const(c) => Ast::literal_of(c, "-"),
            Self::Symbol(s) => Ast::Ident(s.name().to_owned()),
            Self::Inv(inner) => Self::inverse_ast(inner),
            Self::Op(v) if v.is_empty() => Ast::literal_of(&G::identity(), "-"),
            Self::Op(v) => {
                let mut operands = v.iter();
                let first = operands.next().expect("the operation is not empty");
                operands.fold(first.operand_ast(), |lhs, operand| match operand {
                    Self::Inv(inner) => Ast::infix(G::INVERSE_SYMBOL, lhs, inner.operand_ast()),
                    operand => Ast::infix(G::SYMBOL, lhs, operand.operand_ast()),
                })
            }
            Self::Pow { base, exponent } => {
                Ast::infix("^", base.to_ast(), Ast::literal_of(exponent, "-"))
            }
        }
    }
}

/// The source text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<G: Group> fmt::Display for GroupExpr<G>
where
    MonoidElem<G>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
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
