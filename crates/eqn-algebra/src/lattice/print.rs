use std::fmt;

use eqn_parser::{Ast, Grammar, ToAst};

use super::{Lattice, LatticeElem, LatticeExpr};

/// The operands of a join joined by `|` and of a meet by `&`, a nested
/// operation of the same kind in parentheses, and the complement as a
/// prefix `~`.
impl<L> ToAst for LatticeExpr<L>
where
    L: Lattice,
    LatticeElem<L>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn to_ast(&self) -> Ast {
        let chain = |operands: &[Self], symbol: &str, nested: fn(&Self) -> bool| {
            operands
                .iter()
                .map(|operand| match nested(operand) {
                    true => operand.to_ast().grouped(),
                    false => operand.to_ast(),
                })
                .reduce(|lhs, rhs| Ast::infix(symbol, lhs, rhs))
                .expect("an operation has operands")
        };
        match self {
            Self::Const(c) => Ast::literal_of(c, "-"),
            Self::Symbol(s) => Ast::Ident(s.name().to_owned()),
            Self::Join(operands) => chain(operands, Self::JOIN, |operand| {
                matches!(operand, Self::Join(_))
            }),
            Self::Meet(operands) => chain(operands, Self::MEET, |operand| {
                matches!(operand, Self::Meet(_))
            }),
            Self::Complement(inner) => Ast::prefixed(Self::COMPLEMENT, inner.to_ast()),
        }
    }
}

/// The source text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<L> fmt::Display for LatticeExpr<L>
where
    L: Lattice,
    LatticeElem<L>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lattice::{And, Or};

    type Expr = LatticeExpr<(Or, And)>;

    #[test]
    fn printed_expressions_parse_back_to_the_same_tree() {
        for text in [
            "x | y & z",
            "(x | y) & z",
            "x | (y | z)",
            "x & (y & z)",
            "~x & ~(y | 0)",
            "~~x | 1",
            "~(x & y) | z",
        ] {
            let expr: Expr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Expr>().unwrap(), expr);
        }
    }
}
