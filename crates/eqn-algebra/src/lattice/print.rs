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
            // NOTE: `~` is not the sign of a literal, so a constant under
            // it needs no parentheses.
            Self::Complement(inner) => {
                Ast::Prefix(Self::COMPLEMENT.to_owned(), Box::new(inner.to_ast()))
            }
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
    use eqn_core::print::ToMath;

    use super::*;
    use crate::lattice::{And, Or, ZMax, ZMin};

    type Expr = LatticeExpr<(Or, And)>;

    #[test]
    fn latex_writes_joins_meets_and_complements_with_their_lattice_symbols() {
        let latex = |src: &str| src.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(latex("x | ~y | z"), "x \\vee \\neg y \\vee z");
        assert_eq!(latex("x & ~~y & 1"), "x \\wedge \\neg \\neg y \\wedge 1");
        assert_eq!(latex("~(x | y)"), "\\neg \\left(x \\vee y\\right)");
    }

    #[test]
    fn latex_groups_a_meet_under_a_join_and_a_join_under_a_meet() {
        let latex = |src: &str| src.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(
            latex("x & y | ~x & z"),
            "\\left(x \\wedge y\\right) \\vee \\left(\\neg x \\wedge z\\right)"
        );
        assert_eq!(latex("(x | y) & z"), "\\left(x \\vee y\\right) \\wedge z");
    }

    #[test]
    fn latex_keeps_the_parentheses_of_a_nested_operation_of_the_same_kind() {
        let latex = |src: &str| src.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(latex("x | (y | z)"), "x \\vee \\left(y \\vee z\\right)");
        assert_eq!(latex("x & (y & z)"), "x \\wedge \\left(y \\wedge z\\right)");
    }

    #[test]
    fn latex_writes_a_negative_constant_with_its_sign() {
        let expr: LatticeExpr<(ZMax, ZMin)> = "x & -3 | 2".parse().unwrap();
        assert_eq!(
            expr.latex().to_string(),
            "\\left(x \\wedge -3\\right) \\vee 2"
        );
    }

    #[test]
    fn printed_expressions_parse_back_to_the_same_tree() {
        for text in [
            "x | y & z",
            "(x | y) & z",
            "x | (y | z)",
            "x & (y & z)",
            "~x & ~(y | 0)",
            "~~x | 1",
            "~0 | x",
            "~(x & y) | z",
        ] {
            let expr: Expr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Expr>().unwrap(), expr);
        }
    }
}
