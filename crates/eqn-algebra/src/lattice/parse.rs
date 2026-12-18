use std::str::FromStr;

use eqn_core::symbol::Symbol;
use eqn_parser::{Assoc, Ast, FromAst, FromLiteral, Grammar, ParseError, Role};

use super::{Lattice, LatticeElem, LatticeExpr};

/// `a | b` is the join, `a & b` the meet, which binds tighter, and `~a`
/// the complement, whatever symbols the operators of the lattice carry.
/// Chains flatten into one [`LatticeExpr::Join`] or [`LatticeExpr::Meet`];
/// parentheses nest. Prefix `-` exists only to spell negative constants.
impl<L> FromAst for LatticeExpr<L>
where
    L: Lattice,
    LatticeElem<L>: FromLiteral,
{
    fn grammar() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        if let Some(text) = ast.literal("-") {
            return LatticeElem::<L>::from_literal(&text).map(Self::Const);
        }
        match ast {
            Ast::Ident(name) => Ok(Self::Symbol(Symbol::new(name))),
            Ast::Group(inner) => Self::from_ast(*inner),
            Ast::Infix(ref op, ..) => {
                let op = op.clone();
                let operands = ast
                    .operands(|other| (other == op).then_some(false))
                    .into_iter()
                    .map(|(_, operand)| Self::from_ast(operand))
                    .collect::<Result<_, _>>()?;
                Ok(match op.as_str() {
                    Self::JOIN => Self::Join(operands),
                    _ => Self::Meet(operands),
                })
            }
            Ast::Prefix(op, inner) if op == Self::COMPLEMENT => {
                Self::from_ast(*inner).map(Self::complement)
            }
            Ast::Prefix(op, _) | Ast::Postfix(op, _) => Err(ParseError::new(format!(
                "lattice expressions have no `{op}` operator"
            ))),
            Ast::Call(name, _) => Err(ParseError::new(format!("unknown function `{name}`"))),
            Ast::Number(_) => unreachable!("literals are handled above"),
        }
    }
}

impl<L: Lattice> LatticeExpr<L> {
    /// How the join is spelled.
    pub(crate) const JOIN: &'static str = "|";
    /// How the meet is spelled.
    pub(crate) const MEET: &'static str = "&";
    /// How the complement is spelled.
    pub(crate) const COMPLEMENT: &'static str = "~";

    /// The grammar of [`FromAst`], which [`ToAst`](eqn_parser::ToAst)
    /// writes in too. Prefix `-` is a negation, of constants only.
    pub(crate) fn syntax() -> anyhow::Result<Grammar> {
        Grammar::new()
            .infix(Self::JOIN, 1, Assoc::Left)?
            .infix(Self::MEET, 2, Assoc::Left)?
            .prefix(Self::COMPLEMENT, 3)?
            .prefix("-", 3)?
            .role(Self::JOIN, Role::Join)?
            .role(Self::MEET, Role::Meet)?
            .role(Self::COMPLEMENT, Role::Complement)?
            .role("-", Role::Difference)
    }
}

impl<L> FromStr for LatticeExpr<L>
where
    L: Lattice,
    LatticeElem<L>: FromLiteral,
{
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::lattice::{And, Or, Truth, ZMax, ZMin};

    type Expr = LatticeExpr<(Or, And)>;

    fn symbol(name: &str) -> Expr {
        Expr::Symbol(Symbol::new(name))
    }

    fn error(src: &str) -> ParseError {
        src.parse::<Expr>().unwrap_err().downcast().unwrap()
    }

    #[test]
    fn the_meet_binds_tighter_than_the_join_and_the_complement_tightest() {
        assert_eq!(
            "x | ~y & z | 1".parse::<Expr>().unwrap(),
            Expr::Join(vec![
                symbol("x"),
                Expr::Meet(vec![symbol("y").complement(), symbol("z")]),
                Expr::Const(Truth(true)),
            ])
        );
        assert_eq!(
            "~(x | y)".parse::<Expr>().unwrap(),
            symbol("x").join(symbol("y")).complement()
        );
    }

    #[test]
    fn parentheses_nest() {
        assert_eq!(
            "x | (y | z)".parse::<Expr>().unwrap(),
            Expr::Join(vec![
                symbol("x"),
                Expr::Join(vec![symbol("y"), symbol("z")])
            ])
        );
    }

    #[test]
    fn constants_are_elements_of_the_lattice() {
        assert_eq!(
            "x & -3".parse::<LatticeExpr<(ZMax, ZMin)>>().unwrap(),
            LatticeExpr::Meet(vec![
                LatticeExpr::Symbol(Symbol::new("x")),
                LatticeExpr::Const(Z::from(-3))
            ])
        );
        assert!("x | 2".parse::<Expr>().is_err());
    }

    #[test]
    fn rejects_what_a_lattice_cannot_express() {
        assert_eq!(error("x + y"), ParseError::at(2, "unexpected `+`"));
        assert_eq!(
            error("-x"),
            ParseError::new("lattice expressions have no `-` operator")
        );
        assert_eq!(error("f(x)"), ParseError::new("unknown function `f`"));
    }
}
