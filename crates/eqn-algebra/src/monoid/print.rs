use std::fmt;

use eqn_core::print::{Infix, Juxtaposition, Latex, Operand, Precedence, Terms};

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

impl<M: Monoid> MonoidExpr<M> {
    /// The precedence an operand of the operation needs: a term of a sum
    /// may be a product, while operands set side by side or around another
    /// symbol must be powers or tighter.
    pub(crate) fn latex_operand(symbol: &str) -> Precedence {
        if symbol == "+" {
            Precedence::Product
        } else {
            Precedence::Power
        }
    }

    /// The rendered operands joined by the operation: `+` in additive
    /// notation, side by side in multiplicative notation, and the symbol
    /// itself otherwise.
    pub(crate) fn latex_operation(symbol: &str, operands: Vec<String>) -> String {
        match symbol {
            "+" => Terms(operands).to_string(),
            "*" => Juxtaposition(operands).to_string(),
            symbol => operands.join(&format!(" {symbol} ")),
        }
    }
}

/// The operands joined by the operation: `+` in additive notation, side by
/// side in multiplicative notation, and the symbol itself otherwise.
impl<M: Monoid> Latex for MonoidExpr<M>
where
    MonoidElem<M>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt_latex(f),
            Self::Symbol(s) => s.fmt_latex(f),
            Self::Op(v) if v.is_empty() => M::identity().fmt_latex(f),
            Self::Op(v) => {
                let operands = v
                    .iter()
                    .map(|operand| {
                        Operand(operand, MonoidExpr::<M>::latex_operand(M::SYMBOL)).to_string()
                    })
                    .collect();
                f.write_str(&Self::latex_operation(M::SYMBOL, operands))
            }
        }
    }

    fn latex_precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => c.latex_precedence(),
            Self::Symbol(_) => Precedence::Atom,
            Self::Op(v) if v.is_empty() => M::identity().latex_precedence(),
            Self::Op(v) if v.len() == 1 => v[0].latex_precedence(),
            Self::Op(_) if M::SYMBOL == "*" => Precedence::Product,
            Self::Op(_) => Precedence::Sum,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::Latex;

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
