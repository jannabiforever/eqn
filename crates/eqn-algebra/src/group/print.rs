use std::fmt;

use eqn_core::print::{Infix, Latex, Operand, Precedence};

use super::{Group, GroupExpr};
use crate::monoid::{MonoidElem, MonoidExpr};

impl<G: Group> GroupExpr<G>
where
    MonoidElem<G>: fmt::Display,
{
    /// How tightly the printed expression binds.
    fn precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => Precedence::of_leaf(&c.to_string()),
            Self::Symbol(_) => Precedence::Atom,
            Self::Inv(_) if G::INVERSE_SYMBOL == "-" => Precedence::Prefix,
            Self::Inv(_) => Precedence::Atom,
            Self::Op(v) if v.is_empty() => Precedence::of_leaf(&G::identity().to_string()),
            Self::Op(v) if v.len() == 1 => v[0].precedence(),
            Self::Op(_) => Precedence::Sum,
            Self::Pow { .. } => Precedence::Power,
        }
    }
}

/// [`Monoid::SYMBOL`](crate::monoid::Monoid::SYMBOL) between the operands,
/// [`Group::INVERSE_SYMBOL`] before an inverted one, and `x^n` for powers,
/// in the syntax [`FromStr`](std::str::FromStr) reads. A lone inverse is
/// `-x` in additive notation and `inv(x)` otherwise.
impl<G: Group> fmt::Display for GroupExpr<G>
where
    MonoidElem<G>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt(f),
            Self::Symbol(s) => s.fmt(f),
            Self::Inv(inner) if G::INVERSE_SYMBOL == "-" => {
                f.write_str("-")?;
                inner
                    .precedence()
                    .write(f, Precedence::Power, inner.as_ref())
            }
            Self::Inv(inner) => write!(f, "inv({inner})"),
            Self::Op(v) if v.is_empty() => G::identity().fmt(f),
            Self::Op(v) => {
                for (i, operand) in v.iter().enumerate() {
                    match operand {
                        Self::Inv(inner) if i > 0 => {
                            Infix(G::INVERSE_SYMBOL).fmt(f)?;
                            inner
                                .precedence()
                                .write(f, Precedence::Prefix, inner.as_ref())?;
                        }
                        _ => {
                            if i > 0 {
                                Infix(G::SYMBOL).fmt(f)?;
                            }
                            operand.precedence().write(f, Precedence::Prefix, operand)?;
                        }
                    }
                }
                Ok(())
            }
            Self::Pow { base, exponent } => {
                base.precedence()
                    .write(f, Precedence::Atom, base.as_ref())?;
                write!(f, "^{exponent}")
            }
        }
    }
}

/// The operands joined by the operation as for a
/// [`MonoidExpr`]; an inverse is `-x` in additive
/// notation and `x^{-1}` otherwise, and powers are superscripts.
impl<G: Group> Latex for GroupExpr<G>
where
    MonoidElem<G>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt_latex(f),
            Self::Symbol(s) => s.fmt_latex(f),
            Self::Inv(inner) if G::SYMBOL == "+" => {
                write!(f, "-{}", Operand(inner.as_ref(), Precedence::Product))
            }
            Self::Inv(inner) => write!(f, "{}^{{-1}}", Operand(inner.as_ref(), Precedence::Atom)),
            Self::Op(v) if v.is_empty() => G::identity().fmt_latex(f),
            Self::Op(v) => {
                let operands = v
                    .iter()
                    .map(|operand| {
                        Operand(operand, MonoidExpr::<G>::latex_operand(G::SYMBOL)).to_string()
                    })
                    .collect();
                f.write_str(&MonoidExpr::<G>::latex_operation(G::SYMBOL, operands))
            }
            Self::Pow { base, exponent } if G::SYMBOL == "+" => {
                write!(
                    f,
                    "{exponent} {}",
                    Operand(base.as_ref(), Precedence::Power)
                )
            }
            Self::Pow { base, exponent } => {
                write!(
                    f,
                    "{}^{{{exponent}}}",
                    Operand(base.as_ref(), Precedence::Atom)
                )
            }
        }
    }

    fn latex_precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => c.latex_precedence(),
            Self::Symbol(_) => Precedence::Atom,
            Self::Inv(_) if G::SYMBOL == "+" => Precedence::Prefix,
            Self::Inv(_) => Precedence::Power,
            Self::Op(v) if v.is_empty() => G::identity().latex_precedence(),
            Self::Op(v) if v.len() == 1 => v[0].latex_precedence(),
            Self::Op(_) if G::SYMBOL == "*" => Precedence::Product,
            Self::Op(_) => Precedence::Sum,
            Self::Pow { exponent, .. } if G::SYMBOL == "+" && *exponent < 0 => Precedence::Prefix,
            Self::Pow { .. } if G::SYMBOL == "+" => Precedence::Product,
            Self::Pow { .. } => Precedence::Power,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::Latex;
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
