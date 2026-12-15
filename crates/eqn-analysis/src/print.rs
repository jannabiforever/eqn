use std::fmt;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::print::{Infix, Precedence};

use crate::{Elementary, ElementaryExpr};

/// The name a function is called by, which [`FromStr`](std::str::FromStr)
/// reads back.
impl fmt::Display for Elementary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Exp => "exp",
            Self::Log => "log",
            Self::Sin => "sin",
            Self::Cos => "cos",
        })
    }
}

impl<F: Field> ElementaryExpr<F>
where
    RingElem<F>: fmt::Display,
{
    /// How tightly the printed expression binds.
    fn precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => Precedence::of_leaf(&c.to_string()),
            Self::Symbol(_) | Self::Fn(..) | Self::D { .. } => Precedence::Atom,
            Self::Neg(_) => Precedence::Prefix,
            Self::Add(v) if v.is_empty() => Precedence::of_leaf(&F::zero().to_string()),
            Self::Mul(v) if v.is_empty() => Precedence::of_leaf(&F::one().to_string()),
            Self::Add(v) | Self::Mul(v) if v.len() == 1 => v[0].precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Mul(_) => Precedence::Product,
            Self::Pow { .. } => Precedence::Power,
        }
    }

    /// The magnitude of a term that reads as subtracted: a negation, a
    /// negative constant, or a product led by one.
    fn subtracted(&self) -> Option<String> {
        match self {
            Self::Neg(inner) if inner.precedence() < Precedence::Product => {
                Some(format!("({inner})"))
            }
            Self::Neg(inner) => Some(inner.to_string()),
            Self::Const(c) => {
                let text = c.to_string();
                (Precedence::of_leaf(&text) == Precedence::Prefix).then(|| text[1..].to_owned())
            }
            Self::Mul(factors) if factors.len() > 1 => {
                let Self::Const(c) = &factors[0] else {
                    return None;
                };
                let text = c.to_string();
                if Precedence::of_leaf(&text) != Precedence::Prefix {
                    return None;
                }
                let magnitude = &text[1..];
                let rest = Self::Mul(factors[1..].to_vec());
                Some(if magnitude == F::one().to_string() {
                    rest.to_string()
                } else {
                    format!("{magnitude}{}{rest}", Infix(F::MUL_SYMBOL))
                })
            }
            _ => None,
        }
    }
}

/// The field's own symbols for sum, difference, product and quotient, `x^n`
/// for any integer `n`, `f(x)` for the elementary functions and `D(f, x)`
/// for an unevaluated derivative: the syntax [`FromStr`](std::str::FromStr)
/// reads. A factor `x^-1` after the first prints as `/x`, and a sum's
/// subtracted terms as `x - y`.
impl<F: Field> fmt::Display for ElementaryExpr<F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt(f),
            Self::Symbol(s) => s.fmt(f),
            Self::Neg(inner) => {
                f.write_str(F::SUB_SYMBOL)?;
                inner
                    .precedence()
                    .write(f, Precedence::Power, inner.as_ref())
            }
            Self::Add(v) if v.is_empty() => F::zero().fmt(f),
            Self::Mul(v) if v.is_empty() => F::one().fmt(f),
            Self::Add(terms) => {
                for (i, term) in terms.iter().enumerate() {
                    match term.subtracted() {
                        Some(magnitude) if i > 0 => {
                            write!(f, "{}{magnitude}", Infix(F::SUB_SYMBOL))?;
                        }
                        _ => {
                            if i > 0 {
                                Infix(F::ADD_SYMBOL).fmt(f)?;
                            }
                            term.precedence().write(f, Precedence::Product, term)?;
                        }
                    }
                }
                Ok(())
            }
            Self::Mul(factors) => {
                // NOTE: a leading constant printed `-1` is only a sign:
                // `-1*x*y` prints as `-x*y`, which reads back
                // as `(-x)*y`, the same element.
                let (first, factors) = match factors.split_first() {
                    Some((Self::Const(c), rest))
                        if !rest.is_empty() && c.to_string() == format!("-{}", F::one()) =>
                    {
                        f.write_str(F::SUB_SYMBOL)?;
                        (Precedence::Power, rest)
                    }
                    _ => (Precedence::Prefix, factors.as_slice()),
                };
                for (i, factor) in factors.iter().enumerate() {
                    match factor {
                        _ if i == 0 => factor.precedence().write(f, first, factor)?,
                        Self::Pow { base, exponent: -1 } => {
                            Infix(F::DIV_SYMBOL).fmt(f)?;
                            base.precedence()
                                .write(f, Precedence::Power, base.as_ref())?;
                        }
                        _ => {
                            Infix(F::MUL_SYMBOL).fmt(f)?;
                            factor.precedence().write(f, Precedence::Power, factor)?;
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
            Self::Fn(kind, arg) => write!(f, "{kind}({arg})"),
            Self::D { wrt, inner } => write!(f, "D({inner}, {wrt})"),
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_core::rewriter::Expression;

    use super::*;
    use crate::rewriter::ElementaryRewriter;

    type Expr = ElementaryExpr<(QAdd, QMul)>;

    const PRINTED: [&str; 9] = [
        "x/y",
        "x/y*z",
        "-sin(x)^2 + cos(x)^2",
        "exp(x - 1)*log(x)",
        "D(x^3, x)",
        "1/(x + 1)",
        "x - (y - z)",
        "-(x/y)",
        "2*x - 3",
    ];

    #[test]
    fn printed_expressions_parse_back_to_the_same_tree() {
        for text in PRINTED {
            let expr: Expr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<Expr>().unwrap(), expr);
        }
    }

    #[test]
    fn printed_normal_forms_parse_back_to_the_same_element() {
        let rewriter = ElementaryRewriter::new();
        for text in PRINTED.into_iter().chain(["x/2 + 3/4", "(x + 1)^-2 - x/3"]) {
            let normal = text.parse::<Expr>().unwrap().rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<Expr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }
}
