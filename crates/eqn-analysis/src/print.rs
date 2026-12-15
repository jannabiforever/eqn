use std::fmt;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_core::print::{Infix, Juxtaposition, Latex, Operand, Precedence, Terms};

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

impl<F: Field> ElementaryExpr<F>
where
    RingElem<F>: Latex,
{
    /// Factors side by side, a leading `-1` as a sign; see
    /// [`Juxtaposition`].
    fn latex_product(factors: &[Self]) -> String {
        let factors: Vec<String> = factors
            .iter()
            .enumerate()
            .map(|(i, factor)| {
                let needed = if i == 0 {
                    Precedence::Prefix
                } else {
                    Precedence::Power
                };
                Operand(factor, needed).to_string()
            })
            .collect();
        match factors.split_first() {
            Some((sign, rest)) if !rest.is_empty() && *sign == "-1" => {
                format!("-{}", Juxtaposition(rest.to_vec()))
            }
            _ => Juxtaposition(factors).to_string(),
        }
    }

    /// A product with its factors of negative exponent moved under a
    /// fraction bar: `x y^{-2}` is `\frac{x}{y^{2}}`.
    fn latex_quotient(factors: &[Self]) -> String {
        let (numerator, denominator): (Vec<_>, Vec<_>) = factors
            .iter()
            .cloned()
            .partition(|factor| !matches!(factor, Self::Pow { exponent, .. } if *exponent < 0));
        if denominator.is_empty() {
            return Self::latex_product(&numerator);
        }
        let denominator: Vec<Self> = denominator
            .into_iter()
            .flat_map(|factor| match factor {
                Self::Pow { base, exponent: -1 } => match *base {
                    Self::Mul(factors) => factors,
                    base => vec![base],
                },
                Self::Pow { base, exponent } => vec![Self::Pow {
                    base,
                    exponent: -exponent,
                }],
                _ => unreachable!("partitioned by a negative exponent"),
            })
            .collect();
        // NOTE: the bar groups each side, so a lone factor needs no
        // parentheses.
        let side = |factors: &[Self]| match factors {
            [] => "1".to_owned(),
            [only] => only.latex().to_string(),
            _ => Self::latex_product(factors),
        };
        let numerator = side(&numerator);
        let (sign, numerator) = match numerator.strip_prefix('-') {
            Some(magnitude) => ("-", magnitude),
            None => ("", numerator.as_str()),
        };
        format!("{sign}\\frac{{{numerator}}}{{{}}}", side(&denominator))
    }
}

/// Sums with `+` and `-`, products side by side with negative powers under
/// a fraction bar, `e^{x}` for the exponential and `\log`, `\sin`, `\cos`
/// applied to a parenthesized argument, and `\frac{d}{d x}` for an
/// unevaluated derivative.
impl<F: Field> Latex for ElementaryExpr<F>
where
    RingElem<F>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt_latex(f),
            Self::Symbol(s) => s.fmt_latex(f),
            Self::Neg(inner) => write!(f, "-{}", Operand(inner.as_ref(), Precedence::Product)),
            Self::Add(v) if v.is_empty() => F::zero().fmt_latex(f),
            Self::Mul(v) if v.is_empty() => F::one().fmt_latex(f),
            Self::Add(terms) => write!(
                f,
                "{}",
                Terms(
                    terms
                        .iter()
                        .map(|term| Operand(term, Precedence::Product).to_string())
                        .collect()
                )
            ),
            Self::Mul(factors) => f.write_str(&Self::latex_quotient(factors)),
            Self::Pow { exponent, .. } if *exponent < 0 => {
                f.write_str(&Self::latex_quotient(std::slice::from_ref(self)))
            }
            Self::Pow { base, exponent } => {
                write!(
                    f,
                    "{}^{{{exponent}}}",
                    Operand(base.as_ref(), Precedence::Atom)
                )
            }
            Self::Fn(Elementary::Exp, arg) => write!(f, "e^{{{}}}", arg.latex()),
            Self::Fn(kind, arg) => write!(f, "\\{kind}\\left({}\\right)", arg.latex()),
            Self::D { wrt, inner } => write!(
                f,
                "\\frac{{d}}{{d {}}} {}",
                wrt.latex(),
                Operand(inner.as_ref(), Precedence::Power)
            ),
        }
    }

    fn latex_precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => c.latex_precedence(),
            Self::Symbol(_) | Self::Fn(..) => Precedence::Atom,
            Self::Neg(_) => Precedence::Prefix,
            Self::Add(v) if v.is_empty() => F::zero().latex_precedence(),
            Self::Mul(v) if v.is_empty() => F::one().latex_precedence(),
            Self::Add(v) | Self::Mul(v) if v.len() == 1 => v[0].latex_precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Mul(_) | Self::D { .. } => Precedence::Product,
            Self::Pow { exponent, .. } if *exponent < 0 => Precedence::Product,
            Self::Pow { .. } => Precedence::Power,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_core::print::Latex;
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
    fn elementary_expressions_render_with_fractions_and_function_names() {
        let latex = |text: &str| text.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(latex("x/y"), "\\frac{x}{y}");
        assert_eq!(latex("-x/(y^2*z)"), "-\\frac{x}{y^{2} z}");
        assert_eq!(latex("1/(x + 1)"), "\\frac{1}{x + 1}");
        assert_eq!(latex("x^-2"), "\\frac{1}{x^{2}}");
        assert_eq!(
            latex("exp(2*x)*sin(theta)^2"),
            "e^{2 x} \\sin\\left(\\theta\\right)^{2}"
        );
        assert_eq!(latex("D(x^3, x)"), "\\frac{d}{d x} x^{3}");
        assert_eq!(latex("D(x + 1, x)"), "\\frac{d}{d x} \\left(x + 1\\right)");
        assert_eq!(latex("x/2 - 3/4"), "\\frac{x}{2} - \\frac{3}{4}");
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
