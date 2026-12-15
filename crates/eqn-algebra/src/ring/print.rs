use std::fmt;

use eqn_core::print::{Infix, Juxtaposition, Latex, Operand, Precedence, Terms};
use eqn_core::symbol::Symbol;

use super::{Ring, RingElem, RingExpr, SemiRing, SemiRingExpr};

impl<SR: SemiRing> SemiRingExpr<SR>
where
    RingElem<SR>: fmt::Display,
{
    /// How tightly the printed expression binds.
    fn precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => Precedence::of_leaf(&c.to_string()),
            Self::Symbol(_) => Precedence::Atom,
            Self::Add(v) if v.is_empty() => Precedence::of_leaf(&SR::zero().to_string()),
            Self::Mul(v) if v.is_empty() => Precedence::of_leaf(&SR::one().to_string()),
            Self::Add(v) | Self::Mul(v) if v.len() == 1 => v[0].precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Mul(_) => Precedence::Product,
            Self::Pow { .. } => Precedence::Power,
        }
    }
}

/// [`SemiRing::ADD_SYMBOL`] and [`SemiRing::MUL_SYMBOL`] between the
/// operands and `x^n` for powers, in the syntax
/// [`FromStr`](std::str::FromStr) reads. The empty sum is zero and the empty
/// product is one.
impl<SR: SemiRing> fmt::Display for SemiRingExpr<SR>
where
    RingElem<SR>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt(f),
            Self::Symbol(s) => s.fmt(f),
            Self::Add(v) if v.is_empty() => SR::zero().fmt(f),
            Self::Mul(v) if v.is_empty() => SR::one().fmt(f),
            Self::Add(terms) => {
                for (i, term) in terms.iter().enumerate() {
                    if i > 0 {
                        Infix(SR::ADD_SYMBOL).fmt(f)?;
                    }
                    term.precedence().write(f, Precedence::Product, term)?;
                }
                Ok(())
            }
            Self::Mul(factors) => {
                for (i, factor) in factors.iter().enumerate() {
                    let needed = if i == 0 {
                        Precedence::Prefix
                    } else {
                        Infix(SR::MUL_SYMBOL).fmt(f)?;
                        Precedence::Power
                    };
                    factor.precedence().write(f, needed, factor)?;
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

impl<R: Ring> RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    /// How tightly the printed expression binds.
    fn precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => Precedence::of_leaf(&c.to_string()),
            Self::Symbol(_) => Precedence::Atom,
            Self::Neg(_) => Precedence::Prefix,
            Self::Add(v) if v.is_empty() => Precedence::of_leaf(&R::zero().to_string()),
            Self::Mul(v) if v.is_empty() => Precedence::of_leaf(&R::one().to_string()),
            Self::Add(v) | Self::Mul(v) if v.len() == 1 => v[0].precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Mul(_) => Precedence::Product,
            Self::Pow { .. } => Precedence::Power,
        }
    }

    /// The magnitude of a term that reads as subtracted: a negation, a
    /// negative constant, or a product led by one. `x + (-y)` prints as
    /// `x - y`, and `x + (-2)y` as `x - 2*y`.
    fn subtracted(&self) -> Option<String> {
        match self {
            Self::Neg(inner) => {
                let mut text = String::new();
                Self::write_operand(&mut text, inner, Precedence::Product);
                Some(text)
            }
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
                Some(if magnitude == R::one().to_string() {
                    rest.to_string()
                } else {
                    format!("{magnitude}{}{rest}", Infix(R::MUL_SYMBOL))
                })
            }
            _ => None,
        }
    }

    /// `operand`, parenthesized when it binds looser than `needed`, as text.
    fn write_operand(out: &mut String, operand: &Self, needed: Precedence) {
        *out += &if operand.precedence() < needed {
            format!("({operand})")
        } else {
            operand.to_string()
        };
    }
}

/// [`SemiRingExpr`]'s syntax with [`Ring::SUB_SYMBOL`] for negation, and a
/// sum's subtracted terms written `x - y`, in the syntax
/// [`FromStr`](std::str::FromStr) reads.
impl<R: Ring> fmt::Display for RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt(f),
            Self::Symbol(s) => s.fmt(f),
            Self::Neg(inner) => {
                f.write_str(R::SUB_SYMBOL)?;
                inner
                    .precedence()
                    .write(f, Precedence::Power, inner.as_ref())
            }
            Self::Add(v) if v.is_empty() => R::zero().fmt(f),
            Self::Mul(v) if v.is_empty() => R::one().fmt(f),
            Self::Add(terms) => {
                for (i, term) in terms.iter().enumerate() {
                    match term.subtracted() {
                        Some(magnitude) if i > 0 => {
                            write!(f, "{}{magnitude}", Infix(R::SUB_SYMBOL))?;
                        }
                        _ => {
                            if i > 0 {
                                Infix(R::ADD_SYMBOL).fmt(f)?;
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
                        if !rest.is_empty() && c.to_string() == format!("-{}", R::one()) =>
                    {
                        f.write_str(R::SUB_SYMBOL)?;
                        (Precedence::Power, rest)
                    }
                    _ => (Precedence::Prefix, factors.as_slice()),
                };
                for (i, factor) in factors.iter().enumerate() {
                    let needed = if i == 0 {
                        first
                    } else {
                        Infix(R::MUL_SYMBOL).fmt(f)?;
                        Precedence::Power
                    };
                    factor.precedence().write(f, needed, factor)?;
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

/// Sums with `+`, products side by side, powers as superscripts.
impl<SR: SemiRing> Latex for SemiRingExpr<SR>
where
    RingElem<SR>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        RingLatex::<SR, Self>::of_semiring(self).fmt_latex(f)
    }

    fn latex_precedence(&self) -> Precedence {
        RingLatex::<SR, Self>::of_semiring(self).latex_precedence()
    }
}

/// Sums with `+` and `-`, products side by side, powers as superscripts.
impl<R: Ring> Latex for RingExpr<R>
where
    RingElem<R>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        RingLatex::<R, Self>::of_ring(self).fmt_latex(f)
    }

    fn latex_precedence(&self) -> Precedence {
        RingLatex::<R, Self>::of_ring(self).latex_precedence()
    }
}

/// One node of a semi-ring or ring expression, as LaTeX sees it.
enum RingLatex<'a, SR: SemiRing, E> {
    Const(&'a RingElem<SR>),
    Symbol(&'a Symbol<SR::Domain>),
    Neg(&'a E),
    Add(&'a [E]),
    Mul(&'a [E]),
    Pow(&'a E, usize),
}

impl<'a, SR: SemiRing> RingLatex<'a, SR, SemiRingExpr<SR>> {
    fn of_semiring(expr: &'a SemiRingExpr<SR>) -> Self {
        match expr {
            SemiRingExpr::Const(c) => Self::Const(c),
            SemiRingExpr::Symbol(s) => Self::Symbol(s),
            SemiRingExpr::Add(v) => Self::Add(v),
            SemiRingExpr::Mul(v) => Self::Mul(v),
            SemiRingExpr::Pow { base, exponent } => Self::Pow(base, exponent.get()),
        }
    }
}

impl<'a, R: Ring> RingLatex<'a, R, RingExpr<R>> {
    fn of_ring(expr: &'a RingExpr<R>) -> Self {
        match expr {
            RingExpr::Const(c) => Self::Const(c),
            RingExpr::Symbol(s) => Self::Symbol(s),
            RingExpr::Neg(inner) => Self::Neg(inner),
            RingExpr::Add(v) => Self::Add(v),
            RingExpr::Mul(v) => Self::Mul(v),
            RingExpr::Pow { base, exponent } => Self::Pow(base, exponent.get()),
        }
    }
}

impl<SR: SemiRing, E: Latex> Latex for RingLatex<'_, SR, E>
where
    RingElem<SR>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => c.fmt_latex(f),
            Self::Symbol(s) => s.fmt_latex(f),
            Self::Neg(inner) => write!(f, "-{}", Operand(*inner, Precedence::Product)),
            Self::Add([]) => SR::zero().fmt_latex(f),
            Self::Mul([]) => SR::one().fmt_latex(f),
            Self::Add(terms) => write!(
                f,
                "{}",
                Terms(
                    terms
                        .iter()
                        .map(|term| Operand(term, Precedence::Product).to_string())
                        .collect(),
                )
            ),
            Self::Mul(factors) => {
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
                // NOTE: a leading `-1` is only a sign.
                match factors.split_first() {
                    Some((sign, rest)) if !rest.is_empty() && *sign == "-1" => {
                        write!(f, "-{}", Juxtaposition(rest.to_vec()))
                    }
                    _ => write!(f, "{}", Juxtaposition(factors)),
                }
            }
            Self::Pow(base, exponent) => {
                write!(f, "{}^{{{exponent}}}", Operand(*base, Precedence::Atom))
            }
        }
    }

    fn latex_precedence(&self) -> Precedence {
        match self {
            Self::Const(c) => c.latex_precedence(),
            Self::Symbol(_) => Precedence::Atom,
            Self::Neg(_) => Precedence::Prefix,
            Self::Add([]) => SR::zero().latex_precedence(),
            Self::Mul([]) => SR::one().latex_precedence(),
            Self::Add([only]) | Self::Mul([only]) => only.latex_precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Mul(_) => Precedence::Product,
            Self::Pow(..) => Precedence::Power,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::Latex;
    use eqn_core::rewriter::Expression;

    use super::*;
    use crate::number::{ZAdd, ZMul};
    use crate::ring::rewriter::{CommutativeRingRewriter, SemiRingRewriter};

    type Integers = (ZAdd, ZMul);
    type Expr = RingExpr<Integers>;
    type SemiExpr = SemiRingExpr<Integers>;

    const PRINTED: [&str; 10] = [
        "x + 2*y",
        "x - 3",
        "-x",
        "-(x*y)",
        "(x + y)^2",
        "x*(y + z)",
        "2 - x - y",
        "x*(-3)",
        "(x - y)*(x + y)*3",
        "-(x + 1)^2 + (x^2)^3",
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
        let rewriter = CommutativeRingRewriter::new();
        for text in PRINTED {
            let normal = text.parse::<Expr>().unwrap().rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<Expr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }

    #[test]
    fn negative_coefficients_print_as_subtraction() {
        let rewriter = CommutativeRingRewriter::new();
        let normal = |text: &str| text.parse::<Expr>().unwrap().rewrite(&rewriter).to_string();
        assert_eq!(normal("(x - y)*(x + y)*3"), "3*x^2 - 3*y^2");
        assert_eq!(normal("-(x*y)"), "-x*y");
        assert_eq!(normal("2 - x - y"), "2 - x - y");
    }

    #[test]
    fn ring_expressions_render_with_juxtaposed_products_and_superscripts() {
        let rewriter = CommutativeRingRewriter::new();
        let latex = |text: &str| text.parse::<Expr>().unwrap().latex().to_string();
        assert_eq!(latex("x + 2*y"), "x + 2 y");
        assert_eq!(latex("x*(y + z)*3"), "x \\left(y + z\\right) \\cdot 3");
        assert_eq!(
            latex("-(x + 1)^2 + x^10"),
            "-\\left(x + 1\\right)^{2} + x^{10}"
        );
        assert_eq!(latex("x - y*z"), "x - y z");
        assert_eq!(latex("(-x)^2"), "\\left(-x\\right)^{2}");
        let normal = "(x - y)*(x + y)*3"
            .parse::<Expr>()
            .unwrap()
            .rewrite(&rewriter);
        assert_eq!(normal.latex().to_string(), "3 x^{2} - 3 y^{2}");
        let normal = "-(x*y) - 1".parse::<Expr>().unwrap().rewrite(&rewriter);
        assert_eq!(normal.latex().to_string(), "-1 - x y");
    }

    #[test]
    fn empty_sums_and_products_print_as_the_identities() {
        assert_eq!(Expr::Add(vec![]).to_string(), "0");
        assert_eq!(Expr::Mul(vec![]).to_string(), "1");
        assert_eq!(SemiExpr::Add(vec![]).to_string(), "0");
        assert_eq!(SemiExpr::Mul(vec![]).to_string(), "1");
    }

    #[test]
    fn printed_semiring_expressions_parse_back_to_the_same_tree() {
        let rewriter = SemiRingRewriter::new();
        for text in ["x + 2*y", "(x + y)^2", "x*(y + z)*-3", "(x*y)^2 + -1"] {
            let expr: SemiExpr = text.parse().unwrap();
            assert_eq!(expr.to_string().parse::<SemiExpr>().unwrap(), expr);
            let normal = expr.rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<SemiExpr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }
}
