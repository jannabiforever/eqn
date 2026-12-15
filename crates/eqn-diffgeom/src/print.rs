use std::fmt;

use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::print::{Infix, Latex, Operand, Precedence, Terms};

use crate::{DifferentialForm, Manifold, WEDGE_SYMBOLS, ZeroForm};

impl<M: Manifold> DifferentialForm<M>
where
    ZeroForm<M>: fmt::Display,
{
    /// How tightly the printed form binds.
    fn precedence(&self) -> Precedence {
        match self {
            Self::Scalar(function) => Precedence::of_leaf(&function.to_string()),
            Self::Neg(_) => Precedence::Prefix,
            Self::Add(v) | Self::Wedged(v) if v.len() == 1 => v[0].precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Wedged(_) => Precedence::Product,
            Self::Differential(_) => Precedence::Atom,
        }
    }
}

/// The function ring's syntax for 0-forms and for sums and differences,
/// `\wedge` (as its character) between the factors of a wedge product, and
/// `dx` or `d(...)` for the exterior derivative: the syntax
/// [`FromStr`](std::str::FromStr) reads.
impl<M: Manifold> fmt::Display for DifferentialForm<M>
where
    ZeroForm<M>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sub = <M::Functions as Ring>::SUB_SYMBOL;
        match self {
            Self::Scalar(function) => function.fmt(f),
            Self::Neg(inner) => {
                f.write_str(sub)?;
                inner
                    .precedence()
                    .write(f, Precedence::Power, inner.as_ref())
            }
            Self::Add(terms) => {
                for (i, term) in terms.iter().enumerate() {
                    match term {
                        Self::Neg(inner) if i > 0 => {
                            Infix(sub).fmt(f)?;
                            inner
                                .precedence()
                                .write(f, Precedence::Product, inner.as_ref())?;
                        }
                        _ => {
                            if i > 0 {
                                Infix(<M::Functions as SemiRing>::ADD_SYMBOL).fmt(f)?;
                            }
                            term.precedence().write(f, Precedence::Product, term)?;
                        }
                    }
                }
                Ok(())
            }
            Self::Wedged(factors) => {
                for (i, factor) in factors.iter().enumerate() {
                    if i > 0 {
                        write!(f, " {} ", WEDGE_SYMBOLS[0])?;
                    }
                    factor.precedence().write(f, Precedence::Power, factor)?;
                }
                Ok(())
            }
            Self::Differential(inner) => match inner.as_ref() {
                Self::Scalar(function) if function.to_string().chars().count() == 1 => {
                    write!(f, "d{function}")
                }
                inner => write!(f, "d({inner})"),
            },
        }
    }
}

/// The 0-forms as their ring renders them, sums with `+` and `-`,
/// `\wedge` between the factors of a wedge product, and `d` before the
/// form it differentiates.
impl<M: Manifold> Latex for DifferentialForm<M>
where
    ZeroForm<M>: Latex,
{
    fn fmt_latex(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scalar(function) => function.fmt_latex(f),
            Self::Neg(inner) => write!(f, "-{}", Operand(inner.as_ref(), Precedence::Product)),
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
            Self::Wedged(factors) => {
                let factors: Vec<String> = factors
                    .iter()
                    .map(|factor| Operand(factor, Precedence::Product).to_string())
                    .collect();
                f.write_str(&factors.join(" \\wedge "))
            }
            Self::Differential(inner) => {
                write!(f, "d{}", Operand(inner.as_ref(), Precedence::Atom))
            }
        }
    }

    fn latex_precedence(&self) -> Precedence {
        match self {
            Self::Scalar(function) => function.latex_precedence(),
            Self::Neg(_) => Precedence::Prefix,
            Self::Add(v) | Self::Wedged(v) if v.len() == 1 => v[0].latex_precedence(),
            Self::Add(_) => Precedence::Sum,
            Self::Wedged(_) => Precedence::Product,
            Self::Differential(_) => Precedence::Atom,
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::Latex;

    use super::*;
    use crate::tests::Plane;

    type Form = DifferentialForm<Plane>;

    #[test]
    fn printed_forms_parse_back_to_the_same_tree() {
        for text in [
            "dx",
            "(x*y) \u{2227} dx",
            "dx \u{2227} dy - dy \u{2227} dx",
            "-(dx \u{2227} dy)",
            "d(x^2 + y)",
            "d(sin(x)) + (x + 1) \u{2227} dy",
            "d(dx)",
        ] {
            let form: Form = text.parse().unwrap();
            assert_eq!(form.to_string(), text);
            assert_eq!(form.to_string().parse::<Form>().unwrap(), form);
        }
    }

    #[test]
    fn forms_render_with_wedges_and_differentials() {
        let latex = |text: &str| text.parse::<Form>().unwrap().latex().to_string();
        assert_eq!(latex("x*y \u{2227} dx"), "x y \\wedge dx");
        assert_eq!(
            latex("dx \u{2227} dy - dy \u{2227} dx"),
            "dx \\wedge dy - dy \\wedge dx"
        );
        assert_eq!(latex("d(x^2 + y)"), "d\\left(x^{2} + y\\right)");
        assert_eq!(
            latex("(x + 1) \u{2227} d theta"),
            "\\left(x + 1\\right) \\wedge d\\theta"
        );
    }
}
