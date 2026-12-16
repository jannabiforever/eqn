use std::fmt;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_parser::{Ast, Grammar, ToAst};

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
    /// The expression as a term, in parentheses when it is a sum that
    /// would otherwise flatten into the one it is a term of.
    fn term_ast(&self) -> Ast {
        match self {
            Self::Add(v) if v.len() > 1 => self.to_ast().grouped(),
            term => term.to_ast(),
        }
    }

    /// The expression as a factor, in parentheses when it is a product
    /// that would otherwise flatten into the one it is a factor of.
    fn factor_ast(&self) -> Ast {
        match self {
            Self::Mul(v) if v.len() > 1 => self.to_ast().grouped(),
            factor => factor.to_ast(),
        }
    }
}

/// Sums with differences, products with divisions (`x^-1` after the first
/// factor is a division by `x`), integer powers, the elementary functions
/// applied to their argument, derivatives `D(f, x)` and antiderivatives
/// `Int(f, x)`.
impl<F: Field> ToAst for ElementaryExpr<F>
where
    RingElem<F>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn to_ast(&self) -> Ast {
        match self {
            Self::Const(c) => Ast::literal_of(c, "-"),
            Self::Symbol(s) => Ast::Ident(s.name().to_owned()),
            Self::Neg(inner) => Ast::prefixed(F::SUB_SYMBOL, inner.to_ast()),
            Self::Add(v) if v.is_empty() => Ast::literal_of(&F::zero(), "-"),
            Self::Mul(v) if v.is_empty() => Ast::literal_of(&F::one(), "-"),
            Self::Add(terms) => {
                let mut terms = terms.iter();
                let first = terms.next().expect("the sum is not empty");
                terms.fold(first.term_ast(), |lhs, term| match term {
                    Self::Neg(inner) => Ast::infix(F::SUB_SYMBOL, lhs, inner.term_ast()),
                    term => Ast::infix(F::ADD_SYMBOL, lhs, term.term_ast()),
                })
            }
            Self::Mul(factors) => {
                let mut factors = factors.iter();
                let first = factors.next().expect("the product is not empty");
                factors.fold(first.factor_ast(), |lhs, factor| match factor {
                    Self::Pow { base, exponent: -1 } => {
                        Ast::infix(F::DIV_SYMBOL, lhs, base.factor_ast())
                    }
                    factor => Ast::infix(F::MUL_SYMBOL, lhs, factor.factor_ast()),
                })
            }
            Self::Pow { base, exponent } => {
                Ast::infix("^", base.to_ast(), Ast::literal_of(exponent, "-"))
            }
            Self::Fn(kind, arg) => Ast::Call(kind.to_string(), vec![arg.to_ast()]),
            Self::D { wrt, inner } => Ast::Call(
                "D".to_owned(),
                vec![inner.to_ast(), Ast::Ident(wrt.name().to_owned())],
            ),
            Self::Integral { wrt, inner } => Ast::Call(
                "Int".to_owned(),
                vec![inner.to_ast(), Ast::Ident(wrt.name().to_owned())],
            ),
        }
    }
}

/// The source text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<F: Field> fmt::Display for ElementaryExpr<F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_core::print::ToMath;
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
