use std::fmt;

use eqn_parser::{Ast, Grammar, ToAst};

use crate::{DifferentialForm, Manifold, WEDGE_SYMBOLS, ZeroForm};

impl<M: Manifold> DifferentialForm<M>
where
    ZeroForm<M>: ToAst,
{
    /// The form as a term, in parentheses when it is a sum that would
    /// otherwise flatten into the one it is a term of.
    fn term_ast(&self) -> Ast {
        match self {
            Self::Add(v) if v.len() > 1 => self.to_ast().grouped(),
            term => term.to_ast(),
        }
    }

    /// The form as a factor of a wedge product, in parentheses when it is a
    /// product that would otherwise flatten into it: a wedge product, or a
    /// 0-form written with the ring's product, which parses at the same
    /// level.
    fn factor_ast(&self) -> Ast {
        let ast = self.to_ast();
        match (self, &ast) {
            (Self::Wedged(v), _) if v.len() > 1 => ast.grouped(),
            (Self::Scalar(_), Ast::Infix(op, ..)) if op == Self::MUL => ast.grouped(),
            _ => ast,
        }
    }
}

/// 0-forms as their ring writes them, sums with differences, wedge products
/// with the wedge character, and exterior derivatives as `dx` for a
/// one-character coordinate and `d(...)` otherwise.
impl<M: Manifold> ToAst for DifferentialForm<M>
where
    ZeroForm<M>: ToAst,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax(ZeroForm::<M>::notation()?)
    }

    fn to_ast(&self) -> Ast {
        match self {
            Self::Scalar(function) => function.to_ast(),
            Self::Neg(inner) => Ast::prefixed(Self::SUB, inner.to_ast()),
            Self::Add(v) if v.is_empty() => Ast::Number("0".to_owned()),
            Self::Add(terms) => {
                let mut terms = terms.iter();
                let first = terms.next().expect("the sum is not empty");
                terms.fold(first.term_ast(), |lhs, term| match term {
                    Self::Neg(inner) => Ast::infix(Self::SUB, lhs, inner.term_ast()),
                    term => Ast::infix(Self::ADD, lhs, term.term_ast()),
                })
            }
            Self::Wedged(factors) => factors
                .iter()
                .map(Self::factor_ast)
                .reduce(|lhs, rhs| Ast::infix(WEDGE_SYMBOLS[0], lhs, rhs))
                .unwrap_or_else(|| Ast::Number("1".to_owned())),
            Self::Differential(inner) => match inner.to_ast() {
                Ast::Ident(x) if x.chars().count() == 1 => Ast::Ident(format!("d{x}")),
                inner => Ast::Call("d".to_owned(), vec![inner]),
            },
        }
    }
}

/// The source text of the form, which [`FromStr`](std::str::FromStr)
/// reads back.
impl<M: Manifold> fmt::Display for DifferentialForm<M>
where
    ZeroForm<M>: ToAst,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;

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
