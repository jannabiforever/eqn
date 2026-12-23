use std::fmt;

use eqn_parser::{Ast, Grammar, ToAst};

use super::{Ring, RingElem, RingExpr, SemiRing, SemiRingExpr};

impl<SR: SemiRing> SemiRingExpr<SR>
where
    RingElem<SR>: fmt::Display,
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

/// Sums, products in order and powers; the empty sum is zero and the empty
/// product one.
impl<SR: SemiRing> ToAst for SemiRingExpr<SR>
where
    RingElem<SR>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn to_ast(&self) -> Ast {
        match self {
            Self::Const(c) => Ast::literal_of(c, "-"),
            Self::Symbol(s) => Ast::Ident(s.name().to_owned()),
            Self::Add(v) if v.is_empty() => Ast::literal_of(&SR::zero(), "-"),
            Self::Mul(v) if v.is_empty() => Ast::literal_of(&SR::one(), "-"),
            Self::Add(terms) => terms
                .iter()
                .map(Self::term_ast)
                .reduce(|lhs, rhs| Ast::infix(SR::ADD_SYMBOL, lhs, rhs))
                .expect("the sum is not empty"),
            Self::Mul(factors) => factors
                .iter()
                .map(Self::factor_ast)
                .reduce(|lhs, rhs| Ast::infix(SR::MUL_SYMBOL, lhs, rhs))
                .expect("the product is not empty"),
            Self::Pow { base, exponent } => {
                Ast::infix("^", base.to_ast(), Ast::Number(exponent.to_string()))
            }
        }
    }
}

/// The source text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<SR: SemiRing> fmt::Display for SemiRingExpr<SR>
where
    RingElem<SR>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

impl<R: Ring> RingExpr<R>
where
    RingElem<R>: fmt::Display,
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

impl<R: Ring> RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    /// The factors of `ast` where it is a product written with
    /// [`SemiRing::MUL_SYMBOL`], and `ast` alone otherwise.
    fn product_factors(ast: Ast) -> Vec<Ast> {
        match ast {
            Ast::Infix(op, lhs, rhs) if op == R::MUL_SYMBOL => {
                let mut factors = Self::product_factors(*lhs);
                factors.extend(Self::product_factors(*rhs));
                factors
            }
            ast => vec![ast],
        }
    }

    /// The linear combination `\sum_k c_k b_k` in the notation of a ring
    /// expression, for basis elements `b_k` given as syntax and
    /// coefficients `c_k`: `3*a - b + 2`.
    ///
    /// A term with a zero coefficient is left out, a coefficient one is
    /// not written, a coefficient whose text begins with a minus sign makes
    /// its term a difference, and the basis element written `1` leaves the
    /// coefficient alone. A basis element that is a product joins the
    /// product of its term. Without terms it is the literal zero.
    pub fn combination(terms: impl IntoIterator<Item = (Ast, RingElem<R>)>) -> Ast {
        let unit = Ast::Number("1".to_owned());
        let negated = |ast: Ast| Ast::Prefix(R::SUB_SYMBOL.to_owned(), Box::new(ast));
        terms
            .into_iter()
            .filter(|(_, coefficient)| *coefficient != R::zero())
            .map(|(basis, coefficient)| {
                let basis_is_unit = basis == unit;
                let basis = Self::product_factors(basis);
                if coefficient == R::one() {
                    return (false, basis);
                }
                if coefficient == R::negate(R::one()) {
                    return (true, basis);
                }
                let (negative, magnitude) = match Ast::literal_of(&coefficient, R::SUB_SYMBOL) {
                    Ast::Prefix(_, magnitude) => (true, *magnitude),
                    magnitude => (false, magnitude),
                };
                if basis_is_unit {
                    (negative, vec![magnitude])
                } else {
                    (negative, std::iter::once(magnitude).chain(basis).collect())
                }
            })
            .fold(None, |sum, (negative, mut factors)| {
                // NOTE: a leading minus sign goes on the first factor, where
                // it reads back as the sign of the coefficient.
                if sum.is_none() && negative {
                    let first = factors.remove(0);
                    factors.insert(0, negated(first));
                }
                let term = factors
                    .into_iter()
                    .reduce(|lhs, rhs| Ast::infix(R::MUL_SYMBOL, lhs, rhs))
                    .expect("a term has a factor");
                Some(match (sum, negative) {
                    (None, _) => term,
                    (Some(sum), false) => Ast::infix(R::ADD_SYMBOL, sum, term),
                    (Some(sum), true) => Ast::infix(R::SUB_SYMBOL, sum, term),
                })
            })
            .unwrap_or_else(|| Ast::literal_of(&R::zero(), R::SUB_SYMBOL))
    }
}

/// Sums, with a negated term after the first written as a difference,
/// negations, products in order and powers; the empty sum is zero and the
/// empty product one.
impl<R: Ring> ToAst for RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Self::syntax()
    }

    fn to_ast(&self) -> Ast {
        match self {
            Self::Const(c) => Ast::literal_of(c, "-"),
            Self::Symbol(s) => Ast::Ident(s.name().to_owned()),
            Self::Neg(inner) => Ast::prefixed(R::SUB_SYMBOL, inner.to_ast()),
            Self::Add(v) if v.is_empty() => Ast::literal_of(&R::zero(), "-"),
            Self::Mul(v) if v.is_empty() => Ast::literal_of(&R::one(), "-"),
            Self::Add(terms) => {
                let mut terms = terms.iter();
                let first = terms.next().expect("the sum is not empty");
                terms.fold(first.term_ast(), |lhs, term| match term {
                    Self::Neg(inner) => Ast::infix(R::SUB_SYMBOL, lhs, inner.term_ast()),
                    term => Ast::infix(R::ADD_SYMBOL, lhs, term.term_ast()),
                })
            }
            Self::Mul(factors) => factors
                .iter()
                .map(Self::factor_ast)
                .reduce(|lhs, rhs| Ast::infix(R::MUL_SYMBOL, lhs, rhs))
                .expect("the product is not empty"),
            Self::Pow { base, exponent } => {
                Ast::infix("^", base.to_ast(), Ast::Number(exponent.to_string()))
            }
        }
    }
}

/// The source text of the expression, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<R: Ring> fmt::Display for RingExpr<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;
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
    fn a_negative_coefficient_prints_as_the_constant_it_is() {
        let rewriter = CommutativeRingRewriter::new();
        let normal = |text: &str| text.parse::<Expr>().unwrap().rewrite(&rewriter).to_string();
        assert_eq!(normal("(x - y)*(x + y)*3"), "3*x^2 + -3*y^2");
        assert_eq!(normal("-(x*y)"), "-1*x*y");
        assert_eq!(normal("2 - x - y"), "2 + -1*x + -1*y");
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
    fn ring_expressions_render_in_unicode_with_dots_and_superscripts() {
        let rewriter = CommutativeRingRewriter::new();
        let unicode = |text: &str| text.parse::<Expr>().unwrap().unicode().to_string();
        assert_eq!(unicode("x + 2*y"), "x + 2\u{b7}y");
        assert_eq!(
            unicode("-(x + 1)^2 + x^10"),
            "-(x + 1)\u{b2} + x\u{b9}\u{2070}"
        );
        let normal = "(x - y)*(x + y)*3"
            .parse::<Expr>()
            .unwrap()
            .rewrite(&rewriter);
        assert_eq!(
            normal.unicode().to_string(),
            "3\u{b7}x\u{b2} - 3\u{b7}y\u{b2}"
        );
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
        for text in ["x + 2*y", "(x + y)^2", "x*(y + z)*(-3)", "(x*y)^2 + -1"] {
            let expr: SemiExpr = text.parse().unwrap();
            assert_eq!(expr.to_string(), text);
            assert_eq!(expr.to_string().parse::<SemiExpr>().unwrap(), expr);
            let normal = expr.rewrite(&rewriter);
            let reparsed = normal.to_string().parse::<SemiExpr>().unwrap();
            assert_eq!(reparsed.rewrite(&rewriter), normal, "{normal}");
        }
    }
}
