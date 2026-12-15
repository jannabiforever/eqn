use std::ops::{Add, Div, Mul, Neg, Sub};

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;

use crate::ElementaryExpr;

impl<F: Field> ElementaryExpr<F> {
    /// The constant `value`.
    pub const fn constant(value: RingElem<F>) -> Self {
        Self::Const(value)
    }

    /// `self^{exponent}`; the zeroth power is the empty product, one.
    pub fn pow(self, exponent: isize) -> Self {
        match exponent {
            0 => Self::Mul(Vec::new()),
            exponent => Self::Pow {
                base: Box::new(self),
                exponent,
            },
        }
    }
}

/// The sum as one flat [`ElementaryExpr::Add`], as the parser builds it.
impl<F: Field> Add for ElementaryExpr<F> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let mut terms = match self {
            Self::Add(terms) => terms,
            lhs => vec![lhs],
        };
        match rhs {
            Self::Add(rhs) => terms.extend(rhs),
            rhs => terms.push(rhs),
        }
        Self::Add(terms)
    }
}

/// `a - b` is `a + (-b)`, as the parser reads it.
impl<F: Field> Sub for ElementaryExpr<F> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}

/// The additive inverse [`ElementaryExpr::Neg`].
impl<F: Field> Neg for ElementaryExpr<F> {
    type Output = Self;

    fn neg(self) -> Self {
        Self::Neg(Box::new(self))
    }
}

/// The product as one flat [`ElementaryExpr::Mul`], factors in order.
impl<F: Field> Mul for ElementaryExpr<F> {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        let mut factors = match self {
            Self::Mul(factors) => factors,
            lhs => vec![lhs],
        };
        match rhs {
            Self::Mul(rhs) => factors.extend(rhs),
            rhs => factors.push(rhs),
        }
        Self::Mul(factors)
    }
}

/// `a / b` is `a * b^{-1}`, as the parser reads it.
impl<F: Field> Div for ElementaryExpr<F> {
    type Output = Self;

    fn div(self, rhs: Self) -> Self {
        self * rhs.pow(-1)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_core::rewriter::Expression;

    use crate::rewriter::ElementaryRewriter;
    use crate::{Elementary, ElementaryExpr};

    type Expr = ElementaryExpr<(QAdd, QMul)>;

    fn parsed(text: &str) -> Expr {
        text.parse().unwrap()
    }

    #[test]
    fn operators_build_the_tree_the_parser_reads() {
        let [x, y] = Expr::symbols(["x", "y"]);
        let sin = Expr::elementary(Elementary::Sin, x.clone());
        assert_eq!(x.clone() / y.clone() - sin.pow(2), parsed("x/y - sin(x)^2"));
        assert_eq!(-(x.clone() * y.clone()) + x.clone(), parsed("-(x*y) + x"));
        assert_eq!(
            Expr::d(x.as_symbol().unwrap().clone(), x.clone() / y),
            parsed("D(x/y, x)")
        );
    }

    #[test]
    fn a_built_quotient_rewrites_like_the_parsed_one() {
        let rewriter = ElementaryRewriter::new();
        let [x] = Expr::symbols(["x"]);
        let built = (x.clone() * x.clone() - x.clone()) / x.clone();
        assert_eq!(built.rewrite(&rewriter), parsed("x - 1").rewrite(&rewriter));
        assert_eq!(x.pow(0).rewrite(&rewriter), parsed("1").rewrite(&rewriter));
    }
}
