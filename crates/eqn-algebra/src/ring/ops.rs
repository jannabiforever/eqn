use std::num::NonZeroUsize;
use std::ops::{Add, Mul, Neg, Sub};

use super::{Ring, RingElem, RingExpr, SemiRing, SemiRingExpr};

impl<SR: SemiRing> SemiRingExpr<SR> {
    /// The constant `value`.
    pub const fn constant(value: RingElem<SR>) -> Self {
        Self::Const(value)
    }

    /// `self^{exponent}`; the zeroth power is the empty product, one.
    pub fn pow(self, exponent: usize) -> Self {
        match NonZeroUsize::new(exponent) {
            Some(exponent) => Self::Pow {
                base: Box::new(self),
                exponent,
            },
            None => Self::Mul(Vec::new()),
        }
    }
}

/// The sum as one flat [`SemiRingExpr::Add`], as the parser builds it.
impl<SR: SemiRing> Add for SemiRingExpr<SR> {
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

/// The product as one flat [`SemiRingExpr::Mul`], factors in order.
impl<SR: SemiRing> Mul for SemiRingExpr<SR> {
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

impl<R: Ring> RingExpr<R> {
    /// The constant `value`.
    pub const fn constant(value: RingElem<R>) -> Self {
        Self::Const(value)
    }

    /// `self^{exponent}`; the zeroth power is the empty product, one.
    pub fn pow(self, exponent: usize) -> Self {
        match NonZeroUsize::new(exponent) {
            Some(exponent) => Self::Pow {
                base: Box::new(self),
                exponent,
            },
            None => Self::Mul(Vec::new()),
        }
    }
}

/// The sum as one flat [`RingExpr::Add`], as the parser builds it.
impl<R: Ring> Add for RingExpr<R> {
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
impl<R: Ring> Sub for RingExpr<R> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}

/// The additive inverse [`RingExpr::Neg`].
impl<R: Ring> Neg for RingExpr<R> {
    type Output = Self;

    fn neg(self) -> Self {
        Self::Neg(Box::new(self))
    }
}

/// The product as one flat [`RingExpr::Mul`], factors in order.
impl<R: Ring> Mul for RingExpr<R> {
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

#[cfg(test)]
mod tests {
    use eqn_core::rewriter::Expression;
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};
    use crate::ring::rewriter::CommutativeRingRewriter;

    type Integers = (ZAdd, ZMul);
    type Expr = RingExpr<Integers>;

    fn parsed(text: &str) -> Expr {
        text.parse().unwrap()
    }

    #[test]
    fn operators_build_the_tree_the_parser_reads() {
        let [x, y, z] = Expr::symbols(["x", "y", "z"]);
        let two = Expr::constant(Z::from(2));
        assert_eq!(x.clone() + y.clone() + z.clone(), parsed("x + y + z"));
        assert_eq!(x.clone() - two.clone() * y.clone(), parsed("x - 2*y"));
        assert_eq!(x.clone() * (y.clone() + z.clone()), parsed("x*(y + z)"));
        assert_eq!(-(x.clone() * y.clone()), parsed("-(x*y)"));
        assert_eq!((x + y).pow(3), parsed("(x + y)^3"));
    }

    #[test]
    fn free_symbols_are_the_symbols_that_occur_each_once() {
        let expr = parsed("y*x^2 + 3*x - z + y");
        let names: Vec<&str> = expr.free_symbols().into_iter().map(|s| s.name()).collect();
        assert_eq!(names, ["x", "y", "z"]);
        assert_eq!(expr.degrees_of_freedom(), 3);
        let [x, w] = Expr::symbols(["x", "w"]);
        assert!(expr.contains_symbol(x.as_symbol().unwrap()));
        assert!(!expr.contains_symbol(w.as_symbol().unwrap()));
    }

    #[test]
    fn size_counts_every_node_of_the_tree() {
        assert_eq!(parsed("x").size(), 1);
        assert_eq!(parsed("x + 2*y").size(), 5);
        assert_eq!(parsed("-(x^2)").size(), 3);
    }

    #[test]
    fn the_zeroth_power_is_one() {
        let rewriter = CommutativeRingRewriter::new();
        let [x] = Expr::symbols(["x"]);
        assert_eq!(x.pow(0).rewrite(&rewriter), parsed("1").rewrite(&rewriter));
    }

    #[test]
    fn semiring_operators_build_the_tree_the_parser_reads() {
        let [x, y] = SemiRingExpr::<Integers>::symbols(["x", "y"]);
        let three = SemiRingExpr::<Integers>::constant(Z::from(3));
        assert_eq!(
            three * x.clone().pow(2) + x * y,
            "3*x^2 + x*y".parse::<SemiRingExpr<Integers>>().unwrap()
        );
    }
}
