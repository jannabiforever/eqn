//! Elementary functions over a field and their symbolic derivatives.
//!
//! An [`ElementaryExpr`] is built from constants of a field and symbols by
//! sums, products, integer powers, the [`Elementary`] functions and
//! differentiation. [`ElementaryFunctionRing`] is the differential ring
//! they form, with one derivation per symbol, and
//! [`rewriter::ElementaryRewriter`] brings them to a canonical form.
//! [`differential_equation::DifferentialEquation`] is an ordinary
//! differential equation written in them, solved by the method for its
//! class, and [`ElementaryExpr::series`] expands one into a Laurent series.
//!
//! **Experimental.** This crate ships so that it can be tried, but its API is
//! not settled and may break in 0.2. It is expected to change more than the
//! rest of eqn.

#![warn(missing_docs)]

// NOTE: `eqn_core::rewriter` is not re-exported here (unlike `set`/`symbol`)
// because it would collide with this crate's own private `rewriter` module
// below.
use eqn_algebra::differential::{Additive, Commuting, Derivation, DifferentialRing, Leibniz};
use eqn_algebra::field::Field;
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::SemiRing;
use eqn_core::op::BinaryOperator;
use eqn_core::rewriter::Expression;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

pub mod differential_equation;
pub mod first_order;
mod integral;
pub mod linear;
/// Solutions of linear differential equations as elementary functions.
pub mod ode;
mod ops;
mod parse;
mod print;
/// The rewriter that canonicalizes elementary expressions.
pub mod rewriter;
pub mod series;

// NOTE: the crate README's examples compile as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;

/// Elementary transcendental functions.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Elementary {
    /// The exponential, `e^x`.
    Exp,
    /// The natural logarithm.
    Log,
    /// The sine.
    Sin,
    /// The cosine.
    Cos,
}

/// An expression tree over a field, closed under the elementary functions
/// and differentiation. `Pow` takes any integer exponent, so `x^-1` is
/// division. `Integral` is an unevaluated antiderivative, which stays in
/// normal forms. `D` is the unevaluated derivative `d(inner)/d(wrt)`; the
/// rewriter eliminates it.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub enum ElementaryExpr<F: Field> {
    /// An element of the field.
    Const(F::Domain),
    /// A variable.
    Symbol(Symbol<F::Domain>),
    /// `-a`
    Neg(Box<Self>),
    /// `a_1 + ... + a_n`
    Add(Vec<Self>),
    /// `a_1 \cdot ... \cdot a_n`
    Mul(Vec<Self>),
    /// `base^{exponent}`
    Pow {
        /// The base.
        base: Box<Self>,
        /// The integer exponent, possibly negative.
        exponent: isize,
    },
    /// An elementary function applied to an argument.
    Fn(Elementary, Box<Self>),
    /// The derivative `d(inner)/d(wrt)`, not yet evaluated.
    D {
        /// The variable of differentiation.
        wrt: Symbol<F::Domain>,
        /// The expression being differentiated.
        inner: Box<Self>,
    },
    /// An antiderivative of `inner` with respect to `wrt`, not evaluated:
    /// any one function whose derivative in `wrt` is `inner`. The rewriter
    /// keeps it, and differentiating in `wrt` gives `inner` back.
    Integral {
        /// The variable of integration.
        wrt: Symbol<F::Domain>,
        /// The integrand.
        inner: Box<Self>,
    },
}

impl<F: Field> ElementaryExpr<F> {
    /// `kind(arg)`
    pub fn elementary(kind: Elementary, arg: Self) -> Self {
        Self::Fn(kind, Box::new(arg))
    }

    /// The unevaluated derivative `d(inner)/d(wrt)`.
    pub fn d(wrt: Symbol<F::Domain>, inner: Self) -> Self {
        Self::D {
            wrt,
            inner: Box::new(inner),
        }
    }

    /// The unevaluated antiderivative of `inner` with respect to `wrt`.
    pub fn integral(wrt: Symbol<F::Domain>, inner: Self) -> Self {
        Self::Integral {
            wrt,
            inner: Box::new(inner),
        }
    }
}

impl<F: Field> Expression for ElementaryExpr<F> {
    type Domain = F::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &[],
            Self::Neg(inner) | Self::Pow { base: inner, .. } | Self::Fn(_, inner) => {
                std::slice::from_ref(inner)
            }
            Self::D { inner, .. } | Self::Integral { inner, .. } => std::slice::from_ref(inner),
            Self::Add(v) | Self::Mul(v) => v,
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &mut [],
            Self::Neg(inner) | Self::Pow { base: inner, .. } | Self::Fn(_, inner) => {
                std::slice::from_mut(inner)
            }
            Self::D { inner, .. } | Self::Integral { inner, .. } => std::slice::from_mut(inner),
            Self::Add(v) | Self::Mul(v) => v,
        }
    }

    fn as_symbol(&self) -> Option<&Symbol<Self::Domain>> {
        match self {
            Self::Symbol(s) => Some(s),
            _ => None,
        }
    }
}

impl<F: Field> From<Symbol<F::Domain>> for ElementaryExpr<F> {
    fn from(value: Symbol<F::Domain>) -> Self {
        Self::Symbol(value)
    }
}

// ================================================================================
// ElementaryFunctionRing: the differential ring of elementary functions
// ================================================================================

impl<F: Field> Set for ElementaryExpr<F> {}

/// Symbolic addition: builds the tree, does not normalize.
#[derive(BinaryOperator)]
#[operator(
    domain = ElementaryExpr<F>,
    symbol = F::ADD_SYMBOL,
    apply = |a, b| ElementaryExpr::Add(vec![a, b]),
    identity = ElementaryExpr::Const(F::zero()),
    inverse = |a| ElementaryExpr::Neg(Box::new(a)),
    inverse_symbol = F::SUB_SYMBOL,
    associative,
    commutative,
)]
pub struct ElementaryAdd<F: Field>(std::marker::PhantomData<F>);

/// Symbolic multiplication: builds the tree, does not normalize.
#[derive(BinaryOperator)]
#[operator(
    domain = ElementaryExpr<F>,
    symbol = F::MUL_SYMBOL,
    apply = |a, b| ElementaryExpr::Mul(vec![a, b]),
    identity = ElementaryExpr::Const(F::one()),
    associative,
    commutative,
)]
pub struct ElementaryMul<F: Field>(std::marker::PhantomData<F>);

/// The differential ring of elementary functions over `F`; a differential
/// field in fact, but coefficient inversion is a rewriting matter, so only
/// the ring is declared.
pub struct ElementaryFunctionRing<F: Field>(std::marker::PhantomData<F>);

impl<F: Field> SemiRing for ElementaryFunctionRing<F> {
    type Domain = ElementaryExpr<F>;
    type Addition = ElementaryAdd<F>;
    type Multiplication = ElementaryMul<F>;
}

impl<F: Field> Module for ElementaryFunctionRing<F> {
    type Scalars = F;
    type Domain = ElementaryExpr<F>;
    type Addition = ElementaryAdd<F>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        ElementaryExpr::Mul(vec![ElementaryExpr::Const(scalar), value])
    }
}

/// The partial derivatives `\partial/\partial s` of elementary functions,
/// one per symbol `s`: the eager form of [`ElementaryExpr::D`], the same
/// symbolic differentiation the rewriter uses to eliminate `D` nodes.
pub struct ElementaryDerivative<F: Field>(std::marker::PhantomData<F>);

impl<F: Field> Derivation for ElementaryDerivative<F> {
    type Domain = ElementaryExpr<F>;
    type Index = Symbol<F::Domain>;

    fn apply(a: ElementaryExpr<F>, i: &Self::Index) -> ElementaryExpr<F> {
        a.derivative(i)
    }
}

impl<F: Field> Additive<ElementaryAdd<F>> for ElementaryDerivative<F> {}
impl<F: Field> Leibniz<ElementaryAdd<F>, ElementaryMul<F>> for ElementaryDerivative<F> {}
impl<F: Field> Commuting for ElementaryDerivative<F> {}

impl<F: Field> DifferentialRing for ElementaryFunctionRing<F> {
    type Derivation = ElementaryDerivative<F>;
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::Fraction;
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_core::set::Z;

    use super::*;

    type Rationals = (QAdd, QMul);
    type Functions = ElementaryFunctionRing<Rationals>;

    #[test]
    fn scaling_an_elementary_function_multiplies_it_by_a_constant() {
        let x = ElementaryExpr::<Rationals>::Symbol(Symbol::new("x"));
        let scalar = Q::from(Fraction::integral(Z::from(2)));

        assert_eq!(
            Functions::scale(scalar.clone(), x.clone()),
            ElementaryExpr::Mul(vec![ElementaryExpr::Const(scalar), x])
        );
    }
}
