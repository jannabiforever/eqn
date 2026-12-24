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
//! not settled and may break in any release. It is expected to change more
//! than the rest of eqn.
//!
//! # Mental model
//!
//! Calculus as an algebra, not as a limit. A function is a finite tree whose
//! leaves are exact constants and symbols, and the symbols are the only
//! things that vary: `D(f, x)` says "differentiate in `x`" and treats every
//! other symbol as a constant. Nothing is evaluated at a point and nothing is
//! approximated. Two functions are the same when the rewriter reduces them
//! to the same tree, which is a statement about the identities it applies
//! (expansion, collection, and the rules of `exp`, `log`, `sin` and `cos`)
//! and not about every real number.
//!
//! The same picture covers the rest of the crate. An integral is the inverse
//! of `D`, so it is a node that stays in the tree until a method evaluates
//! it. A differential equation is an equation between such trees in which
//! `D(y, x)` names the unknown, and its solution is again a tree, with fresh
//! symbols for the arbitrary constants. A series is a function written in
//! the one basis `t^n` about a point.
//!
//! # Why this shape
//!
//! The constants are a type parameter bounded by [`Field`], so the crate
//! never mentions a number type: a rewriter or a derivative written once
//! holds over any field that declares itself one, and a type that is not a
//! field, such as the integers, is refused by the compiler instead of
//! failing on the first division.
//!
//! Differentiation is declared as a derivation of a differential ring, so
//! that the properties that make it differentiation (additive, Leibniz,
//! commuting) are bounds that other code can ask for. A crate that needs
//! "functions you can differentiate", such as `eqn-diffgeom`, depends on
//! [`DifferentialRing`] and not on this crate's trees.
//!
//! The unevaluated `D` and `Integral` nodes keep a question and its answer
//! in the same language. An equation is written before it is solved, an
//! integral that has no closed form stays correct instead of becoming an
//! error, and a solver that cannot classify an equation answers with a value
//! that says so rather than a wrong function.
//!
//! # Examples
//!
//! A function is a field's constants and symbols under the elementary
//! operations, and differentiation is a rewrite:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::rewriter::ElementaryRewriter;
//! use eqn_core::rewriter::Expression;
//!
//! type Expr = ElementaryExpr<(QAdd, QMul)>;
//! let rewrite = |src: &str| {
//!     src.parse::<Expr>()
//!         .unwrap()
//!         .rewritten(&ElementaryRewriter::new())
//! };
//!
//! // The chain rule, with `y` held constant.
//! assert_eq!(rewrite("D(sin(x^2) y, x)"), rewrite("2 x cos(x^2) y"));
//! // The product rule gives the double-angle identity.
//! assert_eq!(
//!     rewrite("D(sin(x) cos(x), x)"),
//!     rewrite("cos(x)^2 - sin(x)^2")
//! );
//! ```
//!
//! The coefficients must form a field. The integers do not, and the
//! compiler says so:
//!
//! ```compile_fail,E0277
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_analysis::ElementaryExpr;
//!
//! fn refused(_: ElementaryExpr<(ZAdd, ZMul)>) {}
//! ```
//!
//! An integral and a derivative undo each other, and the result is a tree
//! that can be compared:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::rewriter::ElementaryRewriter;
//! use eqn_core::rewriter::Expression;
//! use eqn_core::symbol::Symbol;
//!
//! type Expr = ElementaryExpr<(QAdd, QMul)>;
//! let rewriter = ElementaryRewriter::new();
//! let x = Symbol::new("x");
//!
//! let integrand = "x exp(x^2)".parse::<Expr>().unwrap();
//! let antiderivative = integrand.clone().integrated(&x);
//! assert_eq!(
//!     Expr::d(x, antiderivative).rewritten(&rewriter),
//!     integrand.rewritten(&rewriter)
//! );
//! ```
//!
//! A differential equation is written with `D(y, x)` for the unknown, and
//! the solution comes back as a family with one fresh symbol per constant:
//!
//! ```
//! use eqn_analysis::differential_equation::DifferentialEquation;
//!
//! let equation = "D(y, x) = 2 x y".parse::<DifferentialEquation>().unwrap();
//! assert_eq!(equation.solution().to_string(), "{C1*exp(x^2) : C1}");
//! ```
//!
//! A function about a point is a Laurent series, known up to a stated order:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::SemiRing;
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::rewriter::ElementaryRewriter;
//! use eqn_core::rewriter::Expression;
//! use eqn_core::symbol::Symbol;
//!
//! type Rationals = (QAdd, QMul);
//! type Expr = ElementaryExpr<Rationals>;
//! let rewriter = ElementaryRewriter::new();
//! let x = Symbol::new("x");
//! let origin = Rationals::zero();
//!
//! let series = "sin(x) / x"
//!     .parse::<Expr>()
//!     .unwrap()
//!     .series(&x, &origin, 5)
//!     .unwrap();
//! assert_eq!(
//!     Expr::from_series(&series, &x, &origin).rewritten(&rewriter),
//!     "1 - x^2 / 6 + x^4 / 120"
//!         .parse::<Expr>()
//!         .unwrap()
//!         .rewritten(&rewriter)
//! );
//! ```
//!
//! # See also
//!
//! - [`ElementaryExpr`] and [`rewriter::ElementaryRewriter`] for the trees and
//!   their normal form;
//! - [`ElementaryFunctionRing`] for the differential ring, which `eqn-diffgeom`
//!   uses as the 0-forms of a manifold;
//! - [`differential_equation`], [`first_order`] and [`linear`] for the solvers,
//!   and [`series`] for expansions.

#![warn(missing_docs)]

// NOTE: `eqn_core::rewriter` is not re-exported here (unlike `set`/`symbol`)
// because it would collide with this crate's own private `rewriter` module
// below.
use eqn_algebra::differential::{Additive, Commuting, Derivation, DifferentialRing, Leibniz};
use eqn_algebra::field::Field;
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::SemiRing;
use eqn_core::evaluate::Evaluate;
use eqn_core::op::BinaryOperator;
use eqn_core::rewriter::Expression;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

pub mod differential_equation;
pub mod first_order;
mod integral;
pub mod linear;
pub mod numeric;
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

/// Elementary transcendental functions: the four whose derivatives close
/// over themselves, so that differentiation never leaves the tree.
///
/// # Examples
///
/// Each is a node that wraps one argument, and the rewriter folds it where
/// its value is known:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryExpr;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Expression;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// let rewrite = |src: &str| {
///     src.parse::<Expr>()
///         .unwrap()
///         .rewritten(&ElementaryRewriter::new())
/// };
///
/// assert_eq!(rewrite("exp(0) + cos(0) + sin(0) + log(1)"), rewrite("2"));
/// assert_eq!(rewrite("exp(log(x))"), rewrite("x"));
/// ```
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
///
/// # Mental model
///
/// A formula as it is written on paper, held as data. A node is a sum, a
/// product, an integer power, an elementary function of a subtree, or a
/// request to differentiate or integrate one, and a leaf is a constant of
/// the field or a symbol. The tree says how a function is written, not
/// what it equals: `x + x` and `2 x` are different trees of one function,
/// and the [`ElementaryRewriter`](rewriter::ElementaryRewriter) is what
/// identifies them.
///
/// # Why this shape
///
/// Division is a negative power and subtraction is a sum with a negation, so
/// the node set is closed under the operations of a field with no node of its
/// own for either, and a rewriter has one case less per operation. `D` and
/// `Integral` are nodes rather than methods so that a derivative can be
/// stated before it is evaluated, which is what lets a differential
/// equation be an equation between trees. The tree builds and does not
/// simplify, so a caller sees what they wrote and chooses when to normalize.
///
/// # Examples
///
/// Parsing and building give the same tree, and the tree prints back in the
/// syntax it was read from:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::{Elementary, ElementaryExpr};
/// use eqn_core::symbol::Symbol;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// let x = Expr::Symbol(Symbol::new("x"));
///
/// let built = Expr::elementary(Elementary::Sin, x.clone().pow(2));
/// assert_eq!(built, "sin(x^2)".parse::<Expr>().unwrap());
/// assert_eq!(built.to_string(), "sin(x^2)");
/// ```
///
/// A derivative is a node until the rewriter evaluates it. Symbols other
/// than the variable are constants for it, and an integer power may be
/// negative:
///
/// ```
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryExpr;
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_core::rewriter::Expression;
/// use eqn_core::symbol::Symbol;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// let rewriter = ElementaryRewriter::new();
///
/// let pending = Expr::d(Symbol::new("x"), "a / x".parse::<Expr>().unwrap());
/// assert_eq!(
///     pending.rewritten(&rewriter),
///     "-a x^-2".parse::<Expr>().unwrap().rewritten(&rewriter)
/// );
/// ```
///
/// A value of a symbol folds what is known and leaves a function where its
/// value is not an element of the field:
///
/// ```
/// use eqn_algebra::field::fraction::Fraction;
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_analysis::ElementaryExpr;
/// use eqn_core::evaluate::{Assignment, Evaluate};
/// use eqn_core::set::Z;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// let integer = |n: i64| Q::from(Fraction::integral(Z::from(n)));
///
/// let expr = "exp(x) + 2 x".parse::<Expr>().unwrap();
/// assert_eq!(
///     expr.evaluate(&Assignment::from([("x", integer(0))])),
///     Ok(integer(1))
/// );
/// assert!(
///     expr.evaluate(&Assignment::from([("x", integer(1))]))
///         .is_err()
/// );
/// ```
///
/// # See also
///
/// [`ElementaryRewriter`](rewriter::ElementaryRewriter) to normalize,
/// [`ElementaryExpr::integrated`] to evaluate an `Integral`,
/// [`ElementaryExpr::series`] to expand, and
/// [`DifferentialEquation`](differential_equation::DifferentialEquation) for
/// trees in which `D` names an unknown function. `eqn_poly` has the
/// polynomial and rational-function views that integration and the solvers
/// reduce to.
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

/// Evaluation by the field's operations, and by the values the elementary
/// functions have at the one point where they are known in a field.
///
/// NOTE: a function at any other constant stays in the tree, and so does the
/// inverse of zero. A derivative or an integral stays too, and the
/// assignment does not reach its variable of differentiation or
/// integration, which the node binds.
impl<F: Field> Evaluate for ElementaryExpr<F> {
    fn constant(value: F::Domain) -> Self {
        Self::Const(value)
    }

    fn as_constant(&self) -> Option<&F::Domain> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    fn bound_symbol(&self) -> Option<&Symbol<F::Domain>> {
        match self {
            Self::D { wrt, .. } | Self::Integral { wrt, .. } => Some(wrt),
            _ => None,
        }
    }

    fn fold_node(&mut self) {
        let folded = match self {
            Self::Const(_) | Self::Symbol(_) | Self::D { .. } | Self::Integral { .. } => None,
            Self::Neg(inner) => inner.as_constant().map(|value| F::negate(value.clone())),
            Self::Add(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    values
                        .into_iter()
                        .cloned()
                        .reduce(F::add)
                        .unwrap_or_else(F::zero)
                }),
            Self::Mul(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    values
                        .into_iter()
                        .cloned()
                        .reduce(F::multiply)
                        .unwrap_or_else(F::one)
                }),
            Self::Pow { base, exponent } => base
                .as_constant()
                .and_then(|value| Self::constant_power(value.clone(), *exponent)),
            Self::Fn(kind, argument) => argument
                .as_constant()
                .and_then(|value| kind.at_boundary::<F>(value)),
        };
        if let Some(value) = folded {
            *self = Self::Const(value);
        }
    }
}

impl<F: Field> ElementaryExpr<F> {
    /// `base^{exponent}` as an element by repeated squaring, inverting first
    /// for a negative exponent. There is none for a negative power of zero.
    fn constant_power(base: F::Domain, exponent: isize) -> Option<F::Domain> {
        let mut base = if exponent.is_negative() {
            if base == F::zero() {
                return None;
            }
            F::invert(base)
        } else {
            base
        };
        let mut exponent = exponent.unsigned_abs();
        let mut value = F::one();
        while exponent != 0 {
            if exponent % 2 == 1 {
                value = F::multiply(value, base.clone());
            }
            exponent /= 2;
            if exponent != 0 {
                base = F::multiply(base.clone(), base);
            }
        }
        Some(value)
    }
}

impl Elementary {
    /// The value of the function at `argument`, when `argument` is the one
    /// point where it is an element of every field: `exp 0 = 1`,
    /// `log 1 = 0`, `sin 0 = 0` and `cos 0 = 1`.
    fn at_boundary<F: Field>(self, argument: &F::Domain) -> Option<F::Domain> {
        match self {
            Self::Exp | Self::Cos if *argument == F::zero() => Some(F::one()),
            Self::Sin if *argument == F::zero() => Some(F::zero()),
            Self::Log if *argument == F::one() => Some(F::zero()),
            _ => None,
        }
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
///
/// # Mental model
///
/// The algebra that the trees of [`ElementaryExpr`] are elements of: addition
/// and multiplication build nodes, scalars of `F` act by multiplying by a
/// constant, and the derivations are the partial derivatives, one for each
/// symbol. It is the structure, as [`ElementaryExpr`] is the data.
///
/// # Why this shape
///
/// A function ring is exactly what a client of differentiation should ask
/// for. A bound on [`DifferentialRing`] says "a ring with derivations that
/// are additive, satisfy Leibniz and commute", and everything that follows
/// from those laws, as `d^2 = 0` does for differential forms, holds for
/// this ring and for any other that declares them. The operators only build
/// trees and the derivation only differentiates, so normal forms stay the
/// rewriter's business.
///
/// # Examples
///
/// The derivation is the rewriter's differentiation, applied at once, and
/// the laws it declares are the ones the rewriter satisfies:
///
/// ```
/// use eqn_algebra::differential::DifferentialRing;
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::rewriter::ElementaryRewriter;
/// use eqn_analysis::{ElementaryExpr, ElementaryFunctionRing};
/// use eqn_core::rewriter::Expression;
/// use eqn_core::symbol::Symbol;
///
/// type Expr = ElementaryExpr<(QAdd, QMul)>;
/// type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
/// let rewriter = ElementaryRewriter::new();
/// let (x, y) = (Symbol::new("x"), Symbol::new("y"));
///
/// let f = "x^2 y".parse::<Expr>().unwrap();
/// // Partial derivatives commute.
/// assert_eq!(
///     Functions::derive(Functions::derive(f.clone(), &x), &y).rewritten(&rewriter),
///     Functions::derive(Functions::derive(f, &y), &x).rewritten(&rewriter),
/// );
/// ```
///
/// Anything written against the structure takes this ring unchanged:
///
/// ```
/// use eqn_algebra::differential::DifferentialRing;
/// use eqn_algebra::number::{QAdd, QMul};
/// use eqn_analysis::ElementaryFunctionRing;
///
/// fn differentiable<R: DifferentialRing>() {}
/// differentiable::<ElementaryFunctionRing<(QAdd, QMul)>>();
/// ```
///
/// # See also
///
/// [`ElementaryDerivative`] for the derivation, and `eqn_diffgeom::Manifold`
/// for the use of this ring as the 0-forms of a manifold.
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
