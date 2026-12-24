use eqn_core::evaluate::Evaluate;
use eqn_core::op::{Associative, BinaryOperator, Identity};
use eqn_core::rewriter::Expression;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

/// Commutative monoids with a compatible total order.
pub mod ordered;
mod parse;
mod print;
/// Rewriters that canonicalize monoid expressions.
pub mod rewriter;
/// Word equations with one unknown in a free monoid.
pub mod word;

/// An element of a monoid.
pub type MonoidElem<M> = <M as Monoid>::Domain;

/// A monoid: a domain paired with an associative operator that has an
/// identity element. Both laws are demanded as bounds, so an operator
/// must declare them to qualify.
///
/// # Mental model
///
/// The weakest structure the library speaks of: things you can multiply, in
/// order, with a "do nothing" element. Strings under concatenation, the
/// integers under addition, functions under composition. Everything higher
/// (groups, rings, modules) is a monoid with something added, so what is
/// true here is true of all of them.
///
/// # Why this shape
///
/// A monoid is a one-tuple of an operator, `(Op,)`, and the trait is
/// implemented for that tuple rather than asked of the operator. The tuple
/// is zero-sized, so the structure costs nothing to name, and the same
/// operator can take part in several structures (addition is a monoid by
/// itself and the first half of a ring) without the operator having to
/// know which.
///
/// Associativity is what makes the expression type
/// [`MonoidExpr`] a flat list: `(a b) c` and `a (b c)` are the same product.
/// Identity is what lets the rewriter drop the neutral element. Nothing
/// else is assumed, so the rewriter for this rung never reorders factors.
///
/// # Examples
///
/// Rewriting uses exactly the laws the monoid has. Under multiplication
/// of integers, which commutes, constants gather and symbols sort; with
/// only the monoid laws, the order of factors is kept.
///
/// ```
/// use eqn_algebra::monoid::MonoidExpr;
/// use eqn_algebra::monoid::rewriter::{CommutativeMonoidRewriter, NonCommutativeMonoidRewriter};
/// use eqn_algebra::number::ZMul;
/// use eqn_core::rewriter::Expression;
///
/// type Expr = MonoidExpr<(ZMul,)>;
///
/// let product = "x * 2 * y * 3 * x".parse::<Expr>().unwrap();
///
/// assert_eq!(
///     product.rewritten(&CommutativeMonoidRewriter::new()),
///     "6 * x * x * y".parse::<Expr>().unwrap()
/// );
/// assert_eq!(
///     product.rewritten(&NonCommutativeMonoidRewriter::new()),
///     product
/// );
/// ```
///
/// A monoid is a one-tuple, so the identity and the product are called on
/// the type:
///
/// ```
/// use eqn_algebra::monoid::Monoid;
/// use eqn_algebra::number::ZAdd;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd,);
///
/// assert_eq!(Integers::identity(), Z::from(0));
/// assert_eq!(Integers::apply(Z::from(2), Z::from(3)), Z::from(5));
/// ```
///
/// # See also
///
/// [`Group`](crate::group::Group) adds inverses,
/// [`word`] solves equations in the free monoid, and
/// [`SemiRing`](crate::ring::SemiRing) pairs a commutative monoid with a
/// second one.
pub trait Monoid {
    /// The underlying set.
    type Domain: Set;
    /// The monoid operation.
    type Operator: BinaryOperator<Domain = Self::Domain> + Associative + Identity;

    /// The identity element.
    fn identity() -> MonoidElem<Self> {
        <Self::Operator as Identity>::identity()
    }

    /// Source spelling of the operation.
    const SYMBOL: &'static str = <Self::Operator as BinaryOperator>::SYMBOL;

    /// The product `lhs * rhs`.
    fn apply(lhs: MonoidElem<Self>, rhs: MonoidElem<Self>) -> MonoidElem<Self> {
        <Self::Operator as BinaryOperator>::apply(lhs, rhs)
    }
}

/// A monoid is one associative operation with an identity, as a one-tuple;
/// its domain is the operation's.
impl<Op> Monoid for (Op,)
where
    Op: BinaryOperator + Associative + Identity,
{
    type Domain = Op::Domain;
    type Operator = Op;
}

/// An expression tree over a monoid: constants, named symbols, and n-ary
/// applications of the monoid's operator.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub enum MonoidExpr<M: Monoid> {
    /// An element of the monoid.
    Const(MonoidElem<M>),
    /// A variable.
    Symbol(Symbol<M::Domain>),
    /// The product `a_1 * ... * a_n`, in order.
    Op(Vec<MonoidExpr<M>>),
}

impl<M: Monoid> MonoidExpr<M> {
    /// Wraps a domain element as a constant expression.
    #[inline]
    pub const fn constant(value: M::Domain) -> Self {
        Self::Const(value)
    }

    /// The product `self * rhs`, as one flat application.
    pub fn apply(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Op(mut lhs), Self::Op(rhs)) => {
                lhs.extend(rhs);
                Self::Op(lhs)
            }
            (Self::Op(mut lhs), rhs) => {
                lhs.push(rhs);
                Self::Op(lhs)
            }
            (lhs, Self::Op(rhs)) => {
                let mut v = vec![lhs];
                v.extend(rhs);
                Self::Op(v)
            }
            (lhs, rhs) => Self::Op(vec![lhs, rhs]),
        }
    }
}

impl<M: Monoid> Expression for MonoidExpr<M> {
    type Domain = M::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &[],
            Self::Op(v) => v,
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &mut [],
            Self::Op(v) => v,
        }
    }

    fn as_symbol(&self) -> Option<&Symbol<Self::Domain>> {
        match self {
            Self::Symbol(s) => Some(s),
            _ => None,
        }
    }
}

impl<D: Set, M: Monoid<Domain = D>> From<Symbol<D>> for MonoidExpr<M> {
    fn from(value: Symbol<D>) -> Self {
        Self::Symbol(value)
    }
}

/// Evaluation by the monoid's operation: a product of constants is the
/// constant product, and the empty product is the identity.
impl<M: Monoid> Evaluate for MonoidExpr<M> {
    fn constant(value: M::Domain) -> Self {
        Self::Const(value)
    }

    fn as_constant(&self) -> Option<&M::Domain> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    fn fold_node(&mut self) {
        let Self::Op(operands) = self else { return };
        let Some(values) = operands
            .iter()
            .map(Self::as_constant)
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        let product = values
            .into_iter()
            .cloned()
            .reduce(M::apply)
            .unwrap_or_else(M::identity);
        *self = Self::Const(product);
    }
}
