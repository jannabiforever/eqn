use eqn_core::op::{Associative, BinaryOperator, Identity};
use eqn_core::rewriter::Expression;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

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
