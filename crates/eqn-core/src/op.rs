pub use eqn_macros::BinaryOperator;

use crate::set::Set;

// ================================================================================
// Traits
// ================================================================================

/// Represents a binary operation over a given domain.
pub trait BinaryOperator {
    /// The set the operation acts on.
    type Domain: Set;

    /// How the operator is spelled in source text: `a SYMBOL b`.
    const SYMBOL: &'static str;

    /// `Op(a, b)`.
    fn apply(a: Self::Domain, b: Self::Domain) -> Self::Domain;
}

/// Alias for a [`BinaryOperator`]'s Domain
pub type BinaryOperatorDomain<B> = <B as BinaryOperator>::Domain;

/// Marks a binary operation as associative:
///
/// `Op(Op(a, b), c) == Op(a, Op(b, c))` for all `a`, `b`, `c` in the domain.
pub trait Associative: BinaryOperator {}

/// Marks a binary operation as commutative:
///
/// `Op(a, b) == Op(b, a)` for all `a`, `b` in the domain.
pub trait Commutative: BinaryOperator {}

/// Marks a binary operation as idempotent:
///
/// `Op(a, a) == a` for all `a` in the domain.
pub trait Idempotent: BinaryOperator {}

/// Marks a binary operation as absorbing the operation `Other` on the
/// same domain:
///
/// `Op(a, Other(a, b)) == a` for all `a`, `b` in the domain.
pub trait Absorbs<Other: BinaryOperator<Domain = Self::Domain>>: BinaryOperator {}

/// Marks a binary operation as distributing over the operation `Other`
/// on the same domain, from both sides:
///
/// `Op(a, Other(b, c)) == Other(Op(a, b), Op(a, c))` and
/// `Op(Other(b, c), a) == Other(Op(b, a), Op(c, a))` for all `a`, `b`,
/// `c` in the domain.
pub trait DistributesOver<Other: BinaryOperator<Domain = Self::Domain>>: BinaryOperator {}

/// Marks a binary operation as having an identity element in the domain.
///
/// `identity()` is an element `e` such that for all `a` in the domain,
/// `Op(a, e) == Op(e, a) == a`.
///
/// NOTE: a function rather than a constant, because the identity of a
/// quotient is the reduced form of the parent's and reduction is not `const`.
pub trait Identity: BinaryOperator {
    /// The identity element.
    fn identity() -> BinaryOperatorDomain<Self>;
}

/// Marks a binary operation as having an inverse for every element in the
/// domain.
///
/// For all `a` in the domain, `inverse(a)` denotes the inverse element of `a`
/// with respect to `Op`.
pub trait Inverse: Identity {
    /// How "apply to the inverse" is spelled: `a INVERSE_SYMBOL b` is
    /// `Op(a, inverse(b))`, and `INVERSE_SYMBOL a` is `inverse(a)`.
    const INVERSE_SYMBOL: &'static str;

    /// The inverse of `a`.
    fn inverse(a: BinaryOperatorDomain<Self>) -> BinaryOperatorDomain<Self>;
}
