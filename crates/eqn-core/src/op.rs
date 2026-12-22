pub use eqn_macros::BinaryOperator;

use crate::set::Set;

// ================================================================================
// Traits
// ================================================================================

/// A binary operation over a given domain.
///
/// # Mental model
///
/// The operator is a type, not a value. It carries no data: `Sum` is "the
/// operation +" in the way that `\mathbb{Z}` is "the integers", and
/// `Sum::apply(a, b)` is `a + b`. The laws it obeys are the other traits
/// of this module implemented for that same type, and a structure such as
/// a group is nothing more than operator types whose declared laws satisfy
/// its definition.
///
/// # Why this shape
///
/// If an operation were a function value, its laws would be facts about a
/// value and could only be checked at run time. As a type, a law becomes a
/// trait implementation, and a function that needs the law writes it as a
/// bound. Two operations on the same set (addition and multiplication on
/// the integers) are two types, so a rewriter can be told which is which
/// without strings or flags, and the compiler tells `a + b` from `a * b`
/// even when both are `fn(i64, i64) -> i64`.
///
/// The operation also carries its spelling, [`SYMBOL`](Self::SYMBOL), so
/// the parser, the printer and the LaTeX writer all read it from the one
/// declaration instead of agreeing on it by convention.
///
/// # Examples
///
/// Two operators on one set, told apart by type:
///
/// ```
/// use std::ops::{Add, Mul};
///
/// use eqn_core::op::BinaryOperator;
///
/// #[derive(BinaryOperator)]
/// #[operator(domain = i64, symbol = "+", apply = Add::add)]
/// struct Sum;
///
/// #[derive(BinaryOperator)]
/// #[operator(domain = i64, symbol = "*", apply = Mul::mul)]
/// struct Product;
///
/// fn twice<Op: BinaryOperator>(a: Op::Domain) -> Op::Domain
/// where
///     Op::Domain: Clone,
/// {
///     Op::apply(a.clone(), a)
/// }
///
/// assert_eq!(twice::<Sum>(5), 10);
/// assert_eq!(twice::<Product>(5), 25);
/// assert_eq!(Sum::SYMBOL, "+");
/// ```
///
/// # See also
///
/// The laws an operator can declare: [`Associative`], [`Commutative`],
/// [`Idempotent`], [`Identity`], [`Inverse`], [`Absorbs`] and
/// [`DistributesOver`].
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
///
/// # Why it matters
///
/// Associativity is what lets an expression forget its brackets. A tree
/// `(a b) c` and `a (b c)` are one n-ary product `a b c`, so the expression
/// types of `eqn-algebra` store products as flat lists and the rewriters
/// flatten nested applications. An operator that does not declare it is
/// never flattened.
///
/// Like every law marker, this is a promise the compiler cannot check.
/// Back it with a test on real elements, including ones a reduction
/// changes.
pub trait Associative: BinaryOperator {}

/// Marks a binary operation as commutative:
///
/// `Op(a, b) == Op(b, a)` for all `a`, `b` in the domain.
///
/// # Why it matters
///
/// Commutativity lets a rewriter sort the factors of a product into one
/// canonical order, and lets a solver move terms across an equation. The
/// difference is visible in the answers: `x + y - x = 3` solved for `y` is
/// `3` where the operation is commutative and the conjugate `-x + 3 + x`
/// where it is not.
pub trait Commutative: BinaryOperator {}

/// Marks a binary operation as idempotent:
///
/// `Op(a, a) == a` for all `a` in the domain.
///
/// # Why it matters
///
/// Repeated operands can be dropped: `a \vee a` is `a`. This is what
/// separates a lattice's join and meet from a group's operation, and it is
/// why lattice rewriters deduplicate where group rewriters collect powers.
pub trait Idempotent: BinaryOperator {}

/// Marks a binary operation as absorbing the operation `Other` on the
/// same domain:
///
/// `Op(a, Other(a, b)) == a` for all `a`, `b` in the domain.
///
/// Lattices have this law twice, `a \vee (a \wedge b) = a` and
/// `a \wedge (a \vee b) = a`, and it is what lets a rewriter delete a term
/// that another term already covers.
pub trait Absorbs<Other: BinaryOperator<Domain = Self::Domain>>: BinaryOperator {}

/// Marks a binary operation as distributing over the operation `Other`
/// on the same domain, from both sides:
///
/// `Op(a, Other(b, c)) == Other(Op(a, b), Op(a, c))` and
/// `Op(Other(b, c), a) == Other(Op(b, a), Op(c, a))` for all `a`, `b`,
/// `c` in the domain.
///
/// Multiplication distributing over addition is the one law that relates
/// the two operations of a ring, and it is what licenses expanding
/// `a (b + c)`. It relates two operators, so it is a bound between two
/// types rather than a flag on one.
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
