use std::num::NonZeroUsize;

use eqn_core::evaluate::Evaluate;
use eqn_core::op::{Associative, BinaryOperator, Commutative, Idempotent, Identity, Inverse};
use eqn_core::rewriter::Expression;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

/// The additive monoid of a semiring.
pub mod additive;
/// The ring `R[i]` of a commutative ring `R` with a square root of `-1`
/// adjoined.
pub mod complex;
pub mod domain;
/// Ideals and maximal ideals of a ring.
pub mod ideal;
mod ops;
mod parse;
mod print;
/// Quotient rings by an ideal.
pub mod quotient;
/// Rewriters that canonicalize semiring and ring expressions.
pub mod rewriter;

// ================================================================================
// Ring
// ================================================================================

/// Alias for Ring's domain.
pub type RingElem<S> = <S as SemiRing>::Domain;

/// Alias for Ring's add operation
pub type RingAdd<S> = <S as SemiRing>::Addition;

/// Alias for Ring's mul operation
pub type RingMul<S> = <S as SemiRing>::Multiplication;

/// A semi-ring: addition forms a commutative monoid, multiplication forms a
/// monoid. Distributivity and annihilation (`0 * a = 0`) relate the two
/// operators and cannot be encoded as bounds; they are part of the contract.
///
/// # Mental model
///
/// Numbers you can add and multiply but not necessarily subtract: the
/// naturals, the non-negative reals, truth values under "or" and "and", and
/// the max-plus numbers of scheduling. Two operations on one set, linked by
/// distributivity. A structure with only these laws has sums and products
/// to simplify, and nothing to cancel.
///
/// # Why this shape
///
/// A semiring is a pair of operator types `(Add, Mul)`, and the two operators
/// must agree on their domain. That the pair is a ring, a field or a
/// tropical semiring is then decided by which further laws the two types
/// declare, so a structure is not made by listing facts about it but found
/// by what its operations already say. `from_usize` is the unique semiring
/// map from the naturals, which every semiring has; it is how a literal
/// `3` is read in any of them.
///
/// Distributivity relates two operators and cannot be a bound on either
/// alone, so it stays part of the contract and is covered by each
/// instance's tests, while the laws that can be bounds (associativity,
/// commutativity of addition, identities) are.
///
/// # Examples
///
/// The natural numbers are a semiring and not a ring: there is no
/// subtraction, so everything that needs negation is unavailable for them,
/// and the compiler says so.
///
/// ```
/// use eqn_algebra::number::{NAdd, NMul};
/// use eqn_algebra::ring::SemiRing;
///
/// type Naturals = (NAdd, NMul);
///
/// assert_eq!(
///     Naturals::from_usize(5),
///     Naturals::add(Naturals::from_usize(2), Naturals::from_usize(3))
/// );
/// assert_eq!(
///     Naturals::multiply(Naturals::zero(), Naturals::from_usize(7)),
///     Naturals::zero()
/// );
/// ```
///
/// ```compile_fail,E0277
/// use eqn_algebra::number::{NAdd, NMul};
/// use eqn_algebra::ring::Ring;
///
/// fn needs_ring<R: Ring>() {}
/// // The naturals cannot be negated.
/// needs_ring::<(NAdd, NMul)>();
/// ```
///
/// # See also
///
/// [`Ring`] when addition has inverses,
/// [`IdempotentSemiRing`] and [`tropical`](crate::tropical) for semirings
/// whose addition is idempotent.
pub trait SemiRing {
    /// The underlying set.
    type Domain: Set;

    /// The addition operator for this semi-ring.
    ///
    /// Should be associative, commutative, and have an identity element.
    type Addition: BinaryOperator<Domain = Self::Domain> + Associative + Commutative + Identity;

    /// The multiplication operator for this semi-ring.
    ///
    /// Should be associative and have an identity element.
    type Multiplication: BinaryOperator<Domain = Self::Domain> + Associative + Identity;

    /// Addition's identity
    fn zero() -> RingElem<Self> {
        <Self::Addition as Identity>::identity()
    }

    /// Multiplication's identity
    fn one() -> RingElem<Self> {
        <Self::Multiplication as Identity>::identity()
    }

    /// Source spelling of addition.
    const ADD_SYMBOL: &'static str = <Self::Addition as BinaryOperator>::SYMBOL;

    /// Source spelling of multiplication.
    const MUL_SYMBOL: &'static str = <Self::Multiplication as BinaryOperator>::SYMBOL;

    /// The sum `a + b`.
    fn add(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self> {
        <Self::Addition as BinaryOperator>::apply(a, b)
    }

    /// The product `a * b`.
    fn multiply(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self> {
        <Self::Multiplication as BinaryOperator>::apply(a, b)
    }

    /// `n * ONE`: the image of `n` under the unique semi-ring map from the
    /// naturals, computed by double-and-add in `O(log n)` additions.
    fn from_usize(mut n: usize) -> RingElem<Self> {
        let mut acc = Self::zero();
        let mut power = Self::one();
        while n > 0 {
            if n & 1 == 1 {
                acc = Self::add(acc, power.clone());
            }
            n >>= 1;
            if n > 0 {
                power = Self::add(power.clone(), power);
            }
        }
        acc
    }
}

/// A semi-ring is an addition and a multiplication on one domain, as a pair.
impl<A, M> SemiRing for (A, M)
where
    A: BinaryOperator + Associative + Commutative + Identity,
    M: BinaryOperator<Domain = A::Domain> + Associative + Identity,
{
    type Domain = A::Domain;
    type Addition = A;
    type Multiplication = M;
}

/// A ring: a semi-ring whose addition also has inverses.
///
/// # Mental model
///
/// Numbers with `+`, `-` and `*`: the integers, polynomials, square
/// matrices, the integers modulo `n`. Multiplication need not commute
/// and need not be cancellable.
///
/// # Why this shape
///
/// A ring is a [`SemiRing`] whose additive operator declares an
/// [`Inverse`]. There is no separate subtraction or negation to
/// implement: the blanket impl derives it, so the moment an operator pair
/// has additive inverses every ring rewriter applies.
///
/// # Examples
///
/// Subtraction and negation are the additive inverse. A rewriter spends
/// exactly the laws its structure has. Both rewriters below cancel `x y`
/// in `x * (y + 2) - x * y`, but only the commutative-ring one may move the
/// constant in front of `x`; the ring rewriter must keep the factors in
/// the order written.
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::rewriter::{CommutativeRingRewriter, RingRewriter};
/// use eqn_algebra::ring::{Ring, RingExpr};
/// use eqn_core::rewriter::Expression;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
/// type Expr = RingExpr<Integers>;
///
/// assert_eq!(Integers::negate(Z::from(4)), Z::from(-4));
///
/// let expr = "x * (y + 2) - x * y".parse::<Expr>().unwrap();
/// assert_eq!(
///     expr.rewritten(&CommutativeRingRewriter::new()),
///     "2 * x".parse::<Expr>().unwrap()
/// );
/// assert_eq!(
///     expr.rewritten(&RingRewriter::new()),
///     "x * 2".parse::<Expr>().unwrap()
/// );
/// ```
///
/// # See also
///
/// [`CommutativeRing`], [`ideal`] and [`quotient`] for quotient rings,
/// [`complex`] for adjoining `i`, and [`domain`] for the rungs between
/// rings and fields.
pub trait Ring: SemiRing<Addition: Inverse> {
    /// Source spelling of subtraction and negation.
    const SUB_SYMBOL: &'static str = <Self::Addition as Inverse>::INVERSE_SYMBOL;

    /// The additive inverse.
    fn negate(a: RingElem<Self>) -> RingElem<Self>;
}

/// Any semi-ring with invertible addition is a ring for free.
impl<SR: SemiRing> Ring for SR
where
    SR::Addition: Inverse,
{
    fn negate(a: RingElem<Self>) -> RingElem<Self> {
        <SR::Addition as Inverse>::inverse(a)
    }
}

/// A ring whose multiplication is also commutative.
///
/// In addition to the ring laws, `a * b` must equal `b * a` for every pair of
/// elements in the domain. [`Commutative`] declares this law.
///
/// # Why it matters
///
/// This is the rung where algebra starts to look like school algebra:
/// factors sort, repeated factors become powers, `x y - y x` is `0`. It
/// is also the hypothesis of almost everything polynomial: rings of
/// polynomials, ideals with Groebner bases and resultants are built over a
/// commutative ring, and matrix rings are the standard example of a ring
/// that is not one.
pub trait CommutativeRing: Ring<Multiplication: Commutative> {}

/// Classifies every ring with a commutative multiplication as a commutative
/// ring.
impl<R> CommutativeRing for R
where
    R: Ring,
    R::Multiplication: Commutative,
{
}

/// An expression tree over a semi-ring: constants, named symbols, n-ary sums
/// and products, and powers (repeated multiplication, exponent >= 1).
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub enum SemiRingExpr<SR: SemiRing> {
    /// An element of the semiring.
    Const(SR::Domain),
    /// A variable.
    Symbol(Symbol<SR::Domain>),
    /// `a_1 + ... + a_n`
    Add(Vec<SemiRingExpr<SR>>),
    /// `a_1 * ... * a_n`, in order.
    Mul(Vec<SemiRingExpr<SR>>),
    /// `base^{exponent}`
    Pow {
        /// The base.
        base: Box<SemiRingExpr<SR>>,
        /// The exponent, at least `1`.
        exponent: NonZeroUsize,
    },
}

impl<SR: SemiRing> Expression for SemiRingExpr<SR> {
    type Domain = SR::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &[],
            Self::Pow { base, .. } => std::slice::from_ref(base),
            Self::Add(v) | Self::Mul(v) => v,
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &mut [],
            Self::Pow { base, .. } => std::slice::from_mut(base),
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

impl<D: Set, SR: SemiRing<Domain = D>> From<Symbol<D>> for SemiRingExpr<SR> {
    fn from(value: Symbol<D>) -> Self {
        Self::Symbol(value)
    }
}

impl<SR: SemiRing> SemiRingExpr<SR> {
    /// `base^{exponent}` as an element, by repeated squaring.
    fn constant_power(base: SR::Domain, exponent: NonZeroUsize) -> SR::Domain {
        let mut exponent = exponent.get();
        let mut base = base;
        let mut value: Option<SR::Domain> = None;
        loop {
            if exponent % 2 == 1 {
                value = Some(match value {
                    Some(value) => SR::multiply(value, base.clone()),
                    None => base.clone(),
                });
            }
            exponent /= 2;
            if exponent == 0 {
                return value.expect("a positive exponent has a set bit");
            }
            base = SR::multiply(base.clone(), base);
        }
    }
}

/// Evaluation by the semiring's two operations: sums and products of
/// constants are the constant sums and products, the empty sum is zero and
/// the empty product is one.
impl<SR: SemiRing> Evaluate for SemiRingExpr<SR> {
    fn constant(value: SR::Domain) -> Self {
        Self::Const(value)
    }

    fn as_constant(&self) -> Option<&SR::Domain> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    fn fold_node(&mut self) {
        let folded = match self {
            Self::Const(_) | Self::Symbol(_) => None,
            Self::Add(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    values
                        .into_iter()
                        .cloned()
                        .reduce(SR::add)
                        .unwrap_or_else(SR::zero)
                }),
            Self::Mul(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    values
                        .into_iter()
                        .cloned()
                        .reduce(SR::multiply)
                        .unwrap_or_else(SR::one)
                }),
            Self::Pow { base, exponent } => base
                .as_constant()
                .map(|value| Self::constant_power(value.clone(), *exponent)),
        };
        if let Some(value) = folded {
            *self = Self::Const(value);
        }
    }
}

// ================================================================================
// Ring expressions
// ================================================================================

/// An expression tree over a ring; `Neg` is the additive inverse, which is
/// what distinguishes it from [`SemiRingExpr`].
///
/// # Examples
///
/// Giving values to the symbols folds the tree to an element of the ring,
/// with the ring's own operations. A symbol left out stays, and what is left
/// of the expression comes back instead:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::RingExpr;
/// use eqn_core::evaluate::{Assignment, Evaluate};
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// type Expr = RingExpr<(ZAdd, ZMul)>;
///
/// let expr = "x^2 - 3*x*y".parse::<Expr>().unwrap();
///
/// let values = Assignment::from([("x", Z::from(2)), ("y", Z::from(5))]);
/// assert_eq!(expr.evaluate(&values), Ok(Z::from(-26)));
///
/// let error = expr
///     .evaluate(&Assignment::from([("x", Z::from(2))]))
///     .unwrap_err();
/// assert_eq!(error.unassigned(), [Symbol::new("y")].iter().collect());
/// ```
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub enum RingExpr<R: Ring> {
    /// An element of the ring.
    Const(R::Domain),
    /// A variable.
    Symbol(Symbol<R::Domain>),
    /// The additive inverse `-a`.
    Neg(Box<RingExpr<R>>),
    /// `a_1 + ... + a_n`
    Add(Vec<RingExpr<R>>),
    /// `a_1 * ... * a_n`, in order.
    Mul(Vec<RingExpr<R>>),
    /// `base^{exponent}`
    Pow {
        /// The base.
        base: Box<RingExpr<R>>,
        /// The exponent, at least `1`.
        exponent: NonZeroUsize,
    },
}

impl<R: Ring> Expression for RingExpr<R> {
    type Domain = R::Domain;

    fn children(&self) -> &[Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &[],
            Self::Neg(inner) | Self::Pow { base: inner, .. } => std::slice::from_ref(inner),
            Self::Add(v) | Self::Mul(v) => v,
        }
    }

    fn children_mut(&mut self) -> &mut [Self] {
        match self {
            Self::Const(_) | Self::Symbol(_) => &mut [],
            Self::Neg(inner) | Self::Pow { base: inner, .. } => std::slice::from_mut(inner),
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

impl<R: Ring> From<Symbol<R::Domain>> for RingExpr<R> {
    fn from(sym: Symbol<R::Domain>) -> Self {
        Self::Symbol(sym)
    }
}

/// Evaluation by the ring's operations: as for a semiring, and a negation
/// of a constant is its additive inverse.
impl<R: Ring> Evaluate for RingExpr<R> {
    fn constant(value: R::Domain) -> Self {
        Self::Const(value)
    }

    fn as_constant(&self) -> Option<&R::Domain> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    fn fold_node(&mut self) {
        let folded = match self {
            Self::Const(_) | Self::Symbol(_) => None,
            Self::Neg(inner) => inner.as_constant().map(|value| R::negate(value.clone())),
            Self::Add(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    values
                        .into_iter()
                        .cloned()
                        .reduce(R::add)
                        .unwrap_or_else(R::zero)
                }),
            Self::Mul(operands) => operands
                .iter()
                .map(Self::as_constant)
                .collect::<Option<Vec<_>>>()
                .map(|values| {
                    values
                        .into_iter()
                        .cloned()
                        .reduce(R::multiply)
                        .unwrap_or_else(R::one)
                }),
            Self::Pow { base, exponent } => base
                .as_constant()
                .map(|value| SemiRingExpr::<R>::constant_power(value.clone(), *exponent)),
        };
        if let Some(value) = folded {
            *self = Self::Const(value);
        }
    }
}

/// Lowers to the semi-ring tree by encoding `Neg(x)` as `(-1) * x`
/// (`-1` = the additive inverse of one, which is central in every ring).
impl<R: Ring> From<RingExpr<R>> for SemiRingExpr<R> {
    fn from(expr: RingExpr<R>) -> Self {
        match expr {
            RingExpr::Const(c) => Self::Const(c),
            RingExpr::Symbol(s) => Self::Symbol(s),
            RingExpr::Neg(inner) => {
                Self::Mul(vec![Self::Const(R::negate(R::one())), (*inner).into()])
            }
            RingExpr::Add(v) => Self::Add(v.into_iter().map(Into::into).collect()),
            RingExpr::Mul(v) => Self::Mul(v.into_iter().map(Into::into).collect()),
            RingExpr::Pow { base, exponent } => Self::Pow {
                base: Box::new((*base).into()),
                exponent,
            },
        }
    }
}

impl<R: Ring> From<SemiRingExpr<R>> for RingExpr<R> {
    fn from(expr: SemiRingExpr<R>) -> Self {
        match expr {
            SemiRingExpr::Const(c) => Self::Const(c),
            SemiRingExpr::Symbol(s) => Self::Symbol(s),
            SemiRingExpr::Add(v) => Self::Add(v.into_iter().map(Into::into).collect()),
            SemiRingExpr::Mul(v) => Self::Mul(v.into_iter().map(Into::into).collect()),
            SemiRingExpr::Pow { base, exponent } => Self::Pow {
                base: Box::new((*base).into()),
                exponent,
            },
        }
    }
}

/// A semi-ring whose addition is idempotent, such as the max-plus
/// semi-ring: `a + a = a`. [`Idempotent`] declares this law.
pub trait IdempotentSemiRing: SemiRing<Addition: Idempotent> {
    /// The natural order: `a \le b` exactly when `a + b = b`.
    fn le(a: &RingElem<Self>, b: &RingElem<Self>) -> bool {
        Self::add(a.clone(), b.clone()) == *b
    }
}

/// Classifies every semi-ring with an idempotent addition as an
/// idempotent semi-ring.
impl<S> IdempotentSemiRing for S
where
    S: SemiRing,
    S::Addition: Idempotent,
{
}
