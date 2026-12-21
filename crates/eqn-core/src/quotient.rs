use std::marker::PhantomData;

use crate::op::BinaryOperator;
use crate::set::Set;

// ================================================================================
// Equivalences and normal forms
// ================================================================================

/// An equivalence relation on `X`.
///
/// Implementations must be reflexive, symmetric and transitive. Rust cannot
/// verify these laws, so implementations should cover them with tests.
pub trait Equivalence<X: Set> {
    /// Whether `a` and `b` lie in the same class.
    fn equivalent(a: &X, b: &X) -> bool;
}

/// A choice of one representative in each class of an equivalence on `X`.
///
/// `reduce` must be idempotent, and `reduce(a) == reduce(b)` exactly when
/// `a` and `b` are equivalent. Rust cannot verify this, so a normal form
/// should be tested against the [`Equivalence`] it represents.
///
/// # Why a function rather than a relation
///
/// A relation answers "are these two the same?" one pair at a time. A normal
/// form answers it once per element, and then sameness is `==`, which is
/// what [`Set`] promises and what hash maps, sorting and deduplication
/// already use. Every quotient in the library (integers modulo `n`, a group
/// modulo a normal subgroup, a ring modulo an ideal, fractions in lowest
/// terms) is a [`Quotient`] over a normal form, and each of them is
/// therefore a [`Set`] again without further work.
///
/// The price is that a normal form must be computable. Where it is not,
/// there is no quotient to build, and that is a fact about the mathematics
/// that the type system reports honestly.
pub trait NormalForm<X: Set> {
    /// The representative of the class of `element`.
    fn reduce(element: X) -> X;
}

/// A congruence for the operation `Op`: a normal form on the domain of `Op`
/// whose classes `Op` respects, so that the class of `Op(a, b)` depends only
/// on the classes of `a` and `b`:
///
/// `reduce(Op(a, b)) == reduce(Op(reduce(a), reduce(b)))` for all `a`, `b`.
///
/// Rust cannot verify this law, so implementations should cover it with
/// tests on representatives that `reduce` changes.
pub trait Congruence<Op: BinaryOperator>: NormalForm<Op::Domain> {}

// ================================================================================
// Quotients
// ================================================================================

/// The quotient set `X / N`. A value is a class of `X` modulo `N`, held by
/// the representative `N` chooses, so equality of classes is equality of
/// representatives.
///
/// # Mental model
///
/// A class is stored as its representative and nothing else. Making one
/// reduces, so a `Quotient` is never in an unreduced state and `==`,
/// `Hash` and `Ord` need no extra care. Elements of `Z / 5` are the
/// numbers `0` to `4`, and `Quotient::new(Z::from(12))` is `2`.
///
/// # Why this shape
///
/// The relation is a type parameter and the representative is the whole
/// value, so a quotient costs what `X` costs and two quotients of the same
/// set by different relations are different types that cannot be mixed up.
/// Structure descends through it: an operation on `X` that is a
/// [`Congruence`] for the normal form is an operation on the quotient, by
/// applying it on representatives and reducing.
///
/// # Examples
///
/// The integers modulo 5, with a normal form that picks `0..5`:
///
/// ```
/// use eqn_core::quotient::{NormalForm, Quotient};
/// use eqn_core::set::Z;
///
/// struct Mod5;
///
/// impl NormalForm<Z> for Mod5 {
///     fn reduce(element: Z) -> Z {
///         ((element % 5) + 5) % 5
///     }
/// }
///
/// type Z5 = Quotient<Z, Mod5>;
///
/// assert_eq!(Z5::new(Z::from(12)), Z5::new(Z::from(-3)));
/// assert_eq!(Z5::new(Z::from(12)).representative(), &Z::from(2));
/// ```
///
/// Different relations give different types, so mixing them does not
/// compile:
///
/// ```compile_fail,E0308
/// use eqn_core::quotient::{NormalForm, Quotient};
/// use eqn_core::set::Z;
///
/// struct Mod5;
/// struct Mod7;
///
/// impl NormalForm<Z> for Mod5 {
///     fn reduce(element: Z) -> Z {
///         ((element % 5) + 5) % 5
///     }
/// }
/// impl NormalForm<Z> for Mod7 {
///     fn reduce(element: Z) -> Z {
///         ((element % 7) + 7) % 7
///     }
/// }
///
/// let a: Quotient<Z, Mod5> = Quotient::new(Z::from(1));
/// let b: Quotient<Z, Mod7> = Quotient::new(Z::from(1));
/// let _ = a == b;
/// ```
///
/// # See also
///
/// In `eqn-algebra`: quotient groups, quotient rings and fields of
/// fractions, each built by supplying the normal form of one construction.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
#[derive_where(Hash, Ord, PartialOrd; X)]
pub struct Quotient<X: Set, N: NormalForm<X>> {
    representative: X,
    #[derive_where(skip)]
    normal_form: PhantomData<N>,
}

impl<X: Set, N: NormalForm<X>> Quotient<X, N> {
    /// The class of `element`.
    pub fn new(element: X) -> Self {
        Self {
            representative: N::reduce(element),
            normal_form: PhantomData,
        }
    }

    /// The chosen representative of this class.
    pub const fn representative(&self) -> &X {
        &self.representative
    }

    /// The chosen representative of this class, by value.
    pub fn into_representative(self) -> X {
        self.representative
    }
}

impl<X: Set, N: NormalForm<X>> Set for Quotient<X, N> {}

/// The class of an element.
impl<X: Set, N: NormalForm<X>> From<X> for Quotient<X, N> {
    fn from(element: X) -> Self {
        Self::new(element)
    }
}

/// Reads a representative and takes its class.
impl<X, N> std::str::FromStr for Quotient<X, N>
where
    X: Set + std::str::FromStr,
    N: NormalForm<X>,
{
    type Err = X::Err;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        s.parse().map(Self::new)
    }
}

/// A class is written as its chosen representative.
impl<X, N> eqn_parser::ToAst for Quotient<X, N>
where
    X: Set + eqn_parser::ToAst,
    N: NormalForm<X>,
{
    fn notation() -> anyhow::Result<eqn_parser::Grammar> {
        X::notation()
    }

    fn to_ast(&self) -> eqn_parser::Ast {
        self.representative.to_ast()
    }
}

/// Prints the chosen representative, which
/// [`FromStr`](std::str::FromStr) reads back.
impl<X, N> std::fmt::Display for Quotient<X, N>
where
    X: Set + std::fmt::Display,
    N: NormalForm<X>,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.representative, f)
    }
}

#[cfg(test)]
mod tests {
    use std::hash::{DefaultHasher, Hash, Hasher};

    use num_integer::Integer;

    use super::*;
    use crate::set::Z;

    /// `x \mapsto x \bmod 2`
    struct Mod2;

    impl NormalForm<Z> for Mod2 {
        fn reduce(element: Z) -> Z {
            element.mod_floor(&Z::from(2))
        }
    }

    /// Same parity, stated independently of the normal form.
    struct SameParity;

    impl Equivalence<Z> for SameParity {
        fn equivalent(a: &Z, b: &Z) -> bool {
            (a - b) % Z::from(2) == Z::ZERO
        }
    }

    type Parity = Quotient<Z, Mod2>;

    #[test]
    fn classes_are_equal_exactly_when_the_relation_holds() {
        for a in (-3..=3).map(Z::from) {
            for b in (-3..=3).map(Z::from) {
                assert_eq!(
                    Parity::new(a.clone()) == Parity::new(b.clone()),
                    SameParity::equivalent(&a, &b)
                );
            }
        }
    }

    #[test]
    fn hash_and_order_agree_with_equality() {
        fn hash(class: &Parity) -> u64 {
            let mut hasher = DefaultHasher::new();
            class.hash(&mut hasher);
            hasher.finish()
        }

        for a in (-3..=3).map(Z::from) {
            for b in (-3..=3).map(Z::from) {
                let (lhs, rhs) = (Parity::new(a.clone()), Parity::new(b));

                if lhs == rhs {
                    assert_eq!(hash(&lhs), hash(&rhs));
                }
                assert_eq!(lhs == rhs, lhs.cmp(&rhs).is_eq());
            }
        }

        assert!(Parity::new(Z::from(2)) < Parity::new(Z::from(-3)));
    }

    #[test]
    fn parsing_and_conversion_take_the_class_of_the_representative() {
        assert_eq!("7".parse::<Parity>().unwrap(), Parity::new(Z::from(1)));
        assert_eq!(Parity::from(Z::from(-4)), Parity::new(Z::from(0)));
        assert!("x".parse::<Parity>().is_err());
    }

    #[test]
    fn classes_hold_a_reduced_representative() {
        assert_eq!(Parity::new(Z::from(7)).representative(), &Z::from(1));
        assert_eq!(Parity::new(Z::from(-4)).representative(), &Z::from(0));
        assert_eq!(Parity::new(Z::from(5)).into_representative(), Z::from(1));
    }
}
