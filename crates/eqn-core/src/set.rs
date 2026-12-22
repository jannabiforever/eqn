pub use eqn_macros::Set;

use crate::map::Map;

// ================================================================================
// Set
// ================================================================================

/// A set: a type whose values are its elements and whose `Eq` is equality of
/// canonical representations.
///
/// # Mental model
///
/// The type is the set, a value is an element, and `==` is the equality of
/// the mathematics. Two values that are the same element are equal; two
/// values that are equal are the same element. Nothing else is asked of a
/// set: operations, orders and laws are attached to it from outside, by
/// types of their own.
///
/// # Why this shape
///
/// Every algorithm in the library compares elements to decide whether
/// terms cancel, whether a normal form has been reached, or whether a
/// solution is already listed. If `==` were only an approximation of
/// equality, each of those would have to normalize first and a forgotten
/// call would be a silent wrong answer. So the burden sits on the type: a
/// set whose elements have several spellings is not a `Set` until it
/// reduces them on construction, which is exactly what a
/// [`Quotient`](crate::quotient::Quotient) does.
///
/// `Clone` is required because rewriting and solving rebuild trees from
/// elements they only borrow. `Debug` is required so that a failing law
/// test can print the elements that broke it.
///
/// # Examples
///
/// Declaring a set is declaring a type with the equality of its elements:
///
/// ```
/// use eqn_core::set::Set;
///
/// #[derive(Clone, Debug, Eq, PartialEq, Set)]
/// enum Parity {
///     Even,
///     Odd,
/// }
///
/// fn distinct<S: Set>(a: &S, b: &S) -> bool {
///     a != b
/// }
///
/// assert!(distinct(&Parity::Even, &Parity::Odd));
/// ```
///
/// The number sets [`N`] and [`Z`] are sets of unbounded size, so nothing
/// built on them overflows.
///
/// ```
/// use eqn_core::set::{Set, Z};
///
/// fn is_set<S: Set>() {}
/// is_set::<Z>();
/// is_set::<u8>();
/// ```
///
/// # See also
///
/// [`BinaryOperator`](crate::op::BinaryOperator) for what is put on a set,
/// [`Quotient`](crate::quotient::Quotient) for sets whose elements have
/// several spellings.
pub trait Set: Clone + Eq + std::fmt::Debug {}

// ================================================================================
// Sets of numbers
// ================================================================================

macro_rules! impl_set {
    ($($t:ty),*) => { $(impl Set for $t {})* };
}

impl_set!(
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    num_bigint::BigUint,
    num_bigint::BigInt
);

/// The natural numbers, including `0`.
pub type N = num_bigint::BigUint;

/// The integers.
pub type Z = num_bigint::BigInt;

// ================================================================================
// Inclusions
// ================================================================================

/// The inclusion `\mathbb{N} \hookrightarrow \mathbb{Z}`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NaturalsInIntegers;

impl Map<N, Z> for NaturalsInIntegers {
    fn map(&self, element: N) -> Z {
        Z::from(element)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn naturals_and_integers_are_not_bounded_by_the_machine_word() {
        let power = N::from(2u32).pow(200);
        assert_eq!(&power * &power, N::from(2u32).pow(400));
        assert!(power > N::from(u128::MAX));

        let factorial = (1..=40u32).map(Z::from).product::<Z>();
        assert_eq!(&factorial / Z::from(40), (1..=39u32).map(Z::from).product());
        assert!(factorial > Z::from(i128::MAX));
    }

    #[test]
    fn the_inclusion_of_the_naturals_preserves_addition_and_multiplication() {
        for (a, b) in [(0u32, 7u32), (3, 5), (12, 12)] {
            let (a, b) = (N::from(a), N::from(b));
            assert_eq!(
                NaturalsInIntegers.map(a.clone() + b.clone()),
                NaturalsInIntegers.map(a.clone()) + NaturalsInIntegers.map(b.clone())
            );
            assert_eq!(
                NaturalsInIntegers.map(a.clone() * b.clone()),
                NaturalsInIntegers.map(a) * NaturalsInIntegers.map(b)
            );
        }
    }
}
