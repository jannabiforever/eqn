pub use eqn_macros::Set;

use crate::map::Map;

// ================================================================================
// Set
// ================================================================================

/// A set: a type whose values are its elements and whose `Eq` is equality of
/// canonical representations.
pub trait Set: Clone + Eq + std::fmt::Debug {}

// ================================================================================
// Sets of numbers
// ================================================================================

macro_rules! impl_set {
    ($($t:ty),*) => { $(impl Set for $t {})* };
}

impl_set!(
    bool,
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
