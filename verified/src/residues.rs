#[cfg(verus_only)]
use vstd::arithmetic::div_mod::{
    lemma_add_mod_noop, lemma_mod_bound, lemma_mod_twice, lemma_mul_mod_noop,
};
use vstd::prelude::*;

use crate::integers::{ZAdd, ZMul};
#[cfg(verus_only)]
use crate::op::{BinaryOperator, Set};
use crate::quotient::{Congruence, NormalForm, Quotient, QuotientOp};
#[cfg(verus_only)]
use crate::ring::Ring;

verus! {

/// The ideal `n\mathbb{Z}` of the integers. A class is held by its
/// representative in `[0, n)`.
///
/// NOTE: `n = 0` is the zero ideal, whose classes are the integers
/// themselves. A law is stated for every instance of a type, so the
/// hypothesis `n \ge 1` cannot be left to a `const` block here.
pub struct IntegerMultiples<const M: u64>;

impl<const M: u64> NormalForm<int> for IntegerMultiples<M> {
    open spec fn reduce(element: int) -> int {
        if M == 0 {
            element
        } else {
            element % (M as int)
        }
    }

    proof fn reduce_is_idempotent(element: int) {
        if M != 0 {
            lemma_mod_twice(element, M as int);
        }
    }
}

impl<const M: u64> Congruence<ZAdd> for IntegerMultiples<M> {
    proof fn respects_classes(a: int, b: int) {
        if M != 0 {
            lemma_add_mod_noop(a, b, M as int);
        }
    }
}

impl<const M: u64> Congruence<ZMul> for IntegerMultiples<M> {
    proof fn respects_classes(a: int, b: int) {
        if M != 0 {
            lemma_mul_mod_noop(a, b, M as int);
        }
    }
}

/// The residue classes of the integers modulo `n`, the set
/// `\mathbb{Z} / n\mathbb{Z}`.
pub type Zn<const M: u64> = Quotient<int, IntegerMultiples<M>>;

/// Addition of residue classes modulo `n`.
pub type ZnAdd<const M: u64> = QuotientOp<ZAdd, IntegerMultiples<M>>;

/// Multiplication of residue classes modulo `n`.
pub type ZnMul<const M: u64> = QuotientOp<ZMul, IntegerMultiples<M>>;

/// The ring `\mathbb{Z} / n\mathbb{Z}`.
pub type IntegersModulo<const M: u64> = (ZnAdd<M>, ZnMul<M>);

impl<const M: u64> IntegerMultiples<M> {
    /// For `n \ge 1` the classes are exactly the residues in `[0, n)`.
    pub proof fn classes_are_the_least_residues(class: Zn<M>)
        requires
            M >= 1,
        ensures
            class.is_element() <==> 0 <= class.representative < M,
    {
        lemma_mod_bound(class.representative, M as int);
        if 0 <= class.representative < M {
            vstd::arithmetic::div_mod::lemma_small_mod(class.representative as nat, M as nat);
        }
    }

    /// The class of zero annihilates every class, for every modulus at
    /// once: the quotient is a ring, so the ring theorem applies.
    pub proof fn the_zero_class_annihilates(class: Zn<M>)
        requires
            class.is_element(),
        ensures
            ZnMul::<M>::apply(class, Zn::<M>::new(0)) == Zn::<M>::new(0),
    {
        IntegersModulo::<M>::zero_annihilates(class);
    }
}

} // verus!
