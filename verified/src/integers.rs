use vstd::prelude::*;

use crate::op::{
    Associative, BinaryOperator, Commutative, DistributesOver, Identity, Inverse, Set,
};

verus! {

/// Every mathematical integer is an element of `\mathbb{Z}`.
impl Set for int {
    open spec fn is_element(self) -> bool {
        true
    }
}

/// Addition of integers.
pub struct ZAdd;

/// Multiplication of integers.
pub struct ZMul;

impl BinaryOperator for ZAdd {
    type Domain = int;

    open spec fn apply(a: int, b: int) -> int {
        a + b
    }

    proof fn closed(a: int, b: int) {
    }
}

impl Associative for ZAdd {
    proof fn associative(a: int, b: int, c: int) {
    }
}

impl Commutative for ZAdd {
    proof fn commutative(a: int, b: int) {
    }
}

impl Identity for ZAdd {
    open spec fn identity() -> int {
        0
    }

    proof fn identity_is_an_element(witness: int) {
    }

    proof fn identity_is_neutral(a: int) {
    }
}

impl Inverse for ZAdd {
    open spec fn inverse(a: int) -> int {
        -a
    }

    proof fn inverse_cancels(a: int) {
    }
}

impl BinaryOperator for ZMul {
    type Domain = int;

    open spec fn apply(a: int, b: int) -> int {
        a * b
    }

    proof fn closed(a: int, b: int) {
    }
}

impl Associative for ZMul {
    proof fn associative(a: int, b: int, c: int) {
        vstd::arithmetic::mul::lemma_mul_is_associative(a, b, c);
    }
}

impl Commutative for ZMul {
    proof fn commutative(a: int, b: int) {
        vstd::arithmetic::mul::lemma_mul_is_commutative(a, b);
    }
}

impl Identity for ZMul {
    open spec fn identity() -> int {
        1
    }

    proof fn identity_is_an_element(witness: int) {
    }

    proof fn identity_is_neutral(a: int) {
    }
}

impl DistributesOver<ZAdd> for ZMul {
    proof fn left_distributive(a: int, b: int, c: int) {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(a, b, c);
    }

    proof fn right_distributive(a: int, b: int, c: int) {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(a, b, c);
    }
}

} // verus!
