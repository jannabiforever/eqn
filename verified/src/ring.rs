use vstd::prelude::*;

use crate::op::{
    Associative, BinaryOperator, Commutative, DistributesOver, Identity, Inverse, Set,
};

verus! {

/// A ring: addition is an abelian group, multiplication is a monoid, and
/// multiplication distributes over addition.
pub trait Ring {
    /// The underlying set.
    type Domain: Set;

    /// The addition of the ring.
    type Addition: BinaryOperator<Domain = Self::Domain> + Associative + Commutative + Inverse;

    /// The multiplication of the ring.
    type Multiplication: BinaryOperator<
        Domain = Self::Domain,
    > + Associative + Identity + DistributesOver<Self::Addition>;

    /// `a + a == a` only for `a == 0`.
    proof fn an_additive_idempotent_is_zero(a: Self::Domain)
        requires
            a.is_element(),
            Self::Addition::apply(a, a) == a,
        ensures
            a == Self::Addition::identity(),
    {
        let minus_a = Self::Addition::inverse(a);
        Self::Addition::inverse_cancels(a);
        Self::Addition::associative(a, a, minus_a);
        Self::Addition::identity_is_neutral(a);
    }

    /// `a * 0 == 0` and `0 * a == 0`: annihilation follows from the ring
    /// laws.
    proof fn zero_annihilates(a: Self::Domain)
        requires
            a.is_element(),
        ensures
            Self::Multiplication::apply(a, Self::Addition::identity())
                == Self::Addition::identity(),
            Self::Multiplication::apply(Self::Addition::identity(), a)
                == Self::Addition::identity(),
    {
        let zero = Self::Addition::identity();
        Self::Addition::identity_is_an_element(a);
        Self::Addition::identity_is_neutral(zero);
        Self::Multiplication::closed(a, zero);
        Self::Multiplication::closed(zero, a);
        Self::Multiplication::left_distributive(a, zero, zero);
        Self::Multiplication::right_distributive(a, zero, zero);
        Self::an_additive_idempotent_is_zero(Self::Multiplication::apply(a, zero));
        Self::an_additive_idempotent_is_zero(Self::Multiplication::apply(zero, a));
    }
}

/// A ring is an addition and a multiplication on one domain, as a pair.
impl<D, A, M> Ring for (A, M) where
    D: Set,
    A: BinaryOperator<Domain = D> + Associative + Commutative + Inverse,
    M: BinaryOperator<Domain = D> + Associative + Identity + DistributesOver<A>,
 {
    type Domain = D;

    type Addition = A;

    type Multiplication = M;
}

} // verus!
