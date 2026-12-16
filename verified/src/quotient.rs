use core::marker::PhantomData;

use vstd::prelude::*;

use crate::op::{
    Associative, BinaryOperator, Commutative, DistributesOver, Identity, Inverse, Set,
};

verus! {

/// A choice of one representative in each class of an equivalence on `X`.
pub trait NormalForm<X: Set> {
    /// The representative of the class of `element`.
    spec fn reduce(element: X) -> X;

    /// `reduce(reduce(a)) == reduce(a)`, and `reduce(a)` is an element.
    proof fn reduce_is_idempotent(element: X)
        requires
            element.is_element(),
        ensures
            Self::reduce(element).is_element(),
            Self::reduce(Self::reduce(element)) == Self::reduce(element),
    ;
}

/// A congruence for the operation `Op`: a normal form whose classes `Op`
/// respects.
pub trait Congruence<Op: BinaryOperator>: NormalForm<Op::Domain> {
    /// `reduce(Op(a, b)) == reduce(Op(reduce(a), reduce(b)))`.
    proof fn respects_classes(a: Op::Domain, b: Op::Domain)
        requires
            a.is_element(),
            b.is_element(),
        ensures
            Self::reduce(Op::apply(a, b)) == Self::reduce(
                Op::apply(Self::reduce(a), Self::reduce(b)),
            ),
    ;
}

/// The quotient set `X / N`. A value is a class of `X` modulo `N`, held by
/// the representative `N` chooses.
pub ghost struct Quotient<X, N> {
    pub representative: X,
    pub normal_form: PhantomData<N>,
}

impl<X: Set, N: NormalForm<X>> Quotient<X, N> {
    /// The class of `element`.
    pub open spec fn new(element: X) -> Self {
        Quotient { representative: N::reduce(element), normal_form: PhantomData }
    }
}

/// A class is a value whose representative is the one `N` chooses.
impl<X: Set, N: NormalForm<X>> Set for Quotient<X, N> {
    open spec fn is_element(self) -> bool {
        &&& self.representative.is_element()
        &&& N::reduce(self.representative) == self.representative
    }
}

/// The operation `Op` on classes modulo a congruence `N`:
/// `[a] [b] = [Op(a, b)]`.
pub struct QuotientOp<Op, N> {
    pub operator: PhantomData<Op>,
    pub normal_form: PhantomData<N>,
}

impl<Op: BinaryOperator, N: Congruence<Op>> QuotientOp<Op, N> {
    /// `reduce(Op(reduce(a), b)) == reduce(Op(a, b))`.
    pub proof fn absorbs_left_reduction(a: Op::Domain, b: Op::Domain)
        requires
            a.is_element(),
            b.is_element(),
        ensures
            N::reduce(Op::apply(N::reduce(a), b)) == N::reduce(Op::apply(a, b)),
    {
        N::reduce_is_idempotent(a);
        N::respects_classes(a, b);
        N::respects_classes(N::reduce(a), b);
    }

    /// `reduce(Op(a, reduce(b))) == reduce(Op(a, b))`.
    pub proof fn absorbs_right_reduction(a: Op::Domain, b: Op::Domain)
        requires
            a.is_element(),
            b.is_element(),
        ensures
            N::reduce(Op::apply(a, N::reduce(b))) == N::reduce(Op::apply(a, b)),
    {
        N::reduce_is_idempotent(b);
        N::respects_classes(a, b);
        N::respects_classes(a, N::reduce(b));
    }
}

impl<Op: BinaryOperator, N: Congruence<Op>> BinaryOperator for QuotientOp<Op, N> {
    type Domain = Quotient<Op::Domain, N>;

    open spec fn apply(a: Self::Domain, b: Self::Domain) -> Self::Domain {
        Quotient::new(Op::apply(a.representative, b.representative))
    }

    proof fn closed(a: Self::Domain, b: Self::Domain) {
        Op::closed(a.representative, b.representative);
        N::reduce_is_idempotent(Op::apply(a.representative, b.representative));
    }
}

/// The quotient of an associative operation by a congruence is associative.
impl<Op: Associative, N: Congruence<Op>> Associative for QuotientOp<Op, N> {
    proof fn associative(a: Self::Domain, b: Self::Domain, c: Self::Domain) {
        let (x, y, z) = (a.representative, b.representative, c.representative);
        Op::closed(x, y);
        Op::closed(y, z);
        Self::absorbs_left_reduction(Op::apply(x, y), z);
        Self::absorbs_right_reduction(x, Op::apply(y, z));
        Op::associative(x, y, z);
    }
}

/// The quotient of a commutative operation by a congruence is commutative.
impl<Op: Commutative, N: Congruence<Op>> Commutative for QuotientOp<Op, N> {
    proof fn commutative(a: Self::Domain, b: Self::Domain) {
        Op::commutative(a.representative, b.representative);
    }
}

/// The class of the identity is the identity of the quotient.
impl<Op: Identity, N: Congruence<Op>> Identity for QuotientOp<Op, N> {
    open spec fn identity() -> Self::Domain {
        Quotient::new(Op::identity())
    }

    proof fn identity_is_an_element(witness: Self::Domain) {
        Op::identity_is_an_element(witness.representative);
        N::reduce_is_idempotent(Op::identity());
    }

    proof fn identity_is_neutral(a: Self::Domain) {
        let x = a.representative;
        Op::identity_is_an_element(x);
        Op::identity_is_neutral(x);
        Self::absorbs_right_reduction(x, Op::identity());
        Self::absorbs_left_reduction(Op::identity(), x);
    }
}

/// The class of an inverse is the inverse of the class.
impl<Op: Inverse, N: Congruence<Op>> Inverse for QuotientOp<Op, N> {
    open spec fn inverse(a: Self::Domain) -> Self::Domain {
        Quotient::new(Op::inverse(a.representative))
    }

    proof fn inverse_cancels(a: Self::Domain) {
        let x = a.representative;
        Op::identity_is_an_element(x);
        Op::inverse_cancels(x);
        N::reduce_is_idempotent(Op::inverse(x));
        Self::absorbs_right_reduction(x, Op::inverse(x));
        Self::absorbs_left_reduction(Op::inverse(x), x);
    }
}

/// Distributivity passes to the quotient by a normal form that is a
/// congruence for both operations.
impl<D, Mul, Add, N> DistributesOver<QuotientOp<Add, N>> for QuotientOp<Mul, N> where
    D: Set,
    Add: BinaryOperator<Domain = D>,
    Mul: BinaryOperator<Domain = D> + DistributesOver<Add>,
    N: Congruence<Add> + Congruence<Mul>,
 {
    proof fn left_distributive(a: Self::Domain, b: Self::Domain, c: Self::Domain) {
        let (x, y, z) = (a.representative, b.representative, c.representative);
        Add::closed(y, z);
        Mul::closed(x, y);
        Mul::closed(x, z);
        QuotientOp::<Mul, N>::absorbs_right_reduction(x, Add::apply(y, z));
        <N as Congruence<Add>>::respects_classes(Mul::apply(x, y), Mul::apply(x, z));
        <N as NormalForm<D>>::reduce_is_idempotent(Mul::apply(x, y));
        <N as NormalForm<D>>::reduce_is_idempotent(Mul::apply(x, z));
        <N as Congruence<Add>>::respects_classes(
            <N as NormalForm<D>>::reduce(Mul::apply(x, y)),
            <N as NormalForm<D>>::reduce(Mul::apply(x, z)),
        );
        Mul::left_distributive(x, y, z);
    }

    proof fn right_distributive(a: Self::Domain, b: Self::Domain, c: Self::Domain) {
        let (x, y, z) = (a.representative, b.representative, c.representative);
        Add::closed(y, z);
        Mul::closed(y, x);
        Mul::closed(z, x);
        QuotientOp::<Mul, N>::absorbs_left_reduction(Add::apply(y, z), x);
        <N as Congruence<Add>>::respects_classes(Mul::apply(y, x), Mul::apply(z, x));
        <N as NormalForm<D>>::reduce_is_idempotent(Mul::apply(y, x));
        <N as NormalForm<D>>::reduce_is_idempotent(Mul::apply(z, x));
        <N as Congruence<Add>>::respects_classes(
            <N as NormalForm<D>>::reduce(Mul::apply(y, x)),
            <N as NormalForm<D>>::reduce(Mul::apply(z, x)),
        );
        Mul::right_distributive(x, y, z);
    }
}

} // verus!
