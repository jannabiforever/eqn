use vstd::prelude::*;

use crate::op::{Associative, BinaryOperator, Identity, Set};

verus! {

/// A monoid: one associative operation with an identity.
pub trait Monoid {
    /// The underlying set.
    type Domain: Set;

    /// The monoid operation.
    type Operator: BinaryOperator<Domain = Self::Domain> + Associative + Identity;
}

/// A monoid is one associative operation with an identity, as a one-tuple.
impl<Op: Associative + Identity> Monoid for (Op,) {
    type Domain = Op::Domain;

    type Operator = Op;
}

/// A monoid whose operation, identity and equality with the identity are
/// carried out by the machine.
pub trait ComputableMonoid: Monoid {
    /// The identity element.
    fn identity() -> (out: Self::Domain)
        ensures
            out == Self::Operator::identity(),
    ;

    /// The product `lhs * rhs`.
    fn apply(lhs: Self::Domain, rhs: Self::Domain) -> (out: Self::Domain)
        requires
            lhs.is_element(),
            rhs.is_element(),
        ensures
            out == Self::Operator::apply(lhs, rhs),
    ;

    /// Whether `element` is the identity.
    fn is_identity(element: &Self::Domain) -> (out: bool)
        requires
            element.is_element(),
        ensures
            out == (*element == Self::Operator::identity()),
    ;
}

/// A symbol standing for an element of a set.
pub struct Symbol {
    pub name: u64,
}

/// An assignment of an element of `D` to every symbol.
pub type Valuation<D> = spec_fn(Symbol) -> D;

/// An expression tree over a monoid: constants, symbols, and n-ary
/// applications of the monoid's operator.
pub enum MonoidExpr<M: Monoid> {
    /// An element of the monoid.
    Const(M::Domain),
    /// A variable.
    Symbol(Symbol),
    /// The product `a_1 * ... * a_n`, in order.
    Op(Vec<MonoidExpr<M>>),
}

impl<M: Monoid> MonoidExpr<M> {
    /// Whether `valuation` assigns an element to every symbol.
    pub open spec fn assigns_elements(valuation: Valuation<M::Domain>) -> bool {
        forall|symbol: Symbol| (#[trigger] valuation(symbol)).is_element()
    }

    /// Whether every constant of the expression is an element.
    pub open spec fn is_well_formed(self) -> bool
        decreases self,
    {
        match self {
            MonoidExpr::Const(c) => c.is_element(),
            MonoidExpr::Symbol(_) => true,
            MonoidExpr::Op(exprs) => forall|i: int|
                0 <= i < exprs.len() ==> (#[trigger] exprs[i]).is_well_formed(),
        }
    }

    /// Whether every expression of `exprs` is well formed.
    pub open spec fn are_well_formed(exprs: Seq<Self>) -> bool {
        forall|i: int| 0 <= i < exprs.len() ==> (#[trigger] exprs[i]).is_well_formed()
    }

    /// The product `a_1 * ... * a_n` of a sequence of elements, the
    /// identity when the sequence is empty.
    pub open spec fn product(factors: Seq<M::Domain>) -> M::Domain
        decreases factors.len(),
    {
        if factors.len() == 0 {
            M::Operator::identity()
        } else {
            M::Operator::apply(Self::product(factors.drop_last()), factors.last())
        }
    }

    /// The element the expression denotes under `valuation`.
    pub open spec fn value(self, valuation: Valuation<M::Domain>) -> M::Domain
        decreases self,
    {
        match self {
            MonoidExpr::Const(c) => c,
            MonoidExpr::Symbol(symbol) => valuation(symbol),
            MonoidExpr::Op(exprs) => Self::product(Self::values(exprs@, valuation)),
        }
    }

    /// The values of a sequence of expressions under `valuation`.
    pub open spec fn values(exprs: Seq<Self>, valuation: Valuation<M::Domain>) -> Seq<M::Domain>
        decreases exprs,
    {
        Seq::new(
            exprs.len(),
            |i: int|
                if 0 <= i < exprs.len() {
                    exprs[i].value(valuation)
                } else {
                    arbitrary()
                },
        )
    }

    /// Whether the monoid has an element at all, which is to say that the
    /// hypotheses on the constants of its type hold.
    pub open spec fn is_inhabited() -> bool {
        exists|element: M::Domain| element.is_element()
    }

    /// A product of elements is an element.
    pub proof fn product_is_an_element(factors: Seq<M::Domain>)
        requires
            Self::is_inhabited(),
            forall|i: int| 0 <= i < factors.len() ==> (#[trigger] factors[i]).is_element(),
        ensures
            Self::product(factors).is_element(),
        decreases factors.len(),
    {
        if factors.len() == 0 {
            M::Operator::identity_is_an_element(choose|element: M::Domain| element.is_element());
        } else {
            Self::product_is_an_element(factors.drop_last());
            M::Operator::closed(Self::product(factors.drop_last()), factors.last());
        }
    }

    /// A well-formed expression denotes an element under a valuation that
    /// assigns elements.
    pub proof fn value_is_an_element(self, valuation: Valuation<M::Domain>)
        requires
            self.is_well_formed(),
            Self::assigns_elements(valuation),
        ensures
            self.value(valuation).is_element(),
        decreases self,
    {
        if let MonoidExpr::Op(exprs) = self {
            let values = Self::values(exprs@, valuation);
            assert forall|i: int| 0 <= i < values.len() implies (#[trigger] values[i]).is_element() by {
                exprs[i].value_is_an_element(valuation);
            }
            assert(valuation(Symbol { name: 0 }).is_element());
            Self::product_is_an_element(values);
        }
    }

    /// Well-formed expressions denote elements.
    pub proof fn values_are_elements(exprs: Seq<Self>, valuation: Valuation<M::Domain>)
        requires
            Self::are_well_formed(exprs),
            Self::assigns_elements(valuation),
        ensures
            Self::is_inhabited(),
            forall|i: int|
                0 <= i < exprs.len() ==> (#[trigger] Self::values(exprs, valuation)[i]).is_element(),
            Self::product(Self::values(exprs, valuation)).is_element(),
    {
        assert(valuation(Symbol { name: 0 }).is_element());
        assert forall|i: int| 0 <= i < exprs.len() implies (#[trigger] Self::values(
            exprs,
            valuation,
        )[i]).is_element() by {
            exprs[i].value_is_an_element(valuation);
        }
        Self::product_is_an_element(Self::values(exprs, valuation));
    }

    /// The product of one factor is the factor.
    pub proof fn product_of_one_factor(expr: Self, valuation: Valuation<M::Domain>)
        requires
            expr.value(valuation).is_element(),
        ensures
            Self::product(Self::values(seq![expr], valuation)) == expr.value(valuation),
    {
        let values = Self::values(seq![expr], valuation);
        assert(Self::product(values.drop_last()) == M::Operator::identity());
        M::Operator::identity_is_neutral(expr.value(valuation));
    }

    /// Appending an expression multiplies the product by its value.
    pub proof fn product_after_a_push(exprs: Seq<Self>, expr: Self, valuation: Valuation<M::Domain>)
        ensures
            Self::product(Self::values(exprs.push(expr), valuation)) == M::Operator::apply(
                Self::product(Self::values(exprs, valuation)),
                expr.value(valuation),
            ),
    {
        let values = Self::values(exprs.push(expr), valuation);
        assert(values.drop_last() =~= Self::values(exprs, valuation));
    }
}

impl<M: ComputableMonoid> MonoidExpr<M> {
    /// The expression that a list of factors denotes: the identity for no
    /// factor, the factor itself for one, and their application otherwise.
    fn finish(mut exprs: Vec<Self>) -> (out: Self)
        requires
            Self::is_inhabited(),
            Self::are_well_formed(exprs@),
        ensures
            out.is_well_formed(),
            forall|valuation: Valuation<M::Domain>|
                Self::assigns_elements(valuation) ==> out.value(valuation) == Self::product(
                    #[trigger] Self::values(exprs@, valuation),
                ),
    {
        let ghost factors = exprs@;
        if exprs.len() == 0 {
            proof {
                M::Operator::identity_is_an_element(choose|element: M::Domain| element.is_element());
            }
            MonoidExpr::Const(M::identity())
        } else if exprs.len() == 1 {
            let out = exprs.pop().unwrap();
            proof {
                assert(out == factors[0]);
                assert forall|valuation: Valuation<M::Domain>|
                    Self::assigns_elements(valuation) implies out.value(valuation) == Self::product(
                    #[trigger] Self::values(factors, valuation),
                ) by {
                    out.value_is_an_element(valuation);
                    assert(factors =~= seq![out]);
                    Self::product_of_one_factor(out, valuation);
                }
            }
            out
        } else {
            proof {
                assert forall|valuation: Valuation<M::Domain>|
                    Self::assigns_elements(valuation) implies MonoidExpr::Op(exprs).value(valuation)
                    == Self::product(#[trigger] Self::values(factors, valuation)) by {
                }
            }
            MonoidExpr::Op(exprs)
        }
    }

    /// Appends `item` to a list of factors, dropping it when it is the
    /// identity and folding it into the last factor when both are
    /// constants.
    fn push_folding(exprs: &mut Vec<Self>, item: Self)
        requires
            Self::are_well_formed(exprs@),
            item.is_well_formed(),
        ensures
            Self::are_well_formed(final(exprs)@),
            forall|valuation: Valuation<M::Domain>|
                Self::assigns_elements(valuation) ==> Self::product(
                    #[trigger] Self::values(final(exprs)@, valuation),
                ) == M::Operator::apply(
                    Self::product(Self::values(old(exprs)@, valuation)),
                    item.value(valuation),
                ),
    {
        let ghost before = exprs@;
        if let MonoidExpr::Const(constant) = &item {
            if M::is_identity(constant) {
                proof {
                    assert forall|valuation: Valuation<M::Domain>|
                        Self::assigns_elements(valuation) implies Self::product(
                        #[trigger] Self::values(before, valuation),
                    ) == M::Operator::apply(
                        Self::product(Self::values(before, valuation)),
                        item.value(valuation),
                    ) by {
                        Self::values_are_elements(before, valuation);
                        M::Operator::identity_is_neutral(
                            Self::product(Self::values(before, valuation)),
                        );
                    }
                }
                return ;
            }
        }
        match (item, exprs.pop()) {
            (MonoidExpr::Const(s), Some(MonoidExpr::Const(t))) => {
                let ghost rest = exprs@;
                assert(before =~= rest.push(MonoidExpr::Const(t)));
                assert(before[before.len() - 1].is_well_formed());
                exprs.push(MonoidExpr::Const(M::apply(t, s)));
                proof {
                    M::Operator::closed(t, s);
                    assert forall|valuation: Valuation<M::Domain>|
                        Self::assigns_elements(valuation) implies Self::product(
                        #[trigger] Self::values(exprs@, valuation),
                    ) == M::Operator::apply(
                        Self::product(Self::values(before, valuation)),
                        s,
                    ) by {
                        assert(Self::are_well_formed(rest)) by {
                            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).is_well_formed() by {
                                assert(rest[i] == before[i]);
                            }
                        }
                        Self::values_are_elements(rest, valuation);
                        Self::product_after_a_push(rest, MonoidExpr::Const(t), valuation);
                        Self::product_after_a_push(
                            rest,
                            MonoidExpr::Const(M::Operator::apply(t, s)),
                            valuation,
                        );
                        M::Operator::associative(
                            Self::product(Self::values(rest, valuation)),
                            t,
                            s,
                        );
                    }
                }
            },
            (item, popped) => {
                if let Some(last) = popped {
                    exprs.push(last);
                }
                assert(exprs@ =~= before);
                exprs.push(item);
                proof {
                    assert forall|valuation: Valuation<M::Domain>|
                        Self::assigns_elements(valuation) implies Self::product(
                        #[trigger] Self::values(exprs@, valuation),
                    ) == M::Operator::apply(
                        Self::product(Self::values(before, valuation)),
                        item.value(valuation),
                    ) by {
                        Self::product_after_a_push(before, item, valuation);
                    }
                }
            },
        }
    }

    /// Appends the factors of `inner` to a list of factors, one by one.
    fn splice(exprs: &mut Vec<Self>, inner: Vec<Self>)
        requires
            Self::is_inhabited(),
            Self::are_well_formed(exprs@),
            Self::are_well_formed(inner@),
        ensures
            Self::are_well_formed(final(exprs)@),
            forall|valuation: Valuation<M::Domain>|
                Self::assigns_elements(valuation) ==> Self::product(
                    #[trigger] Self::values(final(exprs)@, valuation),
                ) == M::Operator::apply(
                    Self::product(Self::values(old(exprs)@, valuation)),
                    Self::product(Self::values(inner@, valuation)),
                ),
    {
        let ghost before = exprs@;
        let ghost items = inner@;
        proof {
            assert forall|valuation: Valuation<M::Domain>|
                Self::assigns_elements(valuation) implies Self::product(
                #[trigger] Self::values(before, valuation),
            ) == M::Operator::apply(
                Self::product(Self::values(before, valuation)),
                Self::product(Self::values(items.take(0), valuation)),
            ) by {
                Self::values_are_elements(before, valuation);
                M::Operator::identity_is_neutral(Self::product(Self::values(before, valuation)));
            }
        }
        for item in iter: inner
            invariant
                Self::is_inhabited(),
                items == inner@,
                Self::are_well_formed(before),
                Self::are_well_formed(items),
                Self::are_well_formed(exprs@),
                forall|valuation: Valuation<M::Domain>|
                    Self::assigns_elements(valuation) ==> Self::product(
                        #[trigger] Self::values(exprs@, valuation),
                    ) == M::Operator::apply(
                        Self::product(Self::values(before, valuation)),
                        Self::product(Self::values(items.take(iter.index as int), valuation)),
                    ),
        {
            let ghost index = iter.index as int;
            let ghost spliced = exprs@;
            assert(item == items[index]);
            Self::push_folding(exprs, item);
            proof {
                assert forall|valuation: Valuation<M::Domain>|
                    Self::assigns_elements(valuation) implies Self::product(
                    #[trigger] Self::values(exprs@, valuation),
                ) == M::Operator::apply(
                    Self::product(Self::values(before, valuation)),
                    Self::product(Self::values(items.take(index + 1), valuation)),
                ) by {
                    let taken = items.take(index);
                    assert(items.take(index + 1) =~= taken.push(item));
                    assert(Self::are_well_formed(taken));
                    Self::values_are_elements(before, valuation);
                    Self::values_are_elements(taken, valuation);
                    item.value_is_an_element(valuation);
                    Self::product_after_a_push(taken, item, valuation);
                    assert(Self::product(Self::values(spliced, valuation)) == M::Operator::apply(
                        Self::product(Self::values(before, valuation)),
                        Self::product(Self::values(taken, valuation)),
                    ));
                    M::Operator::associative(
                        Self::product(Self::values(before, valuation)),
                        Self::product(Self::values(taken, valuation)),
                        item.value(valuation),
                    );
                }
            }
        }
        assert(items.take(items.len() as int) =~= items);
    }

    /// The expression in normal form under the monoid laws: nested
    /// applications are spliced, identities dropped and adjacent constants
    /// folded, with the order of the factors preserved.
    pub fn normalized(self) -> (out: Self)
        requires
            Self::is_inhabited(),
            self.is_well_formed(),
        ensures
            out.is_well_formed(),
            forall|valuation: Valuation<M::Domain>|
                Self::assigns_elements(valuation) ==> out.value(valuation) == #[trigger] self.value(
                    valuation,
                ),
        decreases self,
    {
        match self {
            MonoidExpr::Op(exprs) => {
                let ghost whole = self;
                let ghost children = exprs@;
                let mut factors: Vec<Self> = Vec::new();
                for expr in iter: exprs
                    invariant
                        Self::is_inhabited(),
                        whole == self,
                        whole == MonoidExpr::Op(exprs),
                        children == exprs@,
                        Self::are_well_formed(children),
                        Self::are_well_formed(factors@),
                        forall|valuation: Valuation<M::Domain>|
                            Self::assigns_elements(valuation) ==> Self::product(
                                #[trigger] Self::values(factors@, valuation),
                            ) == Self::product(
                                Self::values(children.take(iter.index as int), valuation),
                            ),
                {
                    let ghost index = iter.index as int;
                    let ghost before = factors@;
                    assert(expr == children[index]);
                    assert(decreases_to!(children => children[index]));
                    assert(whole->Op_0 == exprs);
                    assert(decreases_to!(whole => whole->Op_0));
                    assert(decreases_to!(exprs => exprs@));
                    assert(decreases_to!(whole => children));
                    assert(decreases_to!(self => expr));
                    let child = expr.normalized();
                    let inner = match child {
                        MonoidExpr::Op(inner) => inner,
                        leaf => vec![leaf],
                    };
                    Self::splice(&mut factors, inner);
                    proof {
                        assert forall|valuation: Valuation<M::Domain>|
                            Self::assigns_elements(valuation) implies Self::product(
                            #[trigger] Self::values(factors@, valuation),
                        ) == Self::product(Self::values(children.take(index + 1), valuation)) by {
                            let taken = children.take(index);
                            assert(children.take(index + 1) =~= taken.push(expr));
                            Self::product_after_a_push(taken, expr, valuation);
                            assert(Self::product(Self::values(before, valuation)) == Self::product(
                                Self::values(taken, valuation),
                            ));
                            assert(child.value(valuation) == expr.value(valuation));
                            if !(child is Op) {
                                assert(inner@ =~= seq![child]);
                                child.value_is_an_element(valuation);
                                Self::product_of_one_factor(child, valuation);
                            } else {
                                assert(child == MonoidExpr::<M>::Op(inner));
                            }
                            assert(Self::product(Self::values(inner@, valuation)) == expr.value(
                                valuation,
                            ));
                        }
                    }
                }
                assert(children.take(children.len() as int) =~= children);
                let ghost collected = factors@;
                let out = Self::finish(factors);
                proof {
                    assert forall|valuation: Valuation<M::Domain>|
                        Self::assigns_elements(valuation) implies out.value(valuation)
                        == #[trigger] self.value(valuation) by {
                        assert(out.value(valuation) == Self::product(
                            Self::values(collected, valuation),
                        ));
                    }
                }
                out
            },
            leaf => leaf,
        }
    }
}

} // verus!
