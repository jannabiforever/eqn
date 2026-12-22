use eqn_core::op::{Associative, BinaryOperator, Commutative, Identity, Inverse};
use eqn_core::set::Set;

use crate::ring::{Ring, RingElem};

/// Free modules: formal linear combinations of generators.
pub mod free;

/// An element of a module.
pub type ModuleElem<M> = <M as Module>::Domain;

/// A scalar of a module.
pub type ModuleScalar<M> = RingElem<<M as Module>::Scalars>;

/// A left module over a ring.
///
/// Addition makes the domain an abelian group. Scalar multiplication is
/// unital, distributes over both additions, and respects scalar
/// multiplication.
///
/// # Mental model
///
/// A vector space where the scalars need only be a ring: vectors you can
/// add and scale. `Z^n`, polynomials with integer coefficients, a ring
/// acting on itself. Over a field this is linear algebra; over a ring it is
/// the more general setting where division is not available.
///
/// # Why this shape
///
/// A module is not a tuple of operators because it carries data: the ring
/// of scalars. It is therefore a trait implemented by a type of its own,
/// with the scalars an associated type. The addition is required to be
/// that of an abelian group, bound by bound, and the laws that tie scaling
/// to the ring are part of the contract and tested by each instance.
///
/// Keeping scalars as an associated type is what lets
/// [`Algebra`](crate::algebra::Algebra) state "the module addition is the ring
/// addition" as an equality of types, so the compiler checks the two structures
/// were not built from different additions.
///
/// # See also
///
/// [`free`] for formal linear combinations,
/// [`Algebra`](crate::algebra::Algebra) for a module that is also a ring, and
/// [`matrix`](crate::matrix) for matrices over a ring.
pub trait Module {
    /// The ring of scalars.
    type Scalars: Ring;
    /// The underlying set.
    type Domain: Set;
    /// The addition of the module.
    type Addition: BinaryOperator<Domain = Self::Domain>
        + Associative
        + Commutative
        + Identity
        + Inverse;

    /// Scalar multiplication, `scalar \cdot value`.
    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self>;
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};
    use crate::ring::SemiRing;

    type Integers = (ZAdd, ZMul);

    struct IntegerModule;

    impl Module for IntegerModule {
        type Scalars = Integers;
        type Domain = Z;
        type Addition = ZAdd;

        fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
            Integers::multiply(scalar, value)
        }
    }

    #[test]
    fn integer_module_exposes_its_structure_and_scalar_action() {
        type Addition = <IntegerModule as Module>::Addition;

        let scalar: ModuleScalar<IntegerModule> = Z::from(-3);
        let value: ModuleElem<IntegerModule> = Z::from(4);

        assert_eq!(Addition::identity(), Z::ZERO);
        assert_eq!(Addition::apply(value.clone(), Z::from(5)), Z::from(9));
        assert_eq!(Addition::inverse(value.clone()), Z::from(-4));
        assert_eq!(IntegerModule::scale(scalar, value), Z::from(-12));
    }

    #[test]
    fn integers_satisfy_the_module_laws() {
        type Addition = <IntegerModule as Module>::Addition;

        let scalars = [-2, -1, 0, 1, 3].map(Z::from);
        let values = [-3, -1, 0, 2, 4].map(Z::from);

        for r in &scalars {
            for s in &scalars {
                for x in &values {
                    assert_eq!(
                        IntegerModule::scale(Integers::add(r.clone(), s.clone()), x.clone()),
                        Addition::apply(
                            IntegerModule::scale(r.clone(), x.clone()),
                            IntegerModule::scale(s.clone(), x.clone())
                        )
                    );
                    assert_eq!(
                        IntegerModule::scale(Integers::multiply(r.clone(), s.clone()), x.clone()),
                        IntegerModule::scale(r.clone(), IntegerModule::scale(s.clone(), x.clone()))
                    );
                }
            }

            for x in &values {
                for y in &values {
                    assert_eq!(
                        IntegerModule::scale(r.clone(), Addition::apply(x.clone(), y.clone())),
                        Addition::apply(
                            IntegerModule::scale(r.clone(), x.clone()),
                            IntegerModule::scale(r.clone(), y.clone())
                        )
                    );
                }

                assert_eq!(IntegerModule::scale(Integers::one(), x.clone()), *x);
            }
        }
    }
}
