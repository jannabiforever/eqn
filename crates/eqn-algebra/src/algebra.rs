use crate::module::{Module, ModuleScalar};
use crate::ring::{CommutativeRing, Ring, RingElem, SemiRing};

/// An associative unital algebra over a commutative ring.
///
/// The module and ring additions are the same. Scalar multiplication is
/// compatible with multiplication in the algebra and acts centrally.
///
/// # Mental model
///
/// A ring that is also a module over a commutative ring of scalars:
/// matrices over a field, polynomials over a ring, a field extension over
/// its base. You can multiply two elements, and you can also scale one by a
/// scalar, and scaling is the same as multiplying by the scalar's image.
///
/// # Why this shape
///
/// The trait is a conjunction of [`Ring`] and [`Module`] plus the
/// equalities of types that say they share one domain and one addition. A
/// blanket impl classifies every pair that fits, so a type becomes an
/// algebra by being a ring and a module that agree, and the compiler
/// rejects a pair that does not. The one method,
/// [`from_scalar`](Algebra::from_scalar), is the structure map `R -> A`, which
/// every algebra has and which is how scalars enter expressions.
///
/// # See also
///
/// [`FieldExtension`](crate::field::FieldExtension) for an algebra that is a
/// field over its base field. `eqn-clifford` builds Clifford algebras as
/// algebras over a scalar ring.
pub trait Algebra:
    Ring
    + Module<
        Scalars: CommutativeRing,
        Domain = <Self as SemiRing>::Domain,
        Addition = <Self as SemiRing>::Addition,
    >
{
    /// The image of a scalar in the algebra, `scalar \cdot 1`.
    fn from_scalar(scalar: ModuleScalar<Self>) -> RingElem<Self> {
        Self::scale(scalar, Self::one())
    }
}

impl<A> Algebra for A
where
    A: Ring + Module<Domain = <A as SemiRing>::Domain, Addition = <A as SemiRing>::Addition>,
    A::Scalars: CommutativeRing,
{
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::module::ModuleElem;
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);

    struct IntegerAlgebra;

    impl SemiRing for IntegerAlgebra {
        type Domain = Z;
        type Addition = ZAdd;
        type Multiplication = ZMul;
    }

    impl Module for IntegerAlgebra {
        type Scalars = Integers;
        type Domain = Z;
        type Addition = ZAdd;

        fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
            Integers::multiply(scalar, value)
        }
    }

    #[test]
    fn scalars_embed_into_an_algebra_by_scaling_one() {
        assert_eq!(IntegerAlgebra::from_scalar(Z::from(7)), Z::from(7));
    }
}
