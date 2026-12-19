use std::fmt::Debug;
use std::marker::PhantomData;

use eqn_algebra::module::free::{FreeModule, Vector};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::symbol::Symbol;

use crate::Clifford;
use crate::blade::{Blade, Multivector, MultivectorAdd};

/// The exterior algebra over the commutative ring `R` of the free module on
/// the generators `B`, which are symbols unless named.
///
/// It is a [`Clifford`] algebra, the one whose quadratic form is zero, so
/// that `v \cdot v = 0` and vectors anticommute. It is a helper for the
/// Clifford algebras in which anticommutation applies.
///
/// An element is a finite sum of blades with coefficients in `R`, and the
/// product is [`ExteriorAlgebra::wedge`].
pub struct ExteriorAlgebra<R: CommutativeRing, B: Clone + Debug + Ord = Symbol<RingElem<R>>>(
    PhantomData<(R, B)>,
);

impl<R: CommutativeRing, B: Clone + Debug + Ord> ExteriorAlgebra<R, B> {
    /// The product `l \wedge r`, the bilinear extension of the product of
    /// blades.
    ///
    /// It is associative with the empty blade as identity, distributes over
    /// addition, and is skew: a product of generators changes sign under an
    /// odd permutation of them and is zero when a generator repeats.
    pub fn wedge(l: Exterior<R, B>, r: Exterior<R, B>) -> Exterior<R, B> {
        l.coefficients()
            .flat_map(|(a, x)| r.coefficients().map(move |(b, y)| ((a, x), (b, y))))
            .filter_map(|((a, x), (b, y))| {
                let (odd, blade) = a.wedge(b)?;
                let product = R::multiply(x.clone(), y.clone());
                Some((blade, if odd { R::negate(product) } else { product }))
            })
            .collect()
    }
}

/// An element of the exterior algebra: a finite sum of blades with
/// coefficients in `R`.
pub type Exterior<R, B = Symbol<RingElem<R>>> = Multivector<R, B>;

/// Addition of the exterior algebra.
pub type ExteriorAdd<R, B = Symbol<RingElem<R>>> = MultivectorAdd<R, B>;

#[derive(BinaryOperator)]
#[operator(domain = Exterior<R, B>, symbol = R::MUL_SYMBOL,
           apply = ExteriorAlgebra::<R, B>::wedge,
           identity = Vector::generator(Blade::default()), associative)]
/// Multiplication of the exterior algebra, the product of
/// [`ExteriorAlgebra::wedge`].
pub struct ExteriorMul<R: CommutativeRing, B: Clone + Debug + Ord>(PhantomData<(R, B)>);

impl<R: CommutativeRing, B: Clone + Debug + Ord> SemiRing for ExteriorAlgebra<R, B> {
    type Domain = Exterior<R, B>;
    type Addition = ExteriorAdd<R, B>;
    type Multiplication = ExteriorMul<R, B>;
}

impl<R: CommutativeRing, B: Clone + Debug + Ord> Module for ExteriorAlgebra<R, B> {
    type Scalars = R;
    type Domain = Exterior<R, B>;
    type Addition = ExteriorAdd<R, B>;
    fn scale(s: ModuleScalar<Self>, x: ModuleElem<Self>) -> ModuleElem<Self> {
        FreeModule::<R, Blade<B>>::scale(s, x)
    }
}

impl<R: CommutativeRing, B: Clone + Debug + Ord> Clifford for ExteriorAlgebra<R, B> {
    type Vectors = FreeModule<R, B>;

    fn vector(v: ModuleElem<Self::Vectors>) -> RingElem<Self> {
        Exterior::<R, B>::from_iter(v.into_coefficients().map(|(g, c)| (Blade::from(g), c)))
    }

    fn form(_: ModuleElem<Self::Vectors>) -> ModuleScalar<Self> {
        R::zero()
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::algebra::Algebra;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_core::set::Z;
    use eqn_core::symbol::Symbol;

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Ext = ExteriorAlgebra<Integers>;
    type Element = Exterior<Integers>;
    type Vectors = ModuleElem<<Ext as Clifford>::Vectors>;

    /// Sample elements and vectors over the generators `a`, `b`, `c`.
    struct Samples;

    impl Samples {
        fn generator(name: &str) -> Symbol<Z> {
            Symbol::new(name)
        }

        fn blade(names: &[&str]) -> Blade<Symbol<Z>> {
            names.iter().copied().map(Self::generator).collect()
        }

        fn term(coefficient: i32, names: &[&str]) -> Element {
            [(Self::blade(names), Z::from(coefficient))]
                .into_iter()
                .collect()
        }

        fn product(factors: &[&str]) -> Element {
            factors
                .iter()
                .map(|name| Self::term(1, &[name]))
                .fold(Self::term(1, &[]), Ext::wedge)
        }

        fn vector(terms: &[(i32, &str)]) -> Vectors {
            terms
                .iter()
                .map(|(coefficient, name)| (Self::generator(name), Z::from(*coefficient)))
                .collect()
        }

        fn vectors() -> Vec<Vectors> {
            vec![
                Self::vector(&[]),
                Self::vector(&[(1, "a")]),
                Self::vector(&[(2, "a"), (3, "b")]),
                Self::vector(&[(1, "a"), (-1, "b"), (4, "c")]),
            ]
        }

        fn elements() -> Vec<Element> {
            vec![
                Self::term(0, &[]),
                Self::term(1, &[]),
                Self::product(&["a"]),
                Self::product(&["a"]) + Self::product(&["b"]),
                Self::product(&["b", "c"]),
                Self::term(1, &[]) + Self::product(&["a", "c"]),
            ]
        }
    }

    #[test]
    fn every_vector_squares_to_its_quadratic_form() {
        for v in Samples::vectors() {
            let embedded = Ext::vector(v.clone());

            assert_eq!(
                Ext::wedge(embedded.clone(), embedded),
                Ext::from_scalar(Ext::form(v))
            );
        }
    }

    #[test]
    fn distinct_generators_anticommute_and_their_product_is_not_zero() {
        let ab = Samples::product(&["a", "b"]);
        let ba = Samples::product(&["b", "a"]);

        assert_ne!(ab, Element::zero());
        assert_eq!(ba, -ab);
    }

    #[test]
    fn the_sign_of_a_product_is_the_parity_of_the_permutation() {
        let abc = Samples::product(&["a", "b", "c"]);

        assert_ne!(abc, Element::zero());
        assert_eq!(Samples::product(&["c", "b", "a"]), -abc.clone());
        assert_eq!(Samples::product(&["a", "c", "b"]), -abc.clone());
        assert_eq!(Samples::product(&["b", "a", "c"]), -abc.clone());
        assert_eq!(Samples::product(&["b", "c", "a"]), abc.clone());
        assert_eq!(Samples::product(&["c", "a", "b"]), abc);
    }

    #[test]
    fn a_product_with_a_repeated_generator_is_zero() {
        for factors in [
            &["a", "a"][..],
            &["a", "b", "a"],
            &["b", "a", "b", "c"],
            &["c", "a", "c"],
        ] {
            assert_eq!(Samples::product(factors), Element::zero());
        }
    }

    #[test]
    fn multiplication_is_associative_and_distributes_over_addition() {
        let elements = Samples::elements();

        for x in &elements {
            for y in &elements {
                for z in &elements {
                    assert_eq!(
                        Ext::wedge(Ext::wedge(x.clone(), y.clone()), z.clone()),
                        Ext::wedge(x.clone(), Ext::wedge(y.clone(), z.clone()))
                    );
                    assert_eq!(
                        Ext::wedge(x.clone(), y.clone() + z.clone()),
                        Ext::wedge(x.clone(), y.clone()) + Ext::wedge(x.clone(), z.clone())
                    );
                    assert_eq!(
                        Ext::wedge(x.clone() + y.clone(), z.clone()),
                        Ext::wedge(x.clone(), z.clone()) + Ext::wedge(y.clone(), z.clone())
                    );
                }
            }
        }
    }

    #[test]
    fn the_empty_blade_is_a_two_sided_identity_of_multiplication() {
        for x in Samples::elements() {
            assert_eq!(Ext::wedge(Ext::one(), x.clone()), x);
            assert_eq!(Ext::wedge(x.clone(), Ext::one()), x);
        }
    }

    #[test]
    fn the_embedding_of_vectors_is_linear() {
        let scalars = [-2, 0, 1, 3].map(Z::from);

        for v in Samples::vectors() {
            for w in Samples::vectors() {
                assert_eq!(
                    Ext::vector(v.clone() + w.clone()),
                    Ext::vector(v.clone()) + Ext::vector(w)
                );
            }
            for r in &scalars {
                assert_eq!(
                    Ext::vector(<Ext as Clifford>::Vectors::scale(r.clone(), v.clone())),
                    Ext::scale(r.clone(), Ext::vector(v.clone()))
                );
            }
        }
    }
}
