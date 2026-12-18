use std::collections::BTreeSet;

use derive_where::derive_where;
use eqn_algebra::module::free::{FreeModule, Vector, VectorAdd};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

use crate::Clifford;

/// The exterior algebra over the commutative ring `R` of the free module on
/// the symbols of `R`'s domain.
///
/// It is a [`Clifford`] algebra, the one whose quadratic form is zero, so
/// that `v \cdot v = 0` and vectors anticommute. It is a helper for the
/// Clifford algebras in which anticommutation applies.
///
/// An element is a finite sum of blades with coefficients in `R`, and the
/// product is [`ExteriorAlgebra::wedge`].
pub struct ExteriorAlgebra<R: CommutativeRing>(std::marker::PhantomData<R>);

impl<R: CommutativeRing> ExteriorAlgebra<R> {
    /// The product `l \wedge r`, the bilinear extension of the product of
    /// blades.
    ///
    /// It is associative with the empty blade as identity, distributes over
    /// addition, and is skew: a product of generators changes sign under an
    /// odd permutation of them and is zero when a generator repeats.
    pub fn wedge(l: Exterior<R>, r: Exterior<R>) -> Exterior<R> {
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

/// A set of generators, standing for the product
/// `e_{i_1} \wedge \dots \wedge e_{i_k}` of its members in increasing order.
/// The empty blade stands for `1`.
#[derive_where(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct Blade<D: Set>(BTreeSet<Symbol<D>>);

impl<D: Set> Blade<D> {
    /// The product `self \wedge other` of two blades, as the sign and the
    /// blade it is `\pm` of: `true` when the sign is negative. `None` when the
    /// blades share a generator, since then the product is zero.
    ///
    /// The sign is the parity of the number of pairs `(s, t)` with `s` in
    /// `self`, `t` in `other` and `s > t`, which is the number of swaps that
    /// sort the generators of `self` followed by those of `other`.
    fn wedge(&self, other: &Self) -> Option<(bool, Self)> {
        if !self.0.is_disjoint(&other.0) {
            return None;
        }

        let mut smaller = other.0.iter().peekable();
        let (mut passed, mut inversions) = (0usize, 0usize);
        for s in &self.0 {
            while smaller.next_if(|t| *t < s).is_some() {
                passed += 1;
            }
            inversions += passed;
        }

        let mut merged = self.0.clone();
        merged.extend(other.0.iter().cloned());
        Some((inversions % 2 == 1, Self(merged)))
    }
}

impl<D: Set> From<Symbol<D>> for Blade<D> {
    fn from(value: Symbol<D>) -> Self {
        Self(BTreeSet::from([value]))
    }
}

/// An element of the exterior algebra: a finite sum of blades with
/// coefficients in `R`.
pub type Exterior<R> = Vector<R, Blade<RingElem<R>>>;

/// Addition of the exterior algebra.
pub type ExteriorAdd<R> = VectorAdd<R, Blade<RingElem<R>>>;

#[derive(BinaryOperator)]
#[operator(domain = Exterior<R>, symbol = R::MUL_SYMBOL,
           apply = ExteriorAlgebra::<R>::wedge,
           identity = Vector::generator(Blade::default()), associative)]
/// Multiplication of the exterior algebra, the product of
/// [`ExteriorAlgebra::wedge`].
pub struct ExteriorMul<R: CommutativeRing>(std::marker::PhantomData<R>);

impl<R: CommutativeRing> SemiRing for ExteriorAlgebra<R> {
    type Domain = Exterior<R>;
    type Addition = ExteriorAdd<R>;
    type Multiplication = ExteriorMul<R>;
}

impl<R: CommutativeRing> Module for ExteriorAlgebra<R> {
    type Scalars = R;
    type Domain = Exterior<R>;
    type Addition = ExteriorAdd<R>;
    fn scale(s: ModuleScalar<Self>, x: ModuleElem<Self>) -> ModuleElem<Self> {
        FreeModule::<R, Blade<RingElem<R>>>::scale(s, x)
    }
}

impl<R: CommutativeRing> Clifford for ExteriorAlgebra<R> {
    type Vectors = FreeModule<R>;

    fn vector(v: ModuleElem<Self::Vectors>) -> RingElem<Self> {
        Exterior::from_iter(v.into_coefficients().map(|(g, c)| (Blade::from(g), c)))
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

        fn blade(names: &[&str]) -> Blade<Z> {
            Blade(names.iter().copied().map(Self::generator).collect())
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
    fn blade_products_count_inversions_over_every_pair_of_subsets_of_five_generators() {
        let names = ["a", "b", "c", "d", "e"];
        let blade = |mask: u32| {
            Samples::blade(
                &(0..5)
                    .filter(|i| mask >> i & 1 == 1)
                    .map(|i| names[i])
                    .collect::<Vec<_>>(),
            )
        };

        for left in 0..32u32 {
            for right in 0..32u32 {
                let product = blade(left).wedge(&blade(right));

                if left & right != 0 {
                    assert!(product.is_none());
                    continue;
                }
                let inversions = (0..5)
                    .flat_map(|i| (0..i).map(move |j| (i, j)))
                    .filter(|(i, j)| left >> i & 1 == 1 && right >> j & 1 == 1)
                    .count();

                assert_eq!(product, Some((inversions % 2 == 1, blade(left | right))));
            }
        }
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
