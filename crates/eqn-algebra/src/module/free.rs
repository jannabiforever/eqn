use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fmt::{self, Debug};
use std::marker::PhantomData;
use std::ops::{Add, Neg};

use eqn_core::op::BinaryOperator;
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;
use eqn_parser::{Ast, Grammar, ToAst};

use super::{Module, ModuleElem, ModuleScalar};
use crate::ring::{Ring, RingElem, RingExpr};

// ================================================================================
// Vector
// ================================================================================

/// An element of the free module on the generators `B` over the ring `R`: a
/// finite sum of generators with coefficients in `R`.
///
/// Only the nonzero coefficients are kept, so equality is equality of
/// vectors.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<R>)]
pub struct Vector<R: Ring, B: Clone + Debug + Ord = Symbol<RingElem<R>>>(BTreeMap<B, RingElem<R>>);

impl<R: Ring, B: Clone + Debug + Ord> Vector<R, B> {
    /// The zero vector: every coefficient is zero.
    pub fn zero() -> Self {
        Self(BTreeMap::new())
    }

    /// The generator `b` itself: its coefficient is `1` and all others are
    /// zero.
    pub fn generator(b: B) -> Self {
        [(b, R::one())].into_iter().collect()
    }

    /// The coefficient of the generator `b`.
    pub fn coefficient(&self, b: &B) -> RingElem<R> {
        self.0.get(b).cloned().unwrap_or_else(R::zero)
    }

    /// The generators with a nonzero coefficient, in increasing order, each
    /// with its coefficient.
    pub fn coefficients(&self) -> impl Iterator<Item = (&B, &RingElem<R>)> {
        self.0.iter()
    }

    /// The generators with a nonzero coefficient, in increasing order, each
    /// with its coefficient.
    pub fn into_coefficients(self) -> impl Iterator<Item = (B, RingElem<R>)> {
        self.0.into_iter()
    }
}

/// Sums the coefficients of equal generators and drops the zero sums.
impl<R: Ring, B: Clone + Debug + Ord> FromIterator<(B, RingElem<R>)> for Vector<R, B> {
    fn from_iter<I: IntoIterator<Item = (B, RingElem<R>)>>(iter: I) -> Self {
        let mut coefficients = BTreeMap::new();
        for (generator, coefficient) in iter {
            match coefficients.entry(generator) {
                Entry::Vacant(slot) => {
                    slot.insert(coefficient);
                }
                Entry::Occupied(mut slot) => {
                    *slot.get_mut() = R::add(slot.get().clone(), coefficient);
                }
            }
        }
        coefficients.retain(|_, coefficient| *coefficient != R::zero());
        Self(coefficients)
    }
}

impl<R: Ring, B: Clone + Debug + Ord> Add for Vector<R, B> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.into_coefficients()
            .chain(rhs.into_coefficients())
            .collect()
    }
}

impl<R: Ring, B: Clone + Debug + Ord> Neg for Vector<R, B> {
    type Output = Self;

    fn neg(self) -> Self {
        self.into_coefficients()
            .map(|(generator, coefficient)| (generator, R::negate(coefficient)))
            .collect()
    }
}

impl<R: Ring, B: Clone + Debug + Ord> Set for Vector<R, B> {}

/// The linear combination of the generators in the notation of a ring
/// expression over `R`, in increasing order of the generators:
/// `3*a - b`, and `0` for the zero vector.
impl<R: Ring, B: Clone + Debug + Ord + ToAst> ToAst for Vector<R, B>
where
    RingElem<R>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        RingExpr::<R>::notation()
    }

    fn to_ast(&self) -> Ast {
        RingExpr::<R>::combination(
            self.0
                .iter()
                .map(|(generator, coefficient)| (generator.to_ast(), coefficient.clone())),
        )
    }
}

/// The linear combination of the generators, as [`ToAst`] writes it.
impl<R: Ring, B: Clone + Debug + Ord + ToAst> fmt::Display for Vector<R, B>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

// ================================================================================
// FreeModule
// ================================================================================

/// Addition of vectors, coefficient by coefficient.
#[derive(BinaryOperator)]
#[operator(
    domain = Vector<R, B>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = Vector::zero(),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative,
)]
pub struct VectorAdd<R: Ring, B: Clone + Debug + Ord>(PhantomData<(R, B)>);

/// The free module on the generators `B` over the ring `R`.
///
/// A scalar acts by multiplying every coefficient on the left.
pub struct FreeModule<R: Ring, B: Clone + Debug + Ord = Symbol<RingElem<R>>>(PhantomData<(R, B)>);

impl<R: Ring, B: Clone + Debug + Ord> Module for FreeModule<R, B> {
    type Scalars = R;
    type Domain = Vector<R, B>;
    type Addition = VectorAdd<R, B>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        value
            .into_coefficients()
            .map(|(generator, coefficient)| (generator, R::multiply(scalar.clone(), coefficient)))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::op::{Identity, Inverse};
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};
    use crate::ring::SemiRing;

    type Integers = (ZAdd, ZMul);
    type Free<B> = FreeModule<Integers, B>;
    type Addition<B> = <Free<B> as Module>::Addition;

    /// Sample vectors and scalars over the generator type `B`.
    struct Grid<B>(PhantomData<B>);

    impl<B: Clone + Debug + Ord> Grid<B> {
        fn scalars() -> Vec<Z> {
            [-2, -1, 0, 1, 3].map(Z::from).into()
        }

        fn vectors([a, b, c]: [B; 3]) -> Vec<Vector<Integers, B>> {
            let combination = |terms: [(&B, i32); 3]| {
                terms
                    .into_iter()
                    .map(|(generator, coefficient)| (generator.clone(), Z::from(coefficient)))
                    .collect()
            };
            vec![
                Vector::zero(),
                Vector::generator(a.clone()),
                Vector::generator(c.clone()),
                combination([(&a, 2), (&b, -1), (&c, 0)]),
                combination([(&a, 1), (&b, 1), (&c, 1)]),
                combination([(&a, 1), (&b, 0), (&c, -3)]),
            ]
        }

        fn addition_is_associative_and_commutative(generators: [B; 3]) {
            let vectors = Self::vectors(generators);
            for x in &vectors {
                for y in &vectors {
                    assert_eq!(
                        Addition::<B>::apply(x.clone(), y.clone()),
                        Addition::<B>::apply(y.clone(), x.clone())
                    );
                    for z in &vectors {
                        assert_eq!(
                            Addition::<B>::apply(
                                Addition::<B>::apply(x.clone(), y.clone()),
                                z.clone()
                            ),
                            Addition::<B>::apply(
                                x.clone(),
                                Addition::<B>::apply(y.clone(), z.clone())
                            )
                        );
                    }
                }
            }
        }

        fn zero_is_the_identity_and_negation_the_inverse(generators: [B; 3]) {
            for x in Self::vectors(generators) {
                let inverse = Addition::<B>::inverse(x.clone());
                assert_eq!(
                    Addition::<B>::apply(x.clone(), Addition::<B>::identity()),
                    x
                );
                assert_eq!(
                    Addition::<B>::apply(Addition::<B>::identity(), x.clone()),
                    x
                );
                assert_eq!(
                    Addition::<B>::apply(x.clone(), inverse.clone()),
                    Vector::zero()
                );
                assert_eq!(Addition::<B>::apply(inverse, x), Vector::zero());
            }
        }

        fn scaling_distributes_over_both_additions(generators: [B; 3]) {
            let vectors = Self::vectors(generators);
            for r in Self::scalars() {
                for x in &vectors {
                    for y in &vectors {
                        assert_eq!(
                            Free::<B>::scale(r.clone(), Addition::<B>::apply(x.clone(), y.clone())),
                            Addition::<B>::apply(
                                Free::<B>::scale(r.clone(), x.clone()),
                                Free::<B>::scale(r.clone(), y.clone())
                            )
                        );
                    }
                    for s in Self::scalars() {
                        assert_eq!(
                            Free::<B>::scale(Integers::add(r.clone(), s.clone()), x.clone()),
                            Addition::<B>::apply(
                                Free::<B>::scale(r.clone(), x.clone()),
                                Free::<B>::scale(s, x.clone())
                            )
                        );
                    }
                }
            }
        }

        fn scaling_respects_multiplication_and_the_unit(generators: [B; 3]) {
            for x in Self::vectors(generators) {
                assert_eq!(Free::<B>::scale(Integers::one(), x.clone()), x);
                for r in Self::scalars() {
                    for s in Self::scalars() {
                        assert_eq!(
                            Free::<B>::scale(Integers::multiply(r.clone(), s.clone()), x.clone()),
                            Free::<B>::scale(r.clone(), Free::<B>::scale(s, x.clone()))
                        );
                    }
                }
            }
        }

        fn zero_coefficients_never_survive(generators: [B; 3]) {
            let vectors = Self::vectors(generators);
            for x in &vectors {
                assert_eq!(x.clone() + -x.clone(), Vector::zero());
                assert_eq!(Free::<B>::scale(Z::ZERO, x.clone()), Vector::zero());
                for y in &vectors {
                    let sum = x.clone() + y.clone();
                    assert!(
                        sum.coefficients()
                            .all(|(_, coefficient)| *coefficient != Z::ZERO)
                    );
                }
                for r in Self::scalars() {
                    let scaled = Free::<B>::scale(r, x.clone());
                    assert!(
                        scaled
                            .coefficients()
                            .all(|(_, coefficient)| *coefficient != Z::ZERO)
                    );
                }
            }
        }

        fn equal_generators_merge(generators: [B; 3]) {
            let [a, b, _] = generators;
            let merged: Vector<Integers, B> = [
                (a.clone(), Z::from(2)),
                (b.clone(), Z::from(7)),
                (a.clone(), Z::from(3)),
            ]
            .into_iter()
            .collect();
            let cancelled: Vector<Integers, B> =
                [(a.clone(), Z::from(2)), (a.clone(), Z::from(-2))]
                    .into_iter()
                    .collect();

            assert_eq!(merged.coefficient(&a), Z::from(5));
            assert_eq!(merged.coefficient(&b), Z::from(7));
            assert_eq!(merged.coefficients().count(), 2);
            assert_eq!(cancelled, Vector::zero());
        }

        fn coefficients_read_back_what_was_collected(generators: [B; 3]) {
            let [a, b, c] = generators;
            let vector: Vector<Integers, B> = [(a.clone(), Z::from(4)), (c.clone(), Z::from(-1))]
                .into_iter()
                .collect();

            assert_eq!(vector.coefficient(&a), Z::from(4));
            assert_eq!(vector.coefficient(&b), Z::ZERO);
            assert_eq!(vector.coefficient(&c), Z::from(-1));
            assert_eq!(
                Vector::<Integers, B>::generator(a.clone()).coefficient(&a),
                Z::from(1)
            );
            assert_eq!(Vector::<Integers, B>::generator(a).coefficient(&b), Z::ZERO);
            assert_eq!(
                vector.clone().into_coefficients().collect::<Vec<_>>(),
                vector
                    .coefficients()
                    .map(|(generator, coefficient)| (generator.clone(), coefficient.clone()))
                    .collect::<Vec<_>>()
            );
        }
    }

    fn symbols() -> [Symbol<Z>; 3] {
        ["x", "y", "z"].map(Symbol::new)
    }

    const BYTES: [u8; 3] = [1, 2, 3];

    #[test]
    fn addition_of_vectors_is_associative_and_commutative_on_symbols() {
        Grid::addition_is_associative_and_commutative(symbols());
    }

    #[test]
    fn addition_of_vectors_is_associative_and_commutative_on_bytes() {
        Grid::addition_is_associative_and_commutative(BYTES);
    }

    #[test]
    fn zero_is_the_identity_and_negation_the_inverse_on_symbols() {
        Grid::zero_is_the_identity_and_negation_the_inverse(symbols());
    }

    #[test]
    fn zero_is_the_identity_and_negation_the_inverse_on_bytes() {
        Grid::zero_is_the_identity_and_negation_the_inverse(BYTES);
    }

    #[test]
    fn scaling_distributes_over_both_additions_on_symbols() {
        Grid::scaling_distributes_over_both_additions(symbols());
    }

    #[test]
    fn scaling_distributes_over_both_additions_on_bytes() {
        Grid::scaling_distributes_over_both_additions(BYTES);
    }

    #[test]
    fn scaling_respects_ring_multiplication_and_the_unit_on_symbols() {
        Grid::scaling_respects_multiplication_and_the_unit(symbols());
    }

    #[test]
    fn scaling_respects_ring_multiplication_and_the_unit_on_bytes() {
        Grid::scaling_respects_multiplication_and_the_unit(BYTES);
    }

    #[test]
    fn zero_coefficients_never_survive_on_symbols() {
        Grid::zero_coefficients_never_survive(symbols());
    }

    #[test]
    fn zero_coefficients_never_survive_on_bytes() {
        Grid::zero_coefficients_never_survive(BYTES);
    }

    #[test]
    fn equal_generators_merge_on_symbols() {
        Grid::equal_generators_merge(symbols());
    }

    #[test]
    fn equal_generators_merge_on_bytes() {
        Grid::equal_generators_merge(BYTES);
    }

    #[test]
    fn coefficients_read_back_what_was_collected_on_symbols() {
        Grid::coefficients_read_back_what_was_collected(symbols());
    }

    #[test]
    fn coefficients_read_back_what_was_collected_on_bytes() {
        Grid::coefficients_read_back_what_was_collected(BYTES);
    }

    #[test]
    fn generators_default_to_symbols_of_the_scalar_domain() {
        let [x, y, _] = symbols();
        let default: Vector<Integers> = Vector::generator(x.clone());

        assert_eq!(default.coefficient(&x), Z::from(1));
        assert_eq!(default.coefficient(&y), Z::ZERO);
    }

    #[test]
    fn vectors_are_written_as_linear_combinations_of_their_generators() {
        use eqn_core::print::ToMath;

        type V = Vector<Integers>;
        let vector = |terms: &[(&str, i32)]| -> V {
            terms
                .iter()
                .map(|(name, c)| (Symbol::new(*name), Z::from(*c)))
                .collect()
        };
        for (value, text, latex) in [
            (vector(&[]), "0", "0"),
            (vector(&[("a", 1)]), "a", "a"),
            (vector(&[("a", -1)]), "-a", "-a"),
            (vector(&[("a", 3), ("b", -1)]), "3*a - b", "3 a - b"),
            (vector(&[("a", -2), ("b", 5)]), "-2*a + 5*b", "-2 a + 5 b"),
            (
                vector(&[("e_1", 2), ("e_2", 1)]),
                "2*e_1 + e_2",
                "2 e_{1} + e_{2}",
            ),
        ] {
            assert_eq!(value.to_string(), text);
            assert_eq!(value.latex().to_string(), latex);
        }
    }
}
