//! The Clifford algebra `Cl(V, Q)` of a quadratic form `Q` on the free
//! module `V` on the generators of `Q`.
//!
//! The blades are a basis whatever `Q` is. The product sorts generators by
//! the relations `f e = -e f + B(e, f)` for `e < f` and `e e = Q(e)`, with
//! `B` the polar form of `Q`.

use std::marker::PhantomData;

use eqn_algebra::module::free::{FreeModule, Vector};
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;

use crate::Clifford;
use crate::blade::{Blade, Multivector, MultivectorAdd};
use crate::form::QuadraticForm;

/// The Clifford algebra over the commutative ring `R` of the quadratic form
/// `Q` on the free module on the generators of `Q`.
///
/// An element is a [`Multivector`], and the product is
/// [`CliffordAlgebra::product`].
///
/// # Mental model
///
/// Polynomials in generators that do not commute, with two rules for
/// reordering them: distinct generators `e < f` swap at the cost of a sign
/// and a pairing, `f e = -e f + B(e, f)`, and a generator meeting itself
/// collapses to a scalar, `e e = Q(e)`. Every element reduces to a
/// combination of blades, so the algebra has rank `2^n` over `n`
/// generators. The form decides the algebra: complex numbers, quaternions
/// and the algebra of spacetime are all this construction with a different
/// form.
///
/// # Why this shape
///
/// The product of two multivectors reduces to multiplying by one generator
/// at a time, and that step uses only `Q` on a generator and `B` on a pair.
/// So an algebra needs from its form nothing more than the data of
/// [`QuadraticForm`], and the product is associative whatever the form is.
/// The algebra is built over any commutative ring, not only fields, so
/// exact integer and symbolic scalars work.
///
/// # Examples
///
/// Two generators of square `-1` are the quaternions, with `k = i j`:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_clifford::algebra::CliffordAlgebra;
/// use eqn_clifford::blade::Multivector;
/// use eqn_clifford::form::QuadraticForm;
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// type Integers = (ZAdd, ZMul);
///
/// struct Quaternions;
///
/// impl QuadraticForm<Integers> for Quaternions {
///     type Generator = Symbol<Z>;
///
///     fn square(_: &Symbol<Z>) -> Z {
///         Z::from(-1)
///     }
///
///     fn polar(_: &Symbol<Z>, _: &Symbol<Z>) -> Z {
///         Z::from(0)
///     }
/// }
///
/// type H = CliffordAlgebra<Integers, Quaternions>;
///
/// let blade = |names: &[&str]| -> Multivector<Integers> {
///     [(names.iter().map(|n| Symbol::new(*n)).collect(), Z::from(1))]
///         .into_iter()
///         .collect()
/// };
/// let (i, j, k) = (blade(&["i"]), blade(&["j"]), blade(&["i", "j"]));
///
/// assert_eq!(H::product(i.clone(), j.clone()), k);
/// assert_eq!(H::product(j.clone(), i.clone()).to_string(), "-i*j");
/// assert_eq!(H::product(k.clone(), k.clone()).to_string(), "-1");
/// assert_eq!(H::product(H::product(i, j), k).to_string(), "-1");
/// ```
///
/// With square `1` the same two generators are the Euclidean plane, and a
/// rotor `r = 1 + a b` turns a vector by a quarter turn, `r v \tilde{r}`,
/// scaling it by the norm `2` of the rotor:
///
/// ```
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_clifford::algebra::CliffordAlgebra;
/// use eqn_clifford::blade::{Blade, Multivector};
/// use eqn_clifford::form::QuadraticForm;
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// type Integers = (ZAdd, ZMul);
///
/// struct Plane;
///
/// impl QuadraticForm<Integers> for Plane {
///     type Generator = Symbol<Z>;
///
///     fn square(_: &Symbol<Z>) -> Z {
///         Z::from(1)
///     }
///
///     fn polar(_: &Symbol<Z>, _: &Symbol<Z>) -> Z {
///         Z::from(0)
///     }
/// }
///
/// type Cl = CliffordAlgebra<Integers, Plane>;
///
/// let blade =
///     |names: &[&str]| -> Blade<Symbol<Z>> { names.iter().map(|n| Symbol::new(*n)).collect() };
/// let term = |c: i32, names: &[&str]| -> Multivector<Integers> {
///     [(blade(names), Z::from(c))].into_iter().collect()
/// };
/// let r: Multivector<Integers> = [(blade(&[]), Z::from(1)), (blade(&["a", "b"]), Z::from(1))]
///     .into_iter()
///     .collect();
///
/// let turned = Cl::product(Cl::product(r.clone(), term(1, &["a"])), Cl::reversion(r));
/// assert_eq!(turned, term(-2, &["b"]));
/// ```
///
/// # See also
///
/// [`Clifford`] is the relation this algebra satisfies, and
/// [`CliffordAlgebra::lift`] sends it into any other algebra that
/// satisfies it. [`ExteriorAlgebra`](crate::exterior::ExteriorAlgebra) is
/// the case of the zero form.
pub struct CliffordAlgebra<R: CommutativeRing, Q: QuadraticForm<R>>(PhantomData<(R, Q)>);

impl<R: CommutativeRing, Q: QuadraticForm<R>> CliffordAlgebra<R, Q> {
    /// The product `l r`, the bilinear extension of the product of blades.
    ///
    /// It is associative with the empty blade as identity and distributes
    /// over addition. Two vectors satisfy `v w + w v = B(v, w)`.
    pub fn product(
        l: Multivector<R, Q::Generator>,
        r: Multivector<R, Q::Generator>,
    ) -> Multivector<R, Q::Generator> {
        l.coefficients()
            .flat_map(|(a, x)| r.coefficients().map(move |(b, y)| ((a, x), (b, y))))
            .flat_map(|((a, x), (b, y))| {
                let coefficient = R::multiply(x.clone(), y.clone());
                let start: Multivector<R, Q::Generator> =
                    [(a.clone(), coefficient)].into_iter().collect();
                b.generators()
                    .fold(start, Self::times_generator)
                    .into_coefficients()
            })
            .collect()
    }

    /// The image of `x` under the automorphism that negates every vector:
    /// a blade of `k` generators is multiplied by `(-1)^k`.
    pub fn grade_involution(x: Multivector<R, Q::Generator>) -> Multivector<R, Q::Generator> {
        x.into_coefficients()
            .map(|(blade, coefficient)| {
                let odd = blade.grade() % 2 == 1;
                (
                    blade,
                    if odd {
                        R::negate(coefficient)
                    } else {
                        coefficient
                    },
                )
            })
            .collect()
    }

    /// The image of `x` under the antiautomorphism that fixes every vector:
    /// a product of vectors `v_1 \dots v_k` goes to `v_k \dots v_1`.
    pub fn reversion(x: Multivector<R, Q::Generator>) -> Multivector<R, Q::Generator> {
        x.into_coefficients()
            .flat_map(|(blade, coefficient)| {
                let start: Multivector<R, Q::Generator> =
                    [(Blade::default(), coefficient)].into_iter().collect();
                blade
                    .generators()
                    .rev()
                    .fold(start, Self::times_generator)
                    .into_coefficients()
            })
            .collect()
    }

    /// The image of `x` under the homomorphism to the Clifford algebra `A`
    /// that the universal property of `Cl(V, Q)` gives: a blade
    /// `e_1 \dots e_k` goes to the product of the `A`-vectors of its
    /// generators, in increasing order.
    ///
    /// It is a homomorphism of algebras when the form of `A` on its vectors
    /// is `Q`, which Rust cannot verify; on other algebras it is only
    /// linear.
    pub fn lift<A>(x: Multivector<R, Q::Generator>) -> RingElem<A>
    where
        A: Clifford<Scalars = R>,
        A::Vectors: Module<Domain = Vector<R, Q::Generator>>,
    {
        x.into_coefficients()
            .map(|(blade, coefficient)| {
                let product = blade
                    .generators()
                    .map(|e| A::vector(Vector::generator(e.clone())))
                    .fold(A::one(), A::multiply);
                A::scale(coefficient, product)
            })
            .fold(A::zero(), A::add)
    }

    /// `x e` for a generator `e`.
    fn times_generator(
        x: Multivector<R, Q::Generator>,
        e: &Q::Generator,
    ) -> Multivector<R, Q::Generator> {
        x.into_coefficients()
            .flat_map(|(blade, coefficient)| {
                Self::blade_times_generator(blade, e)
                    .into_iter()
                    .map(move |(product, c)| (product, R::multiply(coefficient.clone(), c)))
            })
            .collect()
    }

    /// `blade \cdot e` as terms, for a generator `e`. With `f` the greatest
    /// generator of the blade and `p` the blade of the others:
    ///
    /// - `f < e`, or the blade is empty: the blade with `e` added.
    /// - `f = e`: `Q(e) p`.
    /// - `f > e`: `p f e = -(p e) f + B(f, e) p`, and every blade of `p e`
    ///   holds only generators less than `f`.
    fn blade_times_generator(
        blade: Blade<Q::Generator>,
        e: &Q::Generator,
    ) -> Vec<(Blade<Q::Generator>, RingElem<R>)> {
        let Some((rest, last)) = blade.clone().split_last() else {
            return vec![(Blade::from(e.clone()), R::one())];
        };
        match last.cmp(e) {
            std::cmp::Ordering::Less => vec![(blade.with(e.clone()), R::one())],
            std::cmp::Ordering::Equal => vec![(rest, Q::square(e))],
            std::cmp::Ordering::Greater => Self::blade_times_generator(rest.clone(), e)
                .into_iter()
                .map(|(swapped, c)| (swapped.with(last.clone()), R::negate(c)))
                .chain([(rest, Q::polar(&last, e))])
                .collect(),
        }
    }
}

#[derive(BinaryOperator)]
#[operator(domain = Multivector<R, Q::Generator>, symbol = R::MUL_SYMBOL,
           apply = CliffordAlgebra::<R, Q>::product,
           identity = Vector::generator(Blade::default()), associative)]
/// Multiplication of the Clifford algebra, the product of
/// [`CliffordAlgebra::product`].
pub struct CliffordMul<R: CommutativeRing, Q: QuadraticForm<R>>(PhantomData<(R, Q)>);

impl<R: CommutativeRing, Q: QuadraticForm<R>> SemiRing for CliffordAlgebra<R, Q> {
    type Domain = Multivector<R, Q::Generator>;
    type Addition = MultivectorAdd<R, Q::Generator>;
    type Multiplication = CliffordMul<R, Q>;
}

impl<R: CommutativeRing, Q: QuadraticForm<R>> Module for CliffordAlgebra<R, Q> {
    type Scalars = R;
    type Domain = Multivector<R, Q::Generator>;
    type Addition = MultivectorAdd<R, Q::Generator>;

    fn scale(s: ModuleScalar<Self>, x: ModuleElem<Self>) -> ModuleElem<Self> {
        FreeModule::<R, Blade<Q::Generator>>::scale(s, x)
    }
}

impl<R: CommutativeRing, Q: QuadraticForm<R>> Clifford for CliffordAlgebra<R, Q> {
    type Vectors = FreeModule<R, Q::Generator>;

    fn vector(v: ModuleElem<Self::Vectors>) -> RingElem<Self> {
        v.into_coefficients()
            .map(|(generator, coefficient)| (Blade::from(generator), coefficient))
            .collect()
    }

    fn form(v: ModuleElem<Self::Vectors>) -> ModuleScalar<Self> {
        Q::evaluate(&v)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::algebra::Algebra;
    use eqn_algebra::matrix::Matrix;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_algebra::ring::Ring;
    use eqn_core::set::Z;
    use eqn_core::symbol::Symbol;

    use super::*;
    use crate::exterior::ExteriorAlgebra;
    use crate::form::ZeroForm;

    type Integers = (ZAdd, ZMul);
    type Element = Multivector<Integers>;
    type Vectors = Vector<Integers>;

    /// A form whose generators are not orthogonal: `Q(a) = 1`, `Q(b) = -1`,
    /// `Q(c) = 2`, `B(a, b) = 3`, `B(b, c) = -1`, `B(a, c) = 0`.
    struct Skew;

    impl QuadraticForm<Integers> for Skew {
        type Generator = Symbol<Z>;

        fn square(e: &Symbol<Z>) -> Z {
            Z::from(match e.name() {
                "a" => 1,
                "b" => -1,
                "c" => 2,
                _ => 0,
            })
        }

        fn polar(e: &Symbol<Z>, f: &Symbol<Z>) -> Z {
            let (low, high) = if e < f { (e, f) } else { (f, e) };
            Z::from(match (low.name(), high.name()) {
                ("a", "b") => 3,
                ("b", "c") => -1,
                _ => 0,
            })
        }
    }

    /// The Euclidean plane: `a` and `b` orthogonal of square `1`.
    struct Plane;

    impl QuadraticForm<Integers> for Plane {
        type Generator = Symbol<Z>;

        fn square(_: &Symbol<Z>) -> Z {
            Z::from(1)
        }

        fn polar(_: &Symbol<Z>, _: &Symbol<Z>) -> Z {
            Z::from(0)
        }
    }

    type Cl = CliffordAlgebra<Integers, Skew>;

    /// Sample elements and vectors over the generators `a`, `b`, `c`.
    struct Samples;

    impl Samples {
        fn term(coefficient: i32, names: &[&str]) -> Element {
            let blade = names.iter().copied().map(Symbol::new).collect();
            [(blade, Z::from(coefficient))].into_iter().collect()
        }

        fn vector(terms: &[(i32, &str)]) -> Vectors {
            terms
                .iter()
                .map(|(coefficient, name)| (Symbol::new(*name), Z::from(*coefficient)))
                .collect()
        }

        fn vectors() -> Vec<Vectors> {
            vec![
                Self::vector(&[]),
                Self::vector(&[(1, "a")]),
                Self::vector(&[(2, "a"), (3, "b")]),
                Self::vector(&[(1, "a"), (-1, "b"), (4, "c")]),
                Self::vector(&[(-2, "b"), (1, "c")]),
            ]
        }

        fn elements() -> Vec<Element> {
            vec![
                Self::term(0, &[]),
                Self::term(1, &[]),
                Self::term(1, &["a"]),
                Self::term(1, &["c"]) + Self::term(-2, &["b"]),
                Self::term(3, &["b", "c"]),
                Self::term(1, &[]) + Self::term(1, &["a", "c"]),
                Self::term(1, &["a", "b", "c"]) + Self::term(2, &["b"]),
            ]
        }
    }

    #[test]
    fn the_polar_forms_of_the_samples_are_symmetric() {
        let generators = ["a", "b", "c"].map(Symbol::<Z>::new);

        for e in &generators {
            for f in &generators {
                assert_eq!(Skew::polar(e, f), Skew::polar(f, e));
                assert_eq!(Plane::polar(e, f), Plane::polar(f, e));
            }
        }
    }

    #[test]
    fn every_vector_squares_to_its_quadratic_form() {
        for v in Samples::vectors() {
            let embedded = Cl::vector(v.clone());

            assert_eq!(
                Cl::product(embedded.clone(), embedded),
                Cl::from_scalar(Cl::form(v))
            );
        }
        assert_eq!(
            Cl::form(Samples::vector(&[(2, "a"), (3, "b")])),
            Z::from(13)
        );
    }

    #[test]
    fn the_anticommutator_of_two_vectors_is_their_polar_form() {
        for v in Samples::vectors() {
            for w in Samples::vectors() {
                let (x, y) = (Cl::vector(v.clone()), Cl::vector(w.clone()));
                let polar = Cl::form(v.clone() + w.clone()) - Cl::form(v.clone()) - Cl::form(w);

                assert_eq!(
                    Cl::product(x.clone(), y.clone()) + Cl::product(y, x),
                    Cl::from_scalar(polar)
                );
            }
        }
    }

    #[test]
    fn multiplication_is_associative_and_distributes_over_addition() {
        let elements = Samples::elements();

        for x in &elements {
            for y in &elements {
                for z in &elements {
                    assert_eq!(
                        Cl::product(Cl::product(x.clone(), y.clone()), z.clone()),
                        Cl::product(x.clone(), Cl::product(y.clone(), z.clone()))
                    );
                    assert_eq!(
                        Cl::product(x.clone(), y.clone() + z.clone()),
                        Cl::product(x.clone(), y.clone()) + Cl::product(x.clone(), z.clone())
                    );
                    assert_eq!(
                        Cl::product(x.clone() + y.clone(), z.clone()),
                        Cl::product(x.clone(), z.clone()) + Cl::product(y.clone(), z.clone())
                    );
                }
            }
        }
    }

    #[test]
    fn the_empty_blade_is_a_two_sided_identity_of_multiplication() {
        for x in Samples::elements() {
            assert_eq!(Cl::product(Cl::one(), x.clone()), x);
            assert_eq!(Cl::product(x.clone(), Cl::one()), x);
        }
    }

    #[test]
    fn the_zero_form_gives_the_exterior_algebra() {
        type Zero = CliffordAlgebra<Integers, ZeroForm<Integers>>;

        for x in Samples::elements() {
            for y in Samples::elements() {
                assert_eq!(
                    Zero::product(x.clone(), y.clone()),
                    ExteriorAlgebra::<Integers>::wedge(x.clone(), y)
                );
            }
        }
    }

    #[test]
    fn grade_involution_is_an_automorphism_that_negates_vectors() {
        for v in Samples::vectors() {
            assert_eq!(Cl::grade_involution(Cl::vector(v.clone())), -Cl::vector(v));
        }
        for x in Samples::elements() {
            for y in Samples::elements() {
                assert_eq!(
                    Cl::grade_involution(Cl::product(x.clone(), y.clone())),
                    Cl::product(Cl::grade_involution(x.clone()), Cl::grade_involution(y))
                );
            }
        }
    }

    #[test]
    fn reversion_is_an_involutive_antiautomorphism_that_fixes_vectors() {
        for v in Samples::vectors() {
            assert_eq!(Cl::reversion(Cl::vector(v.clone())), Cl::vector(v));
        }
        for x in Samples::elements() {
            assert_eq!(Cl::reversion(Cl::reversion(x.clone())), x);
            for y in Samples::elements() {
                assert_eq!(
                    Cl::reversion(Cl::product(x.clone(), y.clone())),
                    Cl::product(Cl::reversion(y), Cl::reversion(x.clone()))
                );
            }
        }
    }

    #[test]
    fn the_embedding_of_vectors_is_linear() {
        for v in Samples::vectors() {
            for w in Samples::vectors() {
                assert_eq!(
                    Cl::vector(v.clone() + w.clone()),
                    Cl::vector(v.clone()) + Cl::vector(w)
                );
            }
            assert_eq!(
                Cl::vector(FreeModule::<Integers>::scale(Z::from(-3), v.clone())),
                Cl::scale(Z::from(-3), Cl::vector(v))
            );
        }
    }

    /// `a \mapsto \sigma_x`, `b \mapsto \sigma_z`, extended to products: real
    /// matrices that square to the identity and anticommute.
    fn matrix_of(x: &Element) -> Matrix<Integers> {
        let entries = |rows: [[i32; 2]; 2]| {
            Matrix::<Integers>::from_rows(
                rows.iter()
                    .map(|row| row.iter().copied().map(Z::from).collect())
                    .collect(),
            )
        };
        x.coefficients()
            .map(|(blade, coefficient)| {
                let scalar = Matrix::<Integers>::from_rows(vec![
                    vec![coefficient.clone(), Z::from(0)],
                    vec![Z::from(0), coefficient.clone()],
                ]);
                blade.generators().fold(scalar, |product, e| {
                    &product
                        * &match e.name() {
                            "a" => entries([[0, 1], [1, 0]]),
                            _ => entries([[1, 0], [0, -1]]),
                        }
                })
            })
            .fold(Matrix::zero(2, 2), |sum, term| sum + term)
    }

    #[test]
    fn the_plane_is_represented_by_two_by_two_matrices() {
        type Cl2 = CliffordAlgebra<Integers, Plane>;
        let elements = [
            Samples::term(1, &[]),
            Samples::term(2, &["a"]),
            Samples::term(1, &["a"]) + Samples::term(-3, &["b"]),
            Samples::term(1, &["a", "b"]) + Samples::term(5, &[]),
            Samples::term(2, &["a", "b"]) + Samples::term(1, &["b"]),
        ];

        for x in &elements {
            for y in &elements {
                assert_eq!(
                    matrix_of(&Cl2::product(x.clone(), y.clone())),
                    &matrix_of(x) * &matrix_of(y)
                );
            }
        }
    }

    #[test]
    fn lifting_to_the_exterior_algebra_is_the_identity_for_the_zero_form() {
        type Flat = CliffordAlgebra<Integers, ZeroForm<Integers>>;
        for x in Samples::elements() {
            assert_eq!(Flat::lift::<ExteriorAlgebra<Integers>>(x.clone()), x);
        }
    }

    #[test]
    fn lifting_to_the_algebra_itself_is_the_identity() {
        for x in Samples::elements() {
            assert_eq!(Cl::lift::<Cl>(x.clone()), x);
        }
    }

    #[test]
    fn generators_need_not_be_symbols() {
        /// `Q(n) = n` on the generators `0, 1, 2, \dots`, orthogonal.
        struct Diagonal;

        impl QuadraticForm<Integers> for Diagonal {
            type Generator = u8;

            fn square(e: &u8) -> Z {
                Z::from(*e)
            }

            fn polar(_: &u8, _: &u8) -> Z {
                Z::ZERO
            }
        }

        type Numbered = CliffordAlgebra<Integers, Diagonal>;
        let e = |n: u8| Numbered::vector(Vector::generator(n));
        assert_eq!(
            Numbered::product(e(3), e(3)),
            Numbered::from_scalar(Z::from(3))
        );
        assert_eq!(
            Numbered::product(e(2), e(1)),
            Numbered::negate(Numbered::product(e(1), e(2)))
        );
        assert_eq!(
            Numbered::product(e(1), e(2)),
            Vector::generator([1, 2].into_iter().collect::<Blade<u8>>())
        );
    }
}
