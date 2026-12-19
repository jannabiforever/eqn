use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use eqn_core::op::BinaryOperator;
use eqn_core::set::Set;
use eqn_parser::{Ast, Grammar, ToAst};

use crate::ring::{CommutativeRing, RingElem, RingExpr};

/// An element `a + b i` of `R[i] = R[x] / (x^2 + 1)`, the commutative ring
/// `R` with a square root `i` of `-1` adjoined.
///
/// Over the integers these are the Gaussian integers, and over the rationals
/// the Gaussian rationals.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct Complex<R: CommutativeRing> {
    real: RingElem<R>,
    imaginary: RingElem<R>,
}

impl<R: CommutativeRing> Complex<R> {
    /// `real + imaginary \cdot i`.
    pub fn new(real: RingElem<R>, imaginary: RingElem<R>) -> Self {
        Self { real, imaginary }
    }

    /// The image `a + 0 i` of an element `a` of `R`.
    pub fn from_real(real: RingElem<R>) -> Self {
        Self::new(real, R::zero())
    }

    /// `0`.
    pub fn zero() -> Self {
        Self::from_real(R::zero())
    }

    /// `1`.
    pub fn one() -> Self {
        Self::from_real(R::one())
    }

    /// The adjoined root `i` of `x^2 + 1`.
    pub fn i() -> Self {
        Self::new(R::zero(), R::one())
    }

    /// The coefficient `a` of `a + b i`.
    pub fn real(&self) -> &RingElem<R> {
        &self.real
    }

    /// The coefficient `b` of `a + b i`.
    pub fn imaginary(&self) -> &RingElem<R> {
        &self.imaginary
    }

    /// The conjugate `a - b i`, the image under the automorphism of `R[i]`
    /// over `R` that sends `i` to `-i`.
    pub fn conjugate(self) -> Self {
        Self::new(self.real, R::negate(self.imaginary))
    }

    /// The norm `a^2 + b^2`, the product of `a + b i` with its conjugate.
    pub fn norm(&self) -> RingElem<R> {
        R::add(
            R::multiply(self.real.clone(), self.real.clone()),
            R::multiply(self.imaginary.clone(), self.imaginary.clone()),
        )
    }
}

impl<R: CommutativeRing> Set for Complex<R> {}

/// `a + b*i` in the notation of a ring expression over `R`, with the
/// adjoined root written `i`: `2 - 3*i`, `-i`, `5`.
impl<R: CommutativeRing> ToAst for Complex<R>
where
    RingElem<R>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        RingExpr::<R>::notation()
    }

    fn to_ast(&self) -> Ast {
        RingExpr::<R>::combination([
            (Ast::Number("1".to_owned()), self.real.clone()),
            (Ast::Ident("i".to_owned()), self.imaginary.clone()),
        ])
    }
}

/// `a + b*i`, as [`ToAst`] writes it.
impl<R: CommutativeRing> fmt::Display for Complex<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

/// The sum, coefficient by coefficient.
impl<R: CommutativeRing> Add for Complex<R> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        Self::new(
            R::add(self.real, other.real),
            R::add(self.imaginary, other.imaginary),
        )
    }
}

/// The additive inverse, coefficient by coefficient.
impl<R: CommutativeRing> Neg for Complex<R> {
    type Output = Self;

    fn neg(self) -> Self {
        Self::new(R::negate(self.real), R::negate(self.imaginary))
    }
}

/// `(a + b i)(c + d i) = (a c - b d) + (a d + b c) i`.
impl<R: CommutativeRing> Mul for Complex<R> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        let (a, b, c, d) = (self.real, self.imaginary, other.real, other.imaginary);
        Self::new(
            R::add(
                R::multiply(a.clone(), c.clone()),
                R::negate(R::multiply(b.clone(), d.clone())),
            ),
            R::add(R::multiply(a, d), R::multiply(b, c)),
        )
    }
}

/// Addition of `R[i]`.
#[derive(BinaryOperator)]
#[operator(
    domain = Complex<R>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = Complex::zero(),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative
)]
pub struct ComplexAdd<R: CommutativeRing>(PhantomData<R>);

/// Multiplication of `R[i]`.
#[derive(BinaryOperator)]
#[operator(
    domain = Complex<R>,
    symbol = R::MUL_SYMBOL,
    apply = Mul::mul,
    identity = Complex::one(),
    associative,
    commutative
)]
pub struct ComplexMul<R: CommutativeRing>(PhantomData<R>);

/// The commutative ring `R[i] = R[x] / (x^2 + 1)`.
pub type Complexes<R> = (ComplexAdd<R>, ComplexMul<R>);

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};
    use crate::ring::{Ring, SemiRing};

    type Integers = (ZAdd, ZMul);
    type Gaussian = Complexes<Integers>;

    fn gaussian(real: i32, imaginary: i32) -> Complex<Integers> {
        Complex::new(Z::from(real), Z::from(imaginary))
    }

    fn samples() -> Vec<Complex<Integers>> {
        [(0, 0), (1, 0), (0, 1), (2, -3), (-1, 4), (5, 5)]
            .map(|(a, b)| gaussian(a, b))
            .to_vec()
    }

    #[test]
    fn the_adjoined_root_squares_to_minus_one() {
        let i = Complex::<Integers>::i();
        assert_eq!(Gaussian::multiply(i.clone(), i), gaussian(-1, 0));
    }

    #[test]
    fn gaussian_integers_satisfy_the_commutative_ring_laws() {
        for a in samples() {
            assert_eq!(Gaussian::add(a.clone(), Gaussian::zero()), a);
            assert_eq!(Gaussian::multiply(a.clone(), Gaussian::one()), a);
            assert_eq!(
                Gaussian::add(a.clone(), Gaussian::negate(a.clone())),
                Gaussian::zero()
            );
            for b in samples() {
                assert_eq!(
                    Gaussian::add(a.clone(), b.clone()),
                    Gaussian::add(b.clone(), a.clone())
                );
                assert_eq!(
                    Gaussian::multiply(a.clone(), b.clone()),
                    Gaussian::multiply(b.clone(), a.clone())
                );
                for c in samples() {
                    assert_eq!(
                        Gaussian::multiply(Gaussian::multiply(a.clone(), b.clone()), c.clone()),
                        Gaussian::multiply(a.clone(), Gaussian::multiply(b.clone(), c.clone()))
                    );
                    assert_eq!(
                        Gaussian::multiply(a.clone(), Gaussian::add(b.clone(), c.clone())),
                        Gaussian::add(
                            Gaussian::multiply(a.clone(), b.clone()),
                            Gaussian::multiply(a.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn conjugation_is_an_involutive_ring_automorphism() {
        for a in samples() {
            assert_eq!(a.clone().conjugate().conjugate(), a);
            for b in samples() {
                assert_eq!(
                    Gaussian::add(a.clone(), b.clone()).conjugate(),
                    Gaussian::add(a.clone().conjugate(), b.clone().conjugate())
                );
                assert_eq!(
                    Gaussian::multiply(a.clone(), b.clone()).conjugate(),
                    Gaussian::multiply(a.clone().conjugate(), b.clone().conjugate())
                );
            }
        }
    }

    #[test]
    fn the_norm_is_the_product_with_the_conjugate() {
        for a in samples() {
            assert_eq!(
                Gaussian::multiply(a.clone(), a.clone().conjugate()),
                Complex::from_real(a.norm())
            );
        }
    }

    #[test]
    fn gaussian_integers_are_written_with_the_root_named_i() {
        for (value, text) in [
            (gaussian(0, 0), "0"),
            (gaussian(5, 0), "5"),
            (gaussian(-5, 0), "-5"),
            (gaussian(0, 1), "i"),
            (gaussian(0, -1), "-i"),
            (gaussian(0, 4), "4*i"),
            (gaussian(2, -3), "2 - 3*i"),
            (gaussian(-1, 1), "-1 + i"),
        ] {
            assert_eq!(value.to_string(), text);
        }
    }

    #[test]
    fn gaussian_integers_are_written_in_latex() {
        use eqn_core::print::ToMath;
        assert_eq!(gaussian(2, -3).latex().to_string(), "2 - 3 i");
        assert_eq!(gaussian(0, -1).latex().to_string(), "-i");
    }
}
