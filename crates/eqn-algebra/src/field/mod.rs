use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::str::FromStr;

use eqn_core::op::{BinaryOperator, Commutative, Inverse};
use eqn_core::set::Set;

use crate::algebra::Algebra;
use crate::ring::{Ring, RingElem};

/// Fields of fractions of an integral domain.
pub mod fraction;
/// Ordered fields.
pub mod ordered;
pub mod partial;

// ================================================================================
// Field
// ================================================================================

/// A field: a commutative ring whose multiplication has inverses for every
/// element except `zero()`. `invert(zero())` is a contract violation, not an
/// error; the operator's `Inverse` impl is only consulted for non-zero input.
///
/// # Mental model
///
/// Numbers with all four operations: the rationals, the finite fields
/// `F_p`, the complex numbers. Division by anything but zero is allowed,
/// so a linear equation `a x = b` with `a` nonzero has exactly one
/// solution, `b / a`.
///
/// # Why this shape
///
/// A field is a commutative ring whose multiplication also declares
/// [`Inverse`]. The one subtlety is zero, which has no inverse, so the
/// contract is that `invert(zero())` is never asked for. That is a hypothesis
/// about a value, so it is a documented panic rather than a type, in contrast
/// to `Fp<P>`, whose hypothesis (the prime) is about a constant and fails to
/// compile.
///
/// Fields are inferred in the same way as everything else, so `Fp<P>`
/// and the field of fractions of an integral domain are fields by their
/// operators alone.
///
/// # Examples
///
/// A prime field, with the characteristic checked when the program
/// compiles, and division as multiplication by the inverse:
///
/// ```
/// use eqn_algebra::field::{Field, Fp, PrimeField};
///
/// type F7 = PrimeField<7>;
///
/// let three = Fp::<7>::new(3);
/// let inverse = F7::invert(three);
/// assert_eq!(inverse, Fp::<7>::new(5));
/// assert_eq!(three * inverse, Fp::<7>::one());
/// ```
///
/// The rationals are not a type of their own but the field of fractions
/// of the integers, a quotient by equality of ratios:
///
/// ```
/// use eqn_algebra::number::Q;
///
/// assert_eq!("6/4".parse::<Q>().unwrap(), "3/2".parse::<Q>().unwrap());
/// ```
///
/// # See also
///
/// [`fraction`] for the field of fractions of an integral domain,
/// [`FieldExtension`] and [`FiniteExtension`] for towers, and
/// `eqn_poly::finite_field` for `F_{p^n}`.
pub trait Field: Ring<Multiplication: Commutative + Inverse> {
    /// Source spelling of division.
    const DIV_SYMBOL: &'static str = <Self::Multiplication as Inverse>::INVERSE_SYMBOL;

    /// The multiplicative inverse of nonzero `a`.
    ///
    /// # Panics
    ///
    /// May panic if `a` is zero.
    fn invert(a: RingElem<Self>) -> RingElem<Self> {
        <Self::Multiplication as Inverse>::inverse(a)
    }
}

/// Any ring whose multiplication is commutative and invertible is a field
/// for free.
impl<R> Field for R
where
    R: Ring,
    R::Multiplication: Commutative + Inverse,
{
}

/// A set whose elements can have square roots, and a rule for finding them.
///
/// # Mental model
///
/// The question "is there an element whose square is this one" asked of a
/// set that may not have an answer: the rationals have `9/4` but not
/// `2`'s root, the real algebraic numbers have both. An ordered set returns
/// the nonnegative root, so the answer is one element, not two.
///
/// # Why this shape
///
/// Square roots are not field operations, and a field that lacks them is
/// no worse a field. A construction that needs a root, such as a
/// normalized basis of a Lie algebra, asks for this trait of the elements
/// of its field and gets `None` where the root is missing, instead of an
/// approximation. The trait is on the set, not on the field structure,
/// because the set is a type of its own that its own crate can implement
/// it for.
///
/// # Examples
///
/// ```
/// use eqn_algebra::field::SquareRoot;
/// use eqn_algebra::number::Q;
///
/// let q = |text: &str| text.parse::<Q>().unwrap();
/// assert_eq!(q("9/4").square_root(), Some(q("3/2")));
/// assert_eq!(q("2").square_root(), None);
/// assert_eq!(q("-1").square_root(), None);
/// ```
pub trait SquareRoot: Sized {
    /// A square root of the element, the nonnegative one in an ordered set,
    /// or `None` when the set has none.
    fn square_root(&self) -> Option<Self>;
}

/// A field equipped with a chosen base-field algebra structure.
pub trait FieldExtension: Field + Algebra<Scalars = Self::BaseField> {
    /// The field this one extends.
    type BaseField: Field;
}

/// A finite-dimensional field extension.
pub trait FiniteExtension: FieldExtension {
    /// The dimension over the base field.
    const DEGREE: usize;
}

/// Element alias for the base field of an extension.
pub type BaseFieldElem<E> = RingElem<<E as FieldExtension>::BaseField>;

/// A residue modulo the prime `P`. The type is the set `F_p`;
/// [`PrimeField<P>`] is its field structure.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd, Set)]
pub struct Fp<const P: u64> {
    value: u64,
}

/// TODO: Implement as bignum
impl<const P: u64> Fp<P> {
    /// TODO: Use a faster primality test algorithm
    /// Thought of using Miller-Rabin, but a slight problem is to define the
    /// bounds on determining how many primes to test
    pub const fn is_valid() -> bool {
        if P < 2 {
            return false;
        }
        let mut divisor = 2;
        while divisor <= P / divisor {
            if P.is_multiple_of(divisor) {
                return false;
            }
            divisor += 1;
        }
        true
    }

    /// The primality hypothesis on `P`. Every constructor of an element
    /// forces it in a `const` block, so a composite characteristic fails to
    /// compile and an element that exists carries the hypothesis with it.
    pub const fn assert_valid() {
        assert!(Self::is_valid(), "prime-field characteristic must be prime");
    }

    /// The residue `0`.
    pub const fn zero() -> Self {
        const { Fp::<P>::assert_valid() };
        Self { value: 0 }
    }

    /// The residue `1`.
    pub const fn one() -> Self {
        const { Fp::<P>::assert_valid() };
        Self { value: 1 }
    }

    /// The residue of `value` modulo `P`.
    pub fn new(value: u64) -> Self {
        const { Fp::<P>::assert_valid() };
        Self { value: value % P }
    }

    /// TODO: Implement as bignum
    pub fn from_i64(value: i64) -> Self {
        const { Fp::<P>::assert_valid() };
        let modulus = i128::from(P);
        let value = i128::from(value).rem_euclid(modulus) as u64;
        Self { value }
    }

    /// TODO: Implement as bignum
    pub const fn value(self) -> u64 {
        self.value
    }

    /// Whether this is the residue `0`.
    pub const fn is_zero(self) -> bool {
        self.value == 0
    }

    /// `self^{exponent}`.
    pub fn pow(self, mut exponent: u64) -> Self {
        let mut acc = Self::one();
        let mut base = self;
        while exponent > 0 {
            if exponent & 1 == 1 {
                acc = acc * base;
            }
            exponent >>= 1;
            if exponent > 0 {
                base = base * base;
            }
        }
        acc
    }

    /// The multiplicative inverse of a nonzero residue.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero. [`Self::checked_inverse`] returns `None`
    /// instead.
    pub fn inverse(self) -> Self {
        self.checked_inverse()
            .expect("zero has no multiplicative inverse")
    }

    /// The multiplicative inverse of `self`, or `None` if `self` is zero.
    pub fn checked_inverse(self) -> Option<Self> {
        (!self.is_zero()).then(|| self.pow(P - 2))
    }

    fn product(self, rhs: Self) -> Self {
        let value = (u128::from(self.value) * u128::from(rhs.value)) % u128::from(P);
        Self {
            value: value as u64,
        }
    }
}

impl<const P: u64> fmt::Debug for Fp<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Fp").field(&self.value).finish()
    }
}

/// The least nonnegative residue, which [`FromStr`] reads back.
impl<const P: u64> fmt::Display for Fp<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value.fmt(f)
    }
}

impl<const P: u64> From<u64> for Fp<P> {
    fn from(value: u64) -> Self {
        Self::new(value)
    }
}

impl<const P: u64> From<i64> for Fp<P> {
    fn from(value: i64) -> Self {
        Self::from_i64(value)
    }
}

/// Reads an integer, reduced modulo `P`; negative values are allowed.
impl<const P: u64> FromStr for Fp<P> {
    type Err = std::num::ParseIntError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.parse::<u64>() {
            Ok(value) => Ok(Self::new(value)),
            Err(_) => s.parse::<i64>().map(Self::from_i64),
        }
    }
}

impl<const P: u64> Add for Fp<P> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let value = (u128::from(self.value) + u128::from(rhs.value)) % u128::from(P);
        Self {
            value: value as u64,
        }
    }
}

impl<const P: u64> Sub for Fp<P> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}

impl<const P: u64> Neg for Fp<P> {
    type Output = Self;

    fn neg(self) -> Self {
        if self.is_zero() {
            self
        } else {
            Self {
                value: P - self.value,
            }
        }
    }
}

impl<const P: u64> Mul for Fp<P> {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        self.product(rhs)
    }
}

/// # Panics
///
/// Panics if `rhs` is zero.
impl<const P: u64> Div for Fp<P> {
    type Output = Self;

    fn div(self, rhs: Self) -> Self {
        self.product(rhs.inverse())
    }
}

/// Addition modulo `P`.
#[derive(BinaryOperator)]
#[operator(domain = Fp<P>, symbol = "+", apply = Add::add, identity = Fp::zero(), inverse = Neg::neg, inverse_symbol = "-", associative, commutative)]
pub struct FpAdd<const P: u64>;

/// Multiplication modulo `P`.
#[derive(BinaryOperator)]
#[operator(domain = Fp<P>, symbol = "*", apply = Mul::mul, identity = Fp::one(), inverse = |a| a.inverse(), inverse_symbol = "/", associative, commutative)]
pub struct FpMul<const P: u64>;

/// The finite prime field `F_p`: the tuple of its operations.
///
/// `P` is part of the algebraic contract: it must be prime.
pub type PrimeField<const P: u64> = (FpAdd<P>, FpMul<P>);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring::SemiRing;

    #[test]
    fn a_residue_prints_as_the_least_nonnegative_representative() {
        assert_eq!(Fp::<7>::from(-1i64).to_string(), "6");
        for value in 0..7u64 {
            let residue = Fp::<7>::new(value);
            assert_eq!(residue.to_string().parse::<Fp<7>>().unwrap(), residue);
        }
    }

    #[test]
    fn prime_field_elements_normalize_residues() {
        type F5 = Fp<5>;

        assert_eq!(F5::new(7).value(), 2);
        assert_eq!(F5::from_i64(-1).value(), 4);
        assert_eq!(F5::from_i64(-13).value(), 2);
    }

    #[test]
    fn prime_field_elements_parse_modulo_p() {
        type E = Fp<5>;

        assert_eq!("7".parse::<E>().unwrap(), E::new(2));
        assert_eq!("-1".parse::<E>().unwrap(), E::new(4));
        assert!("x".parse::<E>().is_err());
    }

    #[test]
    fn prime_field_arithmetic_is_modulo_p() {
        type F5 = PrimeField<5>;
        type E = Fp<5>;

        assert_eq!(F5::add(E::new(3), E::new(4)), E::new(2));
        assert_eq!(F5::negate(E::new(2)), E::new(3));
        assert_eq!(F5::multiply(E::new(3), E::new(4)), E::new(2));
        assert_eq!(F5::invert(E::new(2)), E::new(3));
        assert_eq!(E::new(3) - E::new(4), E::new(4));
        assert_eq!(E::new(3) / E::new(2), E::new(4));
    }

    #[test]
    fn every_nonzero_prime_field_element_has_an_inverse() {
        type F7 = PrimeField<7>;
        type E = Fp<7>;

        for value in 1..7 {
            let x = E::new(value);
            assert_eq!(F7::multiply(x, F7::invert(x)), F7::one());
        }
    }

    #[test]
    fn prime_field_constants_match_element_identities() {
        type F5 = PrimeField<5>;
        type E = Fp<5>;

        assert_eq!(F5::zero(), E::zero());
        assert_eq!(F5::one(), E::one());
    }

    #[test]
    fn only_zero_has_no_checked_inverse() {
        assert_eq!(Fp::<7>::zero().checked_inverse(), None);
        for value in 1..7u64 {
            let residue = Fp::<7>::new(value);
            assert_eq!(residue.checked_inverse(), Some(residue.inverse()));
            assert_eq!(residue * residue.inverse(), Fp::<7>::one());
        }
    }
}
