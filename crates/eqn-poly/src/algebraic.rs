//! The algebraic numbers: the complex roots of polynomials over the
//! rationals, as a field with exact arithmetic. A number is held by its
//! real and imaginary parts, which are real algebraic numbers.
//!
//! # Mental model
//!
//! The algebraic numbers are the complex numbers that are roots of
//! polynomials with rational coefficients, and they are closed under
//! arithmetic and division: the field `\overline{\mathbb{Q}}`, the smallest
//! field in which every rational polynomial splits into linear factors. A
//! number is `a + b i` with `a` and `b` real algebraic, so a complex
//! computation is two exact real ones.
//!
//! # Why this shape
//!
//! This is the completion of the rationals the solvers need. A solver
//! answers with the roots that lie in its coefficient ring, and when the
//! ring is this field there is no root it can miss: every polynomial of
//! degree `n` has `n` roots, with multiplicity. Equations with constant
//! coefficients, and the cases of Kovacic's algorithm, use it to make
//! their answers complete where the rationals leave them partial.
//!
//! The real and imaginary parts are real algebraic numbers, so an algebraic
//! number inherits exact arithmetic and decidable equality from them, and
//! the field needs no new technique of its own.
//!
//! The order on [`Algebraic`] is a total order for sorting, not an order
//! of the field: `i` is neither positive nor negative.
//!
//! # Examples
//!
//! The four fourth roots of unity are the roots of `x^4 - 1`, and `i` is
//! exactly a square root of `-1`:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::algebraic::Algebraic;
//! use eqn_poly::univariate::Univariate;
//!
//! let f = "x^4 - 1".parse::<Polynomial<(QAdd, QMul)>>().unwrap();
//! let roots = Algebraic::roots_of(&Univariate::try_from(f).unwrap());
//!
//! assert_eq!(roots.len(), 4);
//! assert!(roots.contains(&Algebraic::i()));
//!
//! let minus_one = "-1".parse::<Algebraic>().unwrap();
//! assert_eq!(Algebraic::i().product(Algebraic::i()), minus_one);
//! assert_eq!(minus_one.square_root(), Algebraic::i());
//! ```
//!
//! Multiplicities add up to the degree, which the real roots alone would
//! not give:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::algebraic::Algebraic;
//! use eqn_poly::univariate::Univariate;
//!
//! let f = "(x^2 + 1)^2 (x - 1)"
//!     .parse::<Polynomial<(QAdd, QMul)>>()
//!     .unwrap();
//! let roots = Algebraic::roots_with_multiplicities_of(&Univariate::try_from(f).unwrap());
//!
//! assert_eq!(
//!     roots
//!         .iter()
//!         .map(|(_, multiplicity)| multiplicity)
//!         .sum::<usize>(),
//!     5
//! );
//! ```
//!
//! # See also
//!
//! - [`crate::real_algebraic`]: the real parts and the ordered field they form.
//! - [`crate::constant_coefficients`], [`crate::kovacic`],
//!   [`crate::integration`]: results that are complete over these numbers.
//! - [`crate::factor`]: the factoring of the minimal polynomials.

use std::fmt;
use std::ops::{Add, Mul, Neg};
use std::str::FromStr;

use eqn_algebra::field::Field;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::set::{Set, Z};
use eqn_core::symbol::Symbol;
use eqn_parser::{Ast, FromAst, Grammar, ParseError, ToAst};

use crate::Polynomial;
use crate::arithmetic::Arithmetic;
use crate::real_algebraic::{RealAlgebraic, RealAlgebraicNumbers};
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;

/// A closed interval with rational endpoints.
type Interval = (Q, Q);

/// An algebraic number `a + b i`, with `a` and `b` real algebraic. The
/// parts determine the number and are determined by it, so equality of
/// values is equality of numbers.
///
/// NOTE: `Ord` compares the real parts and then the imaginary parts. It
/// is a total order for sorting, not an order of the field.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Algebraic {
    real: RealAlgebraic,
    imaginary: RealAlgebraic,
}

impl Set for Algebraic {}

impl From<RealAlgebraic> for Algebraic {
    fn from(real: RealAlgebraic) -> Self {
        Self {
            real,
            imaginary: RealAlgebraic::zero(),
        }
    }
}

impl From<Q> for Algebraic {
    fn from(q: Q) -> Self {
        Self::from(RealAlgebraic::from(q))
    }
}

impl Algebraic {
    /// `real + imaginary \cdot i`.
    pub const fn new(real: RealAlgebraic, imaginary: RealAlgebraic) -> Self {
        Self { real, imaginary }
    }

    /// Zero.
    pub fn zero() -> Self {
        Self::from(RealAlgebraic::zero())
    }

    /// One.
    pub fn one() -> Self {
        Self::from(RealAlgebraic::one())
    }

    /// The imaginary unit `i`.
    pub fn i() -> Self {
        Self::new(RealAlgebraic::zero(), RealAlgebraic::one())
    }

    /// The real part.
    pub const fn real(&self) -> &RealAlgebraic {
        &self.real
    }

    /// The imaginary part.
    pub const fn imaginary(&self) -> &RealAlgebraic {
        &self.imaginary
    }

    /// Whether the number is real.
    pub fn is_real(&self) -> bool {
        self.imaginary == RealAlgebraic::zero()
    }

    /// The complex conjugate `a - b i`.
    pub fn conjugate(self) -> Self {
        Self::new(self.real, -self.imaginary)
    }

    /// The squared absolute value `a^2 + b^2`.
    pub fn norm(&self) -> RealAlgebraic {
        self.real.clone() * self.real.clone() + self.imaginary.clone() * self.imaginary.clone()
    }

    /// `self + other`.
    pub fn sum(self, other: Self) -> Self {
        Self::new(self.real + other.real, self.imaginary + other.imaginary)
    }

    /// `-self`.
    pub fn negative(self) -> Self {
        Self::new(-self.real, -self.imaginary)
    }

    /// `self \cdot other`.
    pub fn product(self, other: Self) -> Self {
        let real = self.real.clone() * other.real.clone()
            + -(self.imaginary.clone() * other.imaginary.clone());
        let imaginary = self.real * other.imaginary + self.imaginary * other.real;
        Self::new(real, imaginary)
    }

    /// `1 / self`, the conjugate over the norm.
    ///
    /// # Panics
    ///
    /// Panics if `self` is zero. [`Self::checked_reciprocal`] returns `None`
    /// instead.
    pub fn reciprocal(self) -> Self {
        self.checked_reciprocal().expect("zero has no reciprocal")
    }

    /// `1 / self`, or `None` if `self` is zero.
    pub fn checked_reciprocal(self) -> Option<Self> {
        if self == Self::zero() {
            return None;
        }
        let scale = self.norm().reciprocal();
        let conjugate = self.conjugate();
        Some(Self::new(
            conjugate.real * scale.clone(),
            conjugate.imaginary * scale,
        ))
    }

    /// The order of the rationals `a` and `b`.
    fn below(a: &Q, b: &Q) -> bool {
        let difference = Rationals::add(a.clone(), Rationals::negate(b.clone()));
        *difference.representative().numerator() < Z::from(0)
    }

    /// `[x + y]` for `x` in `a` and `y` in `b`.
    fn interval_sum(a: &Interval, b: &Interval) -> Interval {
        (
            Rationals::add(a.0.clone(), b.0.clone()),
            Rationals::add(a.1.clone(), b.1.clone()),
        )
    }

    /// `[x y]` for `x` in `a` and `y` in `b`.
    fn interval_product(a: &Interval, b: &Interval) -> Interval {
        let corners = [
            Rationals::multiply(a.0.clone(), b.0.clone()),
            Rationals::multiply(a.0.clone(), b.1.clone()),
            Rationals::multiply(a.1.clone(), b.0.clone()),
            Rationals::multiply(a.1.clone(), b.1.clone()),
        ];
        let pick = |least: bool| {
            corners
                .iter()
                .cloned()
                .reduce(|kept, next| match Self::below(&next, &kept) == least {
                    true => next,
                    false => kept,
                })
                .expect("four corners")
        };
        (pick(true), pick(false))
    }

    /// Whether `f` may vanish somewhere on the box `real + imaginary i`:
    /// whether zero lies in the interval evaluation of both parts of `f`
    /// by Horner's rule.
    fn may_vanish(f: &Univariate<Rationals>, real: &Interval, imaginary: &Interval) -> bool {
        let point = |q: &Q| (q.clone(), q.clone());
        let negated = |a: Interval| (Rationals::negate(a.1), Rationals::negate(a.0));
        let zero = point(&Rationals::zero());
        let (value_real, value_imaginary) =
            f.coefficients()
                .iter()
                .rev()
                .fold((zero.clone(), zero), |(re, im), c| {
                    let next_real = Self::interval_sum(
                        &Self::interval_product(&re, real),
                        &negated(Self::interval_product(&im, imaginary)),
                    );
                    let next_imaginary = Self::interval_sum(
                        &Self::interval_product(&re, imaginary),
                        &Self::interval_product(&im, real),
                    );
                    (Self::interval_sum(&next_real, &point(c)), next_imaginary)
                });
        let holds_zero = |a: &Interval| {
            !Self::below(&Rationals::zero(), &a.0) && !Self::below(&a.1, &Rationals::zero())
        };
        holds_zero(&value_real) && holds_zero(&value_imaginary)
    }

    /// The real and imaginary parts of `f(a + b i)` as polynomials in the
    /// symbols `a` and `b`.
    fn parts(f: &Univariate<Rationals>) -> (Polynomial<Rationals>, Polynomial<Rationals>) {
        let a = Polynomial::from(Symbol::new("a"));
        let b = Polynomial::from(Symbol::new("b"));
        f.coefficients().iter().rev().fold(
            (Polynomial::zero(), Polynomial::zero()),
            |(re, im), c| {
                let real = re.clone() * a.clone() + -(im.clone() * b.clone());
                let imaginary = re * b.clone() + im * a.clone();
                (real + Polynomial::constant(c.clone()), imaginary)
            },
        )
    }

    /// The roots of the monic irreducible `f` with a positive imaginary
    /// part.
    fn upper_roots_of_irreducible(f: &Univariate<Rationals>, real_roots: usize) -> Vec<Self> {
        let pairs = (f.degree().expect("an irreducible polynomial is not zero") - real_roots) / 2;
        if pairs == 0 {
            return Vec::new();
        }
        // NOTE: the real parts of the roots are among the roots of the
        // resultant in `b` of the two parts of `f(a + b i)`, and the
        // imaginary parts among those of the resultant in `a`.
        let (real, imaginary) = Self::parts(f);
        let eliminated = |s: &str| {
            let resultant = real.clone().resultant(imaginary.clone(), &Symbol::new(s));
            Univariate::try_from(resultant).expect("the resultant is a polynomial in one symbol")
        };
        let real_parts = RealAlgebraic::roots_of(&eliminated("b"));
        let imaginary_parts: Vec<RealAlgebraic> = RealAlgebraic::roots_of(&eliminated("a"))
            .into_iter()
            .filter(|b| b.sign().is_gt())
            .collect();

        // NOTE: every root is one of the candidates, and a candidate
        // that is not a root is ruled out at some precision, so the
        // candidates left are the roots once their number is right.
        let mut candidates: Vec<(&RealAlgebraic, &RealAlgebraic)> = real_parts
            .iter()
            .flat_map(|a| imaginary_parts.iter().map(move |b| (a, b)))
            .collect();
        let mut width = Rationals::one();
        while candidates.len() > pairs {
            width = Rationals::multiply(width, Rationals::invert(Rationals::from_usize(16)));
            candidates.retain(|(a, b)| {
                Self::may_vanish(f, &a.approximation(&width), &b.approximation(&width))
            });
        }
        candidates
            .into_iter()
            .map(|(a, b)| Self::new(a.clone(), b.clone()))
            .collect()
    }

    /// The principal square root: the one with a positive real part, or
    /// with real part zero and a nonnegative imaginary part.
    pub fn square_root(&self) -> Self {
        // NOTE: `\sqrt{a + b i} = \sqrt{(|z| + a) / 2} \pm i \sqrt{(|z| - a) /
        // 2}` with the sign of `b`.
        let half = RealAlgebraic::from(Rationals::invert(Rationals::from_usize(2)));
        let modulus = (self.real.clone() * self.real.clone()
            + self.imaginary.clone() * self.imaginary.clone())
        .square_root()
        .expect("a sum of squares is not negative");
        let part = |shift: RealAlgebraic| {
            ((modulus.clone() + shift) * half.clone())
                .square_root()
                .expect("the modulus bounds the real part")
        };
        let real = part(self.real.clone());
        let imaginary = part(self.real.clone().negative());
        match self.imaginary.sign().is_lt() {
            true => Self::new(real, imaginary.negative()),
            false => Self::new(real, imaginary),
        }
    }

    /// The distinct complex roots of `f`, as many as the degree of its
    /// square-free part, ordered by the real part and then by the
    /// imaginary part.
    ///
    /// # Panics
    ///
    /// Panics if `f` is zero.
    pub fn roots_of(f: &Univariate<Rationals>) -> Vec<Self> {
        let mut roots: Vec<Self> = Polynomials::factor(f.clone())
            .factors
            .iter()
            .flat_map(|(factor, _)| {
                let real = RealAlgebraic::roots_of(factor);
                let upper = Self::upper_roots_of_irreducible(factor, real.len());
                let lower: Vec<Self> = upper.iter().cloned().map(Self::conjugate).collect();
                real.into_iter().map(Self::from).chain(upper).chain(lower)
            })
            .collect();
        roots.sort();
        roots
    }

    /// The distinct complex roots of `f` with their multiplicities, in the
    /// order of `roots_of`. The multiplicities add up to the degree of `f`.
    ///
    /// # Panics
    ///
    /// Panics if `f` is zero.
    pub fn roots_with_multiplicities_of(f: &Univariate<Rationals>) -> Vec<(Self, usize)> {
        let mut roots: Vec<(Self, usize)> = Polynomials::factor(f.clone())
            .factors
            .iter()
            .flat_map(|(factor, multiplicity)| {
                Self::roots_of(factor)
                    .into_iter()
                    .map(move |root| (root, multiplicity.get()))
            })
            .collect();
        roots.sort();
        roots
    }
}

/// The real number when the imaginary part is zero, and otherwise
/// `a + b*i` with the parts as [`RealAlgebraic`] writes them.
impl ToAst for Algebraic {
    fn notation() -> anyhow::Result<Grammar> {
        RealAlgebraic::notation()
    }

    fn to_ast(&self) -> Ast {
        let unit = Ast::Ident("i".to_owned());
        let negative = self.imaginary.sign().is_lt();
        let magnitude = match negative {
            true => self.imaginary.clone().negative(),
            false => self.imaginary.clone(),
        };
        let unscaled = magnitude == RealAlgebraic::one();
        let term = match unscaled {
            true => unit.clone(),
            false => Ast::infix("*", magnitude.to_ast(), unit.clone()),
        };
        // NOTE: the negation binds tighter than the product, so a negative
        // multiple carries its sign on the coefficient: `-1/2*i`.
        match (self.is_real(), self.real == RealAlgebraic::zero(), negative) {
            (true, _, _) => self.real.to_ast(),
            (false, true, true) if unscaled => Ast::prefixed("-", unit),
            (false, true, true) => Ast::infix("*", self.imaginary.to_ast(), unit),
            (false, true, false) => term,
            (false, false, true) => Ast::infix("-", self.real.to_ast(), term),
            (false, false, false) => Ast::infix("+", self.real.to_ast(), term),
        }
    }
}

/// The syntax of [`ToAst`]: `sqrt(2)`, `-i`, `-1/2 + 1/2*sqrt(3)*i`.
impl fmt::Display for Algebraic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

/// The constants are the imaginary unit `i`, the principal square root
/// `sqrt(z)` of any number `z`, and the constants of the real algebraic
/// numbers.
impl Arithmetic for AlgebraicNumbers {
    fn constant(ast: Ast) -> Result<Algebraic, ParseError> {
        match ast {
            Ast::Ident(name) if name == "i" => Ok(Algebraic::i()),
            Ast::Call(name, arguments) if name == "sqrt" => {
                let radicand = Self::value(Self::sole_argument(&name, arguments)?)?;
                Ok(radicand.square_root())
            }
            ast => RealAlgebraicNumbers::constant(ast).map(Algebraic::from),
        }
    }
}

/// The notation of [`ToAst`] read as arithmetic: the notation of
/// [`RealAlgebraic`] with the imaginary unit `i`, and with `sqrt(z)` the
/// principal square root of any number `z`.
impl FromAst for Algebraic {
    fn grammar() -> anyhow::Result<Grammar> {
        Self::notation()
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        AlgebraicNumbers::value(ast)
    }
}

/// Reads what [`Display`](fmt::Display) writes back to the same number.
impl FromStr for Algebraic {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

impl Add for Algebraic {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.sum(rhs)
    }
}

impl Neg for Algebraic {
    type Output = Self;

    fn neg(self) -> Self {
        self.negative()
    }
}

impl Mul for Algebraic {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        self.product(rhs)
    }
}

// ================================================================================
// The field
// ================================================================================

/// Addition of algebraic numbers.
#[derive(BinaryOperator)]
#[operator(
    domain = Algebraic,
    symbol = "+",
    apply = Algebraic::sum,
    identity = Algebraic::zero(),
    inverse = Algebraic::negative,
    inverse_symbol = "-",
    associative,
    commutative
)]
pub struct AlgebraicAdd;

/// Multiplication of algebraic numbers.
#[derive(BinaryOperator)]
#[operator(
    domain = Algebraic,
    symbol = "*",
    apply = Algebraic::product,
    identity = Algebraic::one(),
    inverse = Algebraic::reciprocal,
    inverse_symbol = "/",
    associative,
    commutative
)]
pub struct AlgebraicMul;

/// The field of algebraic numbers, the algebraic closure of the
/// rationals.
pub type AlgebraicNumbers = (AlgebraicAdd, AlgebraicMul);

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::Fraction;
    use eqn_core::quotient::Quotient;

    use super::*;

    type C = AlgebraicNumbers;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn rational(numerator: i64, denominator: i64) -> Algebraic {
        let fraction = Fraction::new(Z::from(numerator), Z::from(denominator));
        Algebraic::from(Quotient::new(fraction))
    }

    /// `f(z)` by Horner's rule.
    fn value(f: &Univariate<Rationals>, z: &Algebraic) -> Algebraic {
        f.coefficients()
            .iter()
            .rev()
            .fold(Algebraic::zero(), |sum, c| {
                sum * z.clone() + Algebraic::from(c.clone())
            })
    }

    fn samples() -> Vec<Algebraic> {
        let root_two = RealAlgebraic::roots_of(&over_q("x^2 - 2")).pop().unwrap();
        let cube_root_of_unity = Algebraic::roots_of(&over_q("x^2 + x + 1")).pop().unwrap();
        vec![
            rational(0, 1),
            rational(1, 1),
            Algebraic::i(),
            rational(-7, 3) + Algebraic::i(),
            Algebraic::from(root_two.clone()),
            Algebraic::new(RealAlgebraic::one(), root_two),
            cube_root_of_unity,
        ]
    }

    #[test]
    fn the_imaginary_unit_squares_to_minus_one() {
        assert_eq!(Algebraic::i() * Algebraic::i(), rational(-1, 1));
        assert_eq!(
            Algebraic::roots_of(&over_q("x^2 + 1")),
            [-Algebraic::i(), Algebraic::i()]
        );
    }

    #[test]
    fn a_polynomial_has_as_many_roots_as_the_degree_of_its_square_free_part() {
        for (src, count) in [
            ("x^2 + 1", 2),
            ("x^3 - 2", 3),
            ("x^4 + 1", 4),
            ("(x^2 + x + 1)^2 * (x - 3)", 3),
            ("x^4 - 2", 4),
            ("x^4 + x + 1", 4),
            ("5", 0),
        ] {
            assert_eq!(Algebraic::roots_of(&over_q(src)).len(), count, "{src}");
        }
    }

    #[test]
    fn every_root_is_sent_to_zero() {
        for src in [
            "x^2 + 1",
            "x^2 + x + 1",
            "x^4 + 1",
            "x^4 + 4",
            "x^2 - 2*x + 3",
        ] {
            let f = over_q(src);
            for root in Algebraic::roots_of(&f) {
                assert_eq!(value(&f, &root), Algebraic::zero(), "{src}: {root:?}");
            }
        }
    }

    #[test]
    fn the_nonreal_roots_come_in_conjugate_pairs() {
        let roots = Algebraic::roots_of(&over_q("x^3 - 2"));
        assert_eq!(roots.iter().filter(|z| z.is_real()).count(), 1);
        for root in &roots {
            assert!(roots.contains(&root.clone().conjugate()));
        }
    }

    #[test]
    fn the_field_laws_hold_on_samples() {
        let samples = samples();
        for a in &samples {
            assert_eq!(C::add(a.clone(), C::negate(a.clone())), C::zero());
            if *a != C::zero() {
                assert_eq!(C::multiply(a.clone(), C::invert(a.clone())), C::one());
            }
            for b in &samples {
                assert_eq!(a.clone() + b.clone(), b.clone() + a.clone());
                assert_eq!(a.clone() * b.clone(), b.clone() * a.clone());
                for c in &samples[2..5] {
                    assert_eq!(
                        (a.clone() * b.clone()) * c.clone(),
                        a.clone() * (b.clone() * c.clone())
                    );
                    assert_eq!(
                        c.clone() * (a.clone() + b.clone()),
                        c.clone() * a.clone() + c.clone() * b.clone()
                    );
                }
            }
        }
    }

    #[test]
    fn conjugation_is_a_field_automorphism() {
        let samples = samples();
        for a in &samples {
            for b in &samples[2..] {
                assert_eq!(
                    (a.clone() + b.clone()).conjugate(),
                    a.clone().conjugate() + b.clone().conjugate()
                );
                assert_eq!(
                    (a.clone() * b.clone()).conjugate(),
                    a.clone().conjugate() * b.clone().conjugate()
                );
            }
        }
    }

    #[test]
    fn the_norm_is_the_product_with_the_conjugate() {
        for a in samples() {
            assert_eq!(Algebraic::from(a.norm()), a.clone() * a.conjugate());
        }
    }

    #[test]
    #[should_panic(expected = "zero has no reciprocal")]
    fn zero_has_no_reciprocal() {
        rational(0, 1).reciprocal();
    }

    #[test]
    fn a_root_of_multiplicity_m_annihilates_exactly_the_first_m_derivatives() {
        for src in [
            "x^2 * (x^2 - 2)^3",
            "(x^3 - 2)^2 * (x - 1)",
            "(x^2 + 1)^2 * (x^2 + x + 1)",
        ] {
            let f = over_q(src);
            let roots = Algebraic::roots_with_multiplicities_of(&f);
            let total: usize = roots.iter().map(|(_, m)| m).sum();
            assert_eq!(Some(total), f.degree(), "{src}");
            for (root, multiplicity) in &roots {
                let mut derived = f.clone();
                for _ in 0..*multiplicity {
                    assert_eq!(value(&derived, root), Algebraic::zero(), "{src}");
                    derived = derived.derive();
                }
                assert_ne!(value(&derived, root), Algebraic::zero(), "{src}");
            }
        }
    }

    #[test]
    fn algebraic_numbers_print_with_the_imaginary_unit() {
        let printed = |src: &str| {
            Algebraic::roots_of(&over_q(src))
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
        };
        assert_eq!(printed("x^2 - 2"), ["-sqrt(2)", "sqrt(2)"]);
        assert_eq!(printed("x^2 + 1"), ["-i", "i"]);
        assert_eq!(printed("4 x^2 + 1"), ["-1/2*i", "1/2*i"]);
        assert_eq!(printed("x^2 + 2"), ["-sqrt(2)*i", "sqrt(2)*i"]);
        assert_eq!(
            printed("x^2 + x + 1"),
            ["-1/2 - 1/2*sqrt(3)*i", "-1/2 + 1/2*sqrt(3)*i"]
        );
        assert_eq!(printed("x^2 - 2 x + 2"), ["1 - i", "1 + i"]);
        assert_eq!(
            printed("x^4 - 2 x^2 + 9"),
            ["-sqrt(2) - i", "-sqrt(2) + i", "sqrt(2) - i", "sqrt(2) + i"]
        );
        assert_eq!(
            printed("x^3 - 2")[0],
            "RootOf(x^3 + 1/4, 0) - RootOf(x^6 - 27/16, 1)*i"
        );
    }

    fn read(src: &str) -> Algebraic {
        src.parse().unwrap()
    }

    #[test]
    fn a_printed_number_is_read_back_as_the_same_number() {
        let numbers = samples().into_iter().chain(Algebraic::roots_of(&over_q(
            "(x^3 - 2) * (x^4 + 1) * (x^4 - 2 x^2 + 9) * (4 x^2 + 1) * (x^2 + 2)",
        )));
        for z in numbers {
            assert_eq!(read(&z.to_string()), z, "{z}");
            assert_eq!(Algebraic::from_ast(z.to_ast()), Ok(z));
        }
    }

    #[test]
    fn a_real_number_is_read_as_its_image_in_the_algebraic_numbers() {
        for src in [
            "-3/4",
            "1/2 + 1/2*sqrt(5)",
            "RootOf(x^3 - 2, 0)",
            "sqrt(2)^3 - 1/sqrt(3)",
        ] {
            let real: RealAlgebraic = src.parse().unwrap();
            assert_eq!(read(src), Algebraic::from(real), "{src}");
        }
    }

    #[test]
    fn arithmetic_with_the_imaginary_unit_is_read_by_the_field_operations() {
        for (src, number) in [
            ("i^2", rational(-1, 1)),
            ("i^-3", Algebraic::i()),
            ("1/i", -Algebraic::i()),
            ("2i", rational(2, 1) * Algebraic::i()),
            ("(1 + i)^2", rational(2, 1) * Algebraic::i()),
            ("(1 + i)/(1 - i)", Algebraic::i()),
            ("3 - -2*i", rational(3, 1) + rational(2, 1) * Algebraic::i()),
        ] {
            assert_eq!(read(src), number, "{src}");
        }
    }

    #[test]
    fn a_square_root_is_read_as_the_principal_root() {
        assert_eq!(read("sqrt(-1)"), Algebraic::i());
        assert_eq!(read("sqrt(-4)"), rational(2, 1) * Algebraic::i());
        assert_eq!(read("sqrt(2*i)"), rational(1, 1) + Algebraic::i());
        assert_eq!(read("sqrt(-2*i)"), rational(1, 1) + -Algebraic::i());
    }

    #[test]
    fn notation_for_no_algebraic_number_is_rejected() {
        for (src, message) in [
            ("j", "unknown constant `j`"),
            ("exp(i)", "unknown function `exp`"),
            ("1/(i^2 + 1)", "division by zero"),
            ("sqrt()", "`sqrt` takes one argument"),
            (
                "RootOf(x^2 + 1, 0)",
                "`x^2 + 1` has no real root of index 0",
            ),
        ] {
            let error: ParseError = src.parse::<Algebraic>().unwrap_err().downcast().unwrap();
            assert_eq!(error, ParseError::new(message), "{src}");
        }
    }

    #[test]
    fn the_principal_square_root_squares_back_to_the_number() {
        let numbers = [
            rational(0, 1),
            rational(4, 1),
            rational(-1, 1),
            rational(-2, 1),
        ]
        .into_iter()
        .chain([Algebraic::i(), Algebraic::i().negative()])
        .chain(Algebraic::roots_of(&over_q("x^2 - 2 x + 5")))
        .chain(Algebraic::roots_of(&over_q("x^2 + x + 1")));
        for z in numbers {
            let root = z.square_root();
            assert!(root.real().sign().is_ge(), "{z}");
            assert_eq!(root.clone() * root, z, "{z}");
        }
    }

    #[test]
    fn the_square_root_of_minus_one_is_i() {
        assert_eq!(rational(-1, 1).square_root(), Algebraic::i());
    }

    #[test]
    fn zero_has_no_checked_reciprocal() {
        assert_eq!(Algebraic::zero().checked_reciprocal(), None);
        let two = rational(2, 1);
        assert_eq!(two.clone().checked_reciprocal(), Some(two.reciprocal()));
    }
}
