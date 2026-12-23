use std::fmt;
use std::marker::PhantomData;
use std::str::FromStr;

use eqn_core::map::Map;
use eqn_core::op::BinaryOperator;
use eqn_core::quotient::{Congruence, Equivalence, NormalForm, Quotient};
use eqn_core::set::Set;
use eqn_parser::{Ast, Grammar, Role, ToAst};

use crate::ring::RingElem;
use crate::ring::domain::{GcdDomain, IntegralDomain};

// ================================================================================
// Fractions
// ================================================================================

/// The set of fractions `n / d` over an integral domain `R`: pairs of a
/// numerator and a nonzero denominator, equal only when both components are.
/// [`Frac<R>`] identifies the fractions with the same ratio.
#[derive_where::derive_where(Clone, Debug, Eq, Hash, PartialEq; RingElem<R>)]
pub struct Fraction<R: IntegralDomain> {
    numerator: RingElem<R>,
    denominator: RingElem<R>,
}

impl<R: IntegralDomain> Fraction<R> {
    /// `numerator / denominator`.
    ///
    /// # Panics
    ///
    /// Panics if `denominator` is zero. [`Self::checked_new`] returns `None`
    /// instead.
    pub fn new(numerator: RingElem<R>, denominator: RingElem<R>) -> Self {
        Self::checked_new(numerator, denominator).expect("denominator is zero")
    }

    /// `numerator / denominator`, or `None` if `denominator` is zero.
    pub fn checked_new(numerator: RingElem<R>, denominator: RingElem<R>) -> Option<Self> {
        (denominator != R::zero()).then_some(Self {
            numerator,
            denominator,
        })
    }

    /// `element / 1`.
    pub fn integral(element: RingElem<R>) -> Self {
        Self::new(element, R::one())
    }

    /// The numerator.
    pub const fn numerator(&self) -> &RingElem<R> {
        &self.numerator
    }

    /// The denominator.
    pub const fn denominator(&self) -> &RingElem<R> {
        &self.denominator
    }

    /// `0 / 1`.
    pub fn zero() -> Self {
        Self::integral(R::zero())
    }

    /// `1 / 1`.
    pub fn one() -> Self {
        Self::integral(R::one())
    }

    /// `a / b + c / d = (a d + c b) / (b d)`.
    pub fn sum(self, other: Self) -> Self {
        Self::new(
            R::add(
                R::multiply(self.numerator, other.denominator.clone()),
                R::multiply(other.numerator, self.denominator.clone()),
            ),
            R::multiply(self.denominator, other.denominator),
        )
    }

    /// `(a / b)(c / d) = (a c) / (b d)`.
    pub fn product(self, other: Self) -> Self {
        Self::new(
            R::multiply(self.numerator, other.numerator),
            R::multiply(self.denominator, other.denominator),
        )
    }

    /// `-(a / b) = (-a) / b`.
    pub fn negative(self) -> Self {
        Self::new(R::negate(self.numerator), self.denominator)
    }

    /// `(a / b)^{-1} = b / a`.
    ///
    /// # Panics
    ///
    /// Panics if `a` is zero.
    pub fn reciprocal(self) -> Self {
        Self::new(self.denominator, self.numerator)
    }
}

impl<R: IntegralDomain> Set for Fraction<R> {}

/// Why a string is not a [`Fraction`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParseFractionError<E> {
    /// The numerator or denominator is not an element of the domain.
    Element(E),
    /// The denominator is zero.
    ZeroDenominator,
}

impl<E: fmt::Display> fmt::Display for ParseFractionError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Element(e) => e.fmt(f),
            Self::ZeroDenominator => f.write_str("denominator is zero"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> std::error::Error for ParseFractionError<E> {}

impl<R> Fraction<R>
where
    R: IntegralDomain,
    RingElem<R>: fmt::Display,
{
    /// `element` as an operand of `/`, in parentheses when it is written
    /// with an operator outside parentheses that `/` would capture: a
    /// sum, a difference or a quotient, and for the `divisor` also a
    /// product or a leading minus sign.
    fn operand(element: &RingElem<R>, divisor: bool) -> String {
        let text = element.to_string();
        let mut depth = 0usize;
        let loose = text.chars().enumerate().any(|(index, c)| {
            match c {
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                _ => {}
            }
            let sign = matches!(c, ' ' | '+' | '-') && (divisor || index > 0);
            depth == 0 && (sign || c == '/' || (divisor && c == '*'))
        });
        match loose {
            true => format!("({text})"),
            false => text,
        }
    }
}

/// `n/d`, or `n` when the denominator is one: the syntax [`FromStr`]
/// reads. A numerator or a denominator that is written with operators
/// is in parentheses: `(x + 1)/x^2` and `x/(2*x + 1)`.
impl<R> fmt::Display for Fraction<R>
where
    R: IntegralDomain,
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator == R::one() {
            self.numerator.fmt(f)
        } else {
            let numerator = Self::operand(&self.numerator, false);
            let denominator = Self::operand(&self.denominator, true);
            write!(f, "{numerator}/{denominator}")
        }
    }
}

/// The literal `n/d`, or `n` when the denominator is one, with a leading
/// minus sign as negation.
impl<R> ToAst for Fraction<R>
where
    R: IntegralDomain,
    RingElem<R>: fmt::Display,
{
    fn notation() -> anyhow::Result<Grammar> {
        Grammar::new().prefix("-", 3)?.role("-", Role::Difference)
    }

    fn to_ast(&self) -> Ast {
        Ast::literal_of(self, "-")
    }
}

/// Reads an element (`-3`) or a quotient of two (`3/4`).
impl<R> FromStr for Fraction<R>
where
    R: IntegralDomain,
    RingElem<R>: FromStr,
{
    type Err = ParseFractionError<<RingElem<R> as FromStr>::Err>;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let element = |s: &str| s.parse().map_err(ParseFractionError::Element);
        let (numerator, denominator) = match s.split_once('/') {
            Some((n, d)) => (element(n)?, element(d)?),
            None => (element(s)?, R::one()),
        };
        if denominator == R::zero() {
            return Err(ParseFractionError::ZeroDenominator);
        }
        Ok(Self::new(numerator, denominator))
    }
}

/// Addition of fractions, `a / b + c / d = (a d + c b) / (b d)`, before
/// equal ratios are identified.
#[derive(BinaryOperator)]
#[operator(domain = Fraction<R>, symbol = R::ADD_SYMBOL, apply = Fraction::sum, identity = Fraction::zero(), associative, commutative)]
pub struct FractionAdd<R: IntegralDomain>(PhantomData<R>);

/// Multiplication of fractions, `(a / b)(c / d) = (a c) / (b d)`, before
/// equal ratios are identified.
#[derive(BinaryOperator)]
#[operator(domain = Fraction<R>, symbol = R::MUL_SYMBOL, apply = Fraction::product, identity = Fraction::one(), associative, commutative)]
pub struct FractionMul<R: IntegralDomain>(PhantomData<R>);

// ================================================================================
// The field of fractions
// ================================================================================

/// Equality of ratios: `a / b` and `c / d` are related when `a d = c b`.
/// It is an equivalence because `R` has no zero divisors.
pub struct CrossMultiplication<R: IntegralDomain>(PhantomData<R>);

impl<R: IntegralDomain> Equivalence<Fraction<R>> for CrossMultiplication<R> {
    fn equivalent(a: &Fraction<R>, b: &Fraction<R>) -> bool {
        R::multiply(a.numerator.clone(), b.denominator.clone())
            == R::multiply(b.numerator.clone(), a.denominator.clone())
    }
}

/// Lowest terms over a GCD domain: numerator and denominator divided by their
/// gcd, then scaled by one unit so that the denominator is normalized. Two
/// fractions have the same lowest terms exactly when they are related by
/// [`CrossMultiplication`].
pub struct LowestTerms<R: GcdDomain>(PhantomData<R>);

impl<R: GcdDomain> NormalForm<Fraction<R>> for LowestTerms<R> {
    fn reduce(fraction: Fraction<R>) -> Fraction<R> {
        let Fraction {
            numerator,
            denominator,
        } = fraction;
        let divisor = R::gcd(numerator.clone(), denominator.clone());
        let numerator = R::divide_exactly(numerator, &divisor);
        let denominator = R::divide_exactly(denominator, &divisor);
        let unit = R::normal_unit(&denominator);
        if unit == R::one() {
            return Fraction::new(numerator, denominator);
        }
        Fraction::new(
            R::multiply(unit.clone(), numerator),
            R::multiply(unit, denominator),
        )
    }
}

impl<R: GcdDomain> Congruence<FractionAdd<R>> for LowestTerms<R> {}
impl<R: GcdDomain> Congruence<FractionMul<R>> for LowestTerms<R> {}

/// The field of fractions `\mathrm{Frac}(R)` of a GCD domain `R`: fractions
/// over `R` modulo equality of ratios, each held in lowest terms.
pub type Frac<R> = Quotient<Fraction<R>, LowestTerms<R>>;

impl<R: GcdDomain> LowestTerms<R> {
    /// The sum of two classes.
    pub fn added(lhs: Frac<R>, rhs: Frac<R>) -> Frac<R> {
        Quotient::new(lhs.into_representative().sum(rhs.into_representative()))
    }

    /// The product of two classes.
    pub fn multiplied(lhs: Frac<R>, rhs: Frac<R>) -> Frac<R> {
        Quotient::new(lhs.into_representative().product(rhs.into_representative()))
    }

    /// The additive inverse of a class.
    pub fn negated(class: Frac<R>) -> Frac<R> {
        Quotient::new(class.into_representative().negative())
    }

    /// The multiplicative inverse of a nonzero class.
    ///
    /// # Panics
    ///
    /// Panics if `class` is zero.
    pub fn inverted(class: Frac<R>) -> Frac<R> {
        Quotient::new(class.into_representative().reciprocal())
    }

    /// The class of `0 / 1`.
    pub fn zero() -> Frac<R> {
        Quotient::new(Fraction::zero())
    }

    /// The class of `1 / 1`.
    pub fn one() -> Frac<R> {
        Quotient::new(Fraction::one())
    }
}

/// Addition of fractions in lowest terms.
#[derive(BinaryOperator)]
#[operator(
    domain = Frac<R>,
    symbol = R::ADD_SYMBOL,
    apply = LowestTerms::added,
    identity = LowestTerms::zero(),
    inverse = LowestTerms::negated,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative,
)]
pub struct FracAdd<R: GcdDomain>(PhantomData<R>);

/// Multiplication of fractions. Its inverse is defined on nonzero elements
/// only, as for every field.
#[derive(BinaryOperator)]
#[operator(
    domain = Frac<R>,
    symbol = R::MUL_SYMBOL,
    apply = LowestTerms::multiplied,
    identity = LowestTerms::one(),
    inverse = LowestTerms::inverted,
    inverse_symbol = "/",
    associative,
    commutative,
)]
pub struct FracMul<R: GcdDomain>(PhantomData<R>);

/// The field of fractions of `R`: the tuple of its operations.
pub type FractionField<R> = (FracAdd<R>, FracMul<R>);

/// The inclusion `R \hookrightarrow \mathrm{Frac}(R)`, `a \mapsto a / 1`.
#[derive_where::derive_where(Clone, Copy, Debug, Default)]
pub struct Inclusion<R: GcdDomain>(PhantomData<R>);

impl<R: GcdDomain> Map<RingElem<R>, Frac<R>> for Inclusion<R> {
    fn map(&self, element: RingElem<R>) -> Frac<R> {
        Quotient::new(Fraction::integral(element))
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{Q, ZAdd, ZMul};
    use crate::ring::SemiRing;

    type Integers = (ZAdd, ZMul);
    type Rationals = FractionField<Integers>;

    fn fraction(numerator: i64, denominator: i64) -> Fraction<Integers> {
        Fraction::new(Z::from(numerator), Z::from(denominator))
    }

    fn rational(numerator: i64, denominator: i64) -> Q {
        Quotient::new(fraction(numerator, denominator))
    }

    /// Fractions with small numerators and denominators of both signs, most
    /// of them not in lowest terms.
    fn fractions() -> Vec<Fraction<Integers>> {
        (-4..=4)
            .flat_map(|n| [-6, -2, 1, 3, 4].map(|d| fraction(n, d)))
            .collect()
    }

    #[test]
    fn a_rational_renders_as_a_signed_fraction() {
        assert_eq!(rational(6, -4).latex().to_string(), "-\\frac{3}{2}");
        assert_eq!(rational(1, 3).latex().to_string(), "\\frac{1}{3}");
        assert_eq!(rational(-4, 2).latex().to_string(), "-2");
    }

    #[test]
    fn a_rational_prints_in_lowest_terms_and_reads_back() {
        assert_eq!(rational(6, -4).to_string(), "-3/2");
        assert_eq!(rational(4, 2).to_string(), "2");
        for fraction in fractions() {
            let class = Quotient::<_, LowestTerms<Integers>>::new(fraction);
            assert_eq!(class.to_string().parse::<Q>().unwrap(), class);
        }
    }

    #[test]
    fn rationals_parse_integers_and_fractions() {
        assert_eq!("3".parse::<Q>().unwrap(), rational(3, 1));
        assert_eq!("-3".parse::<Q>().unwrap(), rational(-3, 1));
        assert_eq!("6/4".parse::<Q>().unwrap(), rational(3, 2));
        assert_eq!(
            "1/0".parse::<Fraction<Integers>>().unwrap_err(),
            ParseFractionError::ZeroDenominator
        );
        assert!("1.5".parse::<Q>().is_err());
    }

    #[test]
    fn rationals_are_held_in_lowest_terms_with_a_positive_denominator() {
        assert_eq!(rational(6, 4).representative(), &fraction(3, 2));
        assert_eq!(rational(1, -2).representative(), &fraction(-1, 2));
        assert_eq!(rational(0, -7).representative(), &fraction(0, 1));
    }

    #[test]
    fn lowest_terms_agree_with_cross_multiplication() {
        for a in fractions() {
            for b in fractions() {
                assert_eq!(
                    LowestTerms::reduce(a.clone()) == LowestTerms::reduce(b.clone()),
                    CrossMultiplication::equivalent(&a, &b)
                );
            }
        }
    }

    #[test]
    fn lowest_terms_are_idempotent() {
        for a in fractions() {
            let reduced = LowestTerms::<Integers>::reduce(a);
            assert_eq!(LowestTerms::reduce(reduced.clone()), reduced);
        }
    }

    #[test]
    fn lowest_terms_are_a_congruence_for_both_fraction_operations() {
        for a in fractions() {
            for b in fractions() {
                let (a_reduced, b_reduced) = (
                    LowestTerms::reduce(a.clone()),
                    LowestTerms::reduce(b.clone()),
                );

                assert_eq!(
                    LowestTerms::reduce(FractionAdd::apply(a.clone(), b.clone())),
                    LowestTerms::reduce(FractionAdd::apply(a_reduced.clone(), b_reduced.clone()))
                );
                assert_eq!(
                    LowestTerms::reduce(FractionMul::apply(a.clone(), b.clone())),
                    LowestTerms::reduce(FractionMul::apply(a_reduced, b_reduced))
                );
            }
        }
    }

    #[test]
    fn rational_operations_do_not_depend_on_representatives() {
        assert_eq!(
            Rationals::add(rational(1, 2), rational(1, 3)),
            Rationals::add(
                Quotient::new(fraction(-3, -6)),
                Quotient::new(fraction(2, 6))
            )
        );
        assert_eq!(
            Rationals::multiply(rational(2, 3), rational(3, 4)),
            Rationals::multiply(
                Quotient::new(fraction(4, 6)),
                Quotient::new(fraction(-6, -8))
            )
        );
    }

    #[test]
    fn rationals_add_where_machine_integers_would_overflow() {
        let half_of = |power: u32| Q::new(Fraction::new(Z::from(1), Z::from(2).pow(power)));

        assert_eq!(Rationals::add(half_of(100), half_of(100)), half_of(99));
        assert_eq!(
            Rationals::add(
                half_of(100),
                Q::new(Fraction::new(Z::from(1), Z::from(3).pow(100)))
            ),
            Q::new(Fraction::new(
                Z::from(3).pow(100) + Z::from(2).pow(100),
                Z::from(2).pow(100) * Z::from(3).pow(100)
            ))
        );
    }

    #[test]
    fn the_inclusion_of_the_integers_preserves_addition_and_multiplication() {
        let inclusion = Inclusion::<Integers>::default();
        for (a, b) in [(0, -7), (3, 5), (-12, 12)] {
            let (a, b) = (Z::from(a), Z::from(b));
            assert_eq!(
                inclusion.map(a.clone() + b.clone()),
                Rationals::add(inclusion.map(a.clone()), inclusion.map(b.clone()))
            );
            assert_eq!(
                inclusion.map(a.clone() * b.clone()),
                Rationals::multiply(inclusion.map(a), inclusion.map(b))
            );
        }
    }

    #[test]
    fn a_fraction_with_zero_denominator_is_not_checked_new() {
        assert_eq!(
            Fraction::<Integers>::checked_new(Z::from(3), Z::from(0)),
            None
        );
        assert_eq!(
            Fraction::<Integers>::checked_new(Z::from(3), Z::from(-2)),
            Some(fraction(3, -2))
        );
    }
}
