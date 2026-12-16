//! Factorization in `F[x_1, ..., x_n]`. Repeated factors are separated by
//! gcds with partial derivatives. A square-free polynomial in two symbols is
//! factored at a point `y = a`, the factors are Hensel lifted in powers of
//! `y - a`, and the lifted factors are recombined by trial division. One in
//! more symbols is factored by Wang's EEZ algorithm. Where neither applies,
//! because no point of `F` is good or the factorization at the point splits
//! further than the polynomial, the other symbols are compressed into one by
//! a Kronecker substitution and the factors of the image are recombined.

use std::num::NonZeroUsize;

use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Fraction, FractionField};
use eqn_algebra::number::{ZAdd, ZMul};
use eqn_algebra::ring::differential::DifferentialRing;
use eqn_algebra::ring::domain::{
    Factorization, GcdDomain, IntegralDomain, UniqueFactorizationDomain,
};
use eqn_algebra::ring::{CommutativeRing, RingElem};
use eqn_core::quotient::Quotient;
use eqn_core::set::{Set, Z};
use eqn_core::symbol::Symbol;
use num_integer::Integer;

use super::FactorableField;
use super::rational::Combinations;
use crate::univariate::{Univariate, UnivariateRing};
use crate::{Monomial, Polynomial, PolynomialRing};

mod eez;

type Integers = (ZAdd, ZMul);
type Rationals = FractionField<Integers>;

/// `F[x_1, ..., x_n]` over a field with a splitting algorithm factors into
/// its leading coefficient in the lexicographic order and powers of
/// irreducibles whose leading coefficient is `1`.
impl<F: FactorableField> UniqueFactorizationDomain for PolynomialRing<F> {
    fn factor(a: Polynomial<F>) -> Factorization<Self> {
        assert!(a != Polynomial::zero(), "zero has no factorization");
        let unit = Polynomial::constant(a.leading_coefficient().clone());
        let factors = Self::normalize(a).irreducible_factors();
        Factorization { unit, factors }
    }
}

/// `\mathbb{Z}[x_1, ..., x_n]` factors into a sign, the primes of its
/// content, and the primitive associates of its irreducible factors over
/// `\mathbb{Q}` (Gauss's lemma).
impl UniqueFactorizationDomain for PolynomialRing<Integers> {
    fn factor(a: Polynomial<Integers>) -> Factorization<Self> {
        assert!(a != Polynomial::zero(), "zero has no factorization");
        let unit = Self::divide_exactly(Polynomial::one(), &Self::normal_unit(&a));
        let content = a.content();
        let rational = a.map_coefficients(|c| Quotient::new(Fraction::integral(c / &content)));

        let primes = Integers::factor(content)
            .factors
            .into_iter()
            .map(|(p, e)| (Polynomial::constant(p), e));
        let irreducibles = PolynomialRing::<Rationals>::factor(rational)
            .factors
            .into_iter()
            .map(|(p, e)| (Polynomial::primitive_associate(p), e));
        Factorization {
            unit,
            factors: primes.chain(irreducibles).collect(),
        }
    }
}

impl<D: Set> Monomial<D> {
    /// The same monomial on the symbols of the same names over `E`.
    fn recast<E: Set>(self) -> Monomial<E> {
        Monomial(
            self.0
                .into_iter()
                .map(|(s, e)| (Symbol::new(s.name()), e))
                .collect(),
        )
    }

    /// The quotient `self / divisor`, when `divisor` divides `self`.
    pub(crate) fn checked_div(&self, divisor: &Self) -> Option<Self> {
        let mut quotient = self.0.clone();
        for (s, e) in &divisor.0 {
            let exponent = quotient.remove(s)?.get().checked_sub(e.get())?;
            if let Some(exponent) = NonZeroUsize::new(exponent) {
                quotient.insert(s.clone(), exponent);
            }
        }
        Some(Self(quotient))
    }
}

impl<R: CommutativeRing> Polynomial<R> {
    /// The image under a coefficientwise map `f: R \to S`, on the symbols of
    /// the same names; a ring map when `f` is one.
    pub fn map_coefficients<S: CommutativeRing>(
        self,
        mut f: impl FnMut(RingElem<R>) -> RingElem<S>,
    ) -> Polynomial<S> {
        self.into_terms()
            .map(|(monomial, c)| (monomial.recast(), f(c)))
            .collect()
    }

    /// The leading term in the lexicographic order, or `None` for zero.
    fn leading_term(&self) -> Option<(Monomial<R::Domain>, RingElem<R>)> {
        self.clone()
            .into_terms()
            .filter(|(_, c)| *c != R::zero())
            .max_by(|(m, _), (n, _)| m.lex_cmp(n))
    }
}

impl Polynomial<Integers> {
    /// The gcd of the coefficients.
    fn content(&self) -> Z {
        self.clone()
            .into_terms()
            .fold(Z::ZERO, |gcd, (_, c)| Integers::gcd(gcd, c))
    }

    /// The primitive polynomial over `\mathbb{Z}` with positive leading
    /// coefficient that is a rational multiple of `f`.
    fn primitive_associate(f: Polynomial<Rationals>) -> Self {
        let denominators = f.clone().into_terms().fold(Z::from(1), |lcm, (_, c)| {
            lcm.lcm(c.representative().denominator())
        });
        let cleared = f.map_coefficients::<Integers>(|c| {
            let c = c.into_representative();
            c.numerator() * (&denominators / c.denominator())
        });
        let content = cleared.content();
        PolynomialRing::normalize(cleared.map_coefficients(|c| c / &content))
    }
}

impl<F: Field> Polynomial<F> {
    /// The quotient by `divisor`, when `divisor` divides `self`: the single
    /// polynomial `divisor` is a Groebner basis of the ideal it generates,
    /// so division by it leaves no remainder exactly when it divides.
    pub(crate) fn checked_div(&self, divisor: &Self) -> Option<Self> {
        let (lead, lead_coefficient) = divisor.leading_term()?;
        let inverse = F::invert(lead_coefficient);
        let mut quotient = Self::zero();
        let mut remainder = self.clone();
        while let Some((monomial, c)) = remainder.leading_term() {
            let term: Self = [(
                monomial.checked_div(&lead)?,
                F::multiply(c, inverse.clone()),
            )]
            .into_iter()
            .collect();
            remainder = remainder + -(term.clone() * divisor.clone());
            quotient = quotient + term;
        }
        Some(quotient)
    }

    /// The image under the ring map that fixes every other symbol and sends
    /// `s_i \mapsto t^{w_i}`, with weights `w_i = \prod_{j > i} b_j` for
    /// the radices `b_i`: injective on monomials whose exponent of each
    /// `s_i` is below `b_i`.
    fn compress(&self, symbols: &[(Symbol<F::Domain>, usize)], t: &Symbol<F::Domain>) -> Self {
        self.clone()
            .into_terms()
            .map(|(mut monomial, c)| {
                let weight = symbols.iter().fold(0usize, |acc, (s, radix)| {
                    let exponent = monomial.0.remove(s).map_or(0, NonZeroUsize::get);
                    acc.checked_mul(*radix)
                        .and_then(|acc| acc.checked_add(exponent))
                        .expect("Kronecker degree overflow")
                });
                if let Some(weight) = NonZeroUsize::new(weight) {
                    monomial.0.insert(t.clone(), weight);
                }
                (monomial, c)
            })
            .collect()
    }

    /// The inverse of [`Polynomial::compress`] on its image of the
    /// monomials it is injective on.
    fn decompress(&self, symbols: &[(Symbol<F::Domain>, usize)], t: &Symbol<F::Domain>) -> Self {
        self.clone()
            .into_terms()
            .map(|(mut monomial, c)| {
                let mut weight = monomial.0.remove(t).map_or(0, NonZeroUsize::get);
                for (s, radix) in symbols.iter().rev() {
                    if let Some(exponent) = NonZeroUsize::new(weight % radix) {
                        monomial.0.insert(s.clone(), exponent);
                    }
                    weight /= radix;
                }
                (monomial, c)
            })
            .collect()
    }

    /// The degree in `s`.
    fn degree_in(&self, s: &Symbol<F::Domain>) -> usize {
        self.terms.keys().map(|m| m.exponent(s)).max().unwrap_or(0)
    }

    /// The image under `s \mapsto value`.
    fn substitute(self, s: &Symbol<F::Domain>, value: Self) -> Self {
        self.in_symbol(s).eval(value)
    }
}

/// A polynomial in `x` and `y` as a polynomial in `y` with coefficients in
/// `F[x]`, read as a power series in `y` where truncated.
type Bivariate<F> = Univariate<UnivariateRing<F>>;

impl<F: Field> Univariate<F> {
    /// The inverse of a power series with nonzero constant term, modulo
    /// `y^{precision}`.
    fn series_inverse(&self, precision: usize) -> Self {
        let constant = F::invert(self.coefficients()[0].clone());
        let mut inverse: Vec<RingElem<F>> = Vec::with_capacity(precision);
        for j in 0..precision {
            let sum = (1..=j).fold(if j == 0 { F::one() } else { F::zero() }, |sum, i| {
                let c = self.coefficients().get(i).cloned().unwrap_or_else(F::zero);
                F::add(sum, F::negate(F::multiply(c, inverse[j - i].clone())))
            });
            inverse.push(F::multiply(constant.clone(), sum));
        }
        Self::new(inverse)
    }
}

impl<R: CommutativeRing> Univariate<R> {
    /// The terms of degree below `precision`.
    fn truncated(self, precision: usize) -> Self {
        let mut coefficients = self.into_coefficients();
        coefficients.truncate(precision);
        Self::new(coefficients)
    }
}

impl<F: Field> Bivariate<F> {
    /// `p` in `y` over `F[x]`, for `p` in no symbols but `x` and `y`.
    fn from_polynomial(p: Polynomial<F>, y: &Symbol<F::Domain>) -> Self {
        p.in_symbol(y)
            .map_coefficients(|c| Univariate::try_from(c).expect("a polynomial in x"))
    }

    fn into_polynomial(self, x: &Symbol<F::Domain>, y: &Symbol<F::Domain>) -> Polynomial<F> {
        let in_x = self.map_coefficients::<PolynomialRing<F>>(|c| {
            Polynomial::from_symbol(c.map_coefficients(Polynomial::constant), x)
        });
        Polynomial::from_symbol(in_x, y)
    }

    /// Monic `U_i` in `x` with `self \equiv \prod_i U_i` modulo
    /// `y^{precision}` and `U_i \equiv u_i` modulo `y`, for `self` monic in
    /// `x` and pairwise coprime monic `factors` whose product is `self`
    /// modulo `y`: linear Hensel lifting, one power of `y` at a time.
    fn hensel_lift(self, factors: &[Univariate<F>], precision: usize) -> Vec<Self> {
        if let [_] = factors {
            return vec![self];
        }
        let (left, right) = factors.split_at(factors.len() / 2);
        let product =
            |factors: &[Univariate<F>]| factors.iter().fold(Univariate::one(), |acc, f| &acc * f);
        let (u, w) = (product(left), product(right));
        let (_, s, t) = u.clone().extended_gcd(w.clone());

        let (mut lifted_u, mut lifted_w) = (Self::constant(u.clone()), Self::constant(w.clone()));
        for j in 1..precision {
            let error = (self.clone() - &lifted_u * &lifted_w).truncated(j + 1);
            let Some(e) = error.coefficients().get(j).cloned() else {
                continue;
            };
            let shift = |c: Univariate<F>| {
                let mut coefficients = vec![Univariate::zero(); j];
                coefficients.push(c);
                Self::new(coefficients)
            };
            lifted_u = lifted_u + shift(&t * &e % &u);
            lifted_w = lifted_w + shift(&s * &e % &w);
        }

        let mut lifted = lifted_u.hensel_lift(left, precision);
        lifted.extend(lifted_w.hensel_lift(right, precision));
        lifted
    }
}

impl<F: FactorableField> Polynomial<F> {
    /// The irreducible factors, with multiplicities, of a nonconstant
    /// polynomial whose lexicographic leading coefficient is `1`.
    ///
    /// Each round takes a symbol `s` with `\partial_s f \ne 0` and splits the
    /// square-free `f / \gcd(f, \partial_s f)`, whose factors all involve `s`
    /// separably, then divides them out of `f` as often as they divide. When
    /// every partial derivative vanishes, `f` is a `p`-th power.
    fn irreducible_factors(self) -> Vec<(Self, NonZeroUsize)> {
        let mut factors = Vec::new();
        let mut rest = self;
        while !rest.symbols().is_empty() {
            let derivative = rest.symbols().into_iter().find_map(|s| {
                let derivative = PolynomialRing::derive(rest.clone(), &s);
                (derivative != Self::zero()).then_some((s, derivative))
            });
            let Some((s, derivative)) = derivative else {
                let p = NonZeroUsize::new(usize::try_from(F::CHARACTERISTIC).expect("fits"))
                    .expect("derivatives vanish only in positive characteristic");
                let root = rest.frobenius_root();
                factors.extend(
                    root.irreducible_factors()
                        .into_iter()
                        .map(|(q, e)| (q, e.checked_mul(p).expect("multiplicity overflow"))),
                );
                break;
            };
            let gcd = PolynomialRing::gcd(rest.clone(), derivative);
            let radical = PolynomialRing::divide_exactly(rest.clone(), &gcd);
            for q in radical.split_square_free(&s) {
                let q = PolynomialRing::normalize(q);
                let mut multiplicity = 0;
                while let Some(quotient) = rest.checked_div(&q) {
                    rest = quotient;
                    multiplicity += 1;
                }
                factors.push((q, NonZeroUsize::new(multiplicity).expect("q divides f")));
            }
        }
        factors
    }

    /// The `g` with `g^p = self`, for `self` a polynomial in the `p`-th
    /// powers of its symbols over a perfect field of characteristic `p`.
    fn frobenius_root(self) -> Self {
        let p = usize::try_from(F::CHARACTERISTIC).expect("fits");
        self.into_terms()
            .map(|(monomial, c)| {
                let powers = monomial
                    .0
                    .into_iter()
                    .map(|(s, e)| (s, NonZeroUsize::new(e.get() / p).expect("a p-th power")))
                    .collect();
                (Monomial(powers), F::frobenius_preimage(c))
            })
            .collect()
    }

    /// The irreducible factors of a square-free polynomial all of whose
    /// irreducible factors involve `s` and have nonzero derivative in `s`.
    fn split_square_free(self, s: &Symbol<F::Domain>) -> Vec<Self> {
        let others: Vec<_> = self.symbols().into_iter().filter(|o| o != s).collect();
        match others.as_slice() {
            [] => {
                let univariate = self.in_symbol(s).map_coefficients::<F>(|c| c.constant);
                UnivariateRing::factor(univariate)
                    .factors
                    .into_iter()
                    .map(|(q, _)| Self::from_symbol(q.map_coefficients(Self::constant), s))
                    .collect()
            }
            [y] => self
                .clone()
                .hensel_split(s, y)
                .unwrap_or_else(|| self.compressed_split(&[s.clone(), y.clone()])),
            _ => self
                .eez_split(s, &others)
                .unwrap_or_else(|| self.compressed_split(&others)),
        }
    }

    /// The irreducible factors of a square-free polynomial, from those of
    /// its image with `symbols` compressed into one fresh symbol: a factor's
    /// image is a product of irreducible factors of the image, so subsets of
    /// them are tried by increasing size, and a subset whose preimage
    /// divides what remains gives an irreducible factor, since a proper
    /// factor of it would have come from a smaller subset.
    fn compressed_split(self, symbols: &[Symbol<F::Domain>]) -> Vec<Self> {
        let t = Symbol::new("#kronecker");
        let radices: Vec<_> = symbols
            .iter()
            .map(|s| (s.clone(), self.degree_in(s) + 1))
            .collect();
        let mut atoms: Vec<Self> = self
            .compress(&radices, &t)
            .irreducible_factors()
            .into_iter()
            .flat_map(|(atom, e)| std::iter::repeat_n(atom, e.get()))
            .collect();

        let mut factors = Vec::new();
        let mut rest = self;
        let mut size = 1;
        while 2 * size <= atoms.len() {
            let found = Combinations::new(atoms.len(), size).find_map(|subset| {
                let image = subset
                    .iter()
                    .fold(Self::one(), |acc, &i| acc * atoms[i].clone());
                let candidate = image.decompress(&radices, &t);
                let quotient = rest.checked_div(&candidate)?;
                Some((subset, candidate, quotient))
            });
            match found {
                Some((subset, candidate, quotient)) => {
                    for &i in subset.iter().rev() {
                        atoms.remove(i);
                    }
                    factors.push(candidate);
                    rest = quotient;
                }
                None => size += 1,
            }
        }
        factors.push(rest);
        factors
    }

    /// The irreducible factors of a square-free polynomial in `x` and `y`
    /// that is primitive and separable in `x`, by Hensel lifting the
    /// factorization at `y = a` to the precision that bounds the factors'
    /// degrees in `y`, then recombining the lifted factors by trial
    /// division. `None` when no tried `a` keeps the degree in `x` and the
    /// square-freeness.
    fn hensel_split(self, x: &Symbol<F::Domain>, y: &Symbol<F::Domain>) -> Option<Vec<Self>> {
        let degree = self.degree_in(x);
        let (a, image) = (0..64)
            .flat_map(|i| [F::from_usize(i), F::negate(F::from_usize(i))])
            .find_map(|a| {
                let image = self.clone().substitute(y, Self::constant(a.clone()));
                let image = Bivariate::from_polynomial(image, y).into_coefficients();
                let image = image.into_iter().next()?;
                let separable =
                    UnivariateRing::gcd(image.clone(), image.clone().derive()).degree() == Some(0);
                (image.degree() == Some(degree) && separable).then_some((a, image))
            })?;
        let images: Vec<_> = UnivariateRing::factor(image)
            .factors
            .into_iter()
            .map(|(u, _)| u)
            .collect();
        if images.len() == 1 {
            return Some(vec![self]);
        }

        let unshift = Self::from(y.clone()) + Self::constant(F::negate(a.clone()));
        let shifted = self.substitute(y, Self::from(y.clone()) + Self::constant(a));
        let leading = |p: &Self| -> Univariate<F> {
            let degree = p.degree_in(x);
            Bivariate::from_polynomial(p.clone(), y).map_coefficients(|c| {
                c.coefficients()
                    .get(degree)
                    .cloned()
                    .unwrap_or_else(F::zero)
            })
        };
        let precision = shifted.degree_in(y) + leading(&shifted).degree().unwrap_or(0) + 1;
        let monic = (&Bivariate::from_polynomial(shifted.clone(), y)
            * &leading(&shifted)
                .series_inverse(precision)
                .map_coefficients(Univariate::constant))
            .truncated(precision);
        let mut lifted = monic.hensel_lift(&images, precision);

        let mut factors = Vec::new();
        let mut rest = shifted;
        let mut size = 1;
        while 2 * size <= lifted.len() {
            let scale = leading(&rest).map_coefficients::<UnivariateRing<F>>(Univariate::constant);
            let found = Combinations::new(lifted.len(), size).find_map(|subset| {
                let product = subset.iter().fold(scale.clone(), |acc, &i| {
                    (&acc * &lifted[i]).truncated(precision)
                });
                let candidate = product.into_polynomial(x, y).in_symbol(x).primitive_part();
                let candidate = Self::from_symbol(candidate, x);
                let quotient = rest.checked_div(&candidate)?;
                Some((subset, candidate, quotient))
            });
            match found {
                Some((subset, candidate, quotient)) => {
                    for &i in subset.iter().rev() {
                        lifted.remove(i);
                    }
                    factors.push(candidate);
                    rest = quotient;
                }
                None => size += 1,
            }
        }
        factors.push(rest);
        Some(
            factors
                .into_iter()
                .map(|q| q.substitute(y, unshift.clone()))
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::ring::SemiRing;

    use super::*;

    /// Checks that `factor(f)` multiplies back to `f`, that each factor
    /// factors as itself, and that the factors with their multiplicities
    /// are `expected`, in any order.
    fn assert_factors<R>(f: &str, expected: &[(&str, usize)]) -> Factorization<PolynomialRing<R>>
    where
        R: CommutativeRing,
        PolynomialRing<R>: UniqueFactorizationDomain + SemiRing<Domain = Polynomial<R>>,
        RingElem<R>: eqn_parser::FromLiteral,
    {
        let parse = |src: &str| src.parse::<Polynomial<R>>().unwrap();
        let f = parse(f);
        let factorization = PolynomialRing::<R>::factor(f.clone());
        assert_eq!(
            factorization.factors.len(),
            expected.len(),
            "{factorization:?}"
        );
        for (factor, multiplicity) in expected {
            let factor = PolynomialRing::<R>::normalize(parse(factor));
            assert!(
                factorization
                    .factors
                    .iter()
                    .any(|(p, e)| *p == factor && e.get() == *multiplicity),
                "{factor:?}^{multiplicity} missing from {factorization:?}"
            );
        }
        for (p, _) in &factorization.factors {
            let again = PolynomialRing::<R>::factor(p.clone());
            assert_eq!(again.factors.len(), 1, "{p:?} split again into {again:?}");
        }
        assert_eq!(factorization.clone().product(), f);
        factorization
    }

    #[test]
    fn a_difference_of_squares_splits_over_q_and_f3() {
        assert_factors::<Rationals>("x^2 - y^2", &[("x - y", 1), ("x + y", 1)]);
        assert_factors::<PrimeField<3>>("x^2 - y^2", &[("x - y", 1), ("x + y", 1)]);
    }

    #[test]
    fn a_sum_of_squares_is_irreducible_over_q_but_splits_over_f5() {
        assert_factors::<Rationals>("x^2 + y^2", &[("x^2 + y^2", 1)]);
        assert_factors::<PrimeField<5>>("x^2 + y^2", &[("x + 2 y", 1), ("x - 2 y", 1)]);
    }

    #[test]
    fn a_sum_of_squares_over_f2_is_a_square() {
        assert_factors::<PrimeField<2>>("x^2 + y^2", &[("x + y", 2)]);
    }

    #[test]
    fn factors_in_three_symbols_keep_their_multiplicities() {
        assert_factors::<Rationals>(
            "(x + y + z) (x y z - 1) (x - z)^2",
            &[("x + y + z", 1), ("x y z - 1", 1), ("x - z", 2)],
        );
    }

    #[test]
    fn a_polynomial_in_one_symbol_factors_as_in_the_univariate_ring() {
        assert_factors::<Rationals>("y^4 - 1", &[("y - 1", 1), ("y + 1", 1), ("y^2 + 1", 1)]);
    }

    #[test]
    fn the_leading_coefficient_over_q_is_the_unit() {
        let factorization = assert_factors::<Rationals>("3 x y - 3", &[("x y - 1", 1)]);
        assert_eq!(factorization.unit, "3".parse().unwrap());
        assert!(assert_factors::<Rationals>("6", &[]).factors.is_empty());
    }

    #[test]
    fn integer_polynomials_factor_into_sign_content_primes_and_primitive_factors() {
        let factorization = assert_factors::<Integers>(
            "6 x^2 y - 6 y^3",
            &[("2", 1), ("3", 1), ("y", 1), ("x - y", 1), ("x + y", 1)],
        );
        assert_eq!(factorization.unit, Polynomial::one());
        let factorization = assert_factors::<Integers>(
            "-4 x^2 y^2 + 4",
            &[("2", 2), ("x y - 1", 1), ("x y + 1", 1)],
        );
        assert_eq!(factorization.unit, "-1".parse().unwrap());
        assert_factors::<Integers>(
            "(2 x - 3 y) (3 x^2 + y)",
            &[("2 x - 3 y", 1), ("3 x^2 + y", 1)],
        );
    }

    #[test]
    fn a_split_image_of_an_irreducible_is_not_mistaken_for_a_factorization() {
        assert_factors::<Rationals>("x^2 - y", &[("x^2 - y", 1)]);
        assert_factors::<Rationals>("x^4 - y^2 - 2 y - 2", &[("x^4 - y^2 - 2 y - 2", 1)]);
    }

    #[test]
    fn leading_coefficients_in_the_other_symbol_are_distributed_to_the_factors() {
        assert_factors::<Rationals>(
            "(y x^2 + 2) (3 y^2 x - x + y) (x - y^3)",
            &[("y x^2 + 2", 1), ("3 y^2 x - x + y", 1), ("x - y^3", 1)],
        );
    }

    #[test]
    fn over_f2_with_no_good_evaluation_point_the_compressed_image_is_split() {
        assert_factors::<PrimeField<2>>(
            "((y^2 + y) x + 1) (x + y)",
            &[("(y^2 + y) x + 1", 1), ("x + y", 1)],
        );
    }

    #[test]
    fn factors_in_three_symbols_over_f3_keep_their_multiplicities() {
        assert_factors::<PrimeField<3>>(
            "(x y + z) (x - y z)^3 (y + 1)^2",
            &[("x y + z", 1), ("x - y z", 3), ("y + 1", 2)],
        );
    }
}
