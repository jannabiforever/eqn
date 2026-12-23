//! Polynomial rings over GCD domains: contents, pseudo-division, the
//! subresultant algorithms for gcds and resultants in `R[x]`, and through
//! them the GCD domain `R[x_1, ..., x_n]` (Gauss's lemma).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

use eqn_algebra::ring::RingElem;
use eqn_algebra::ring::domain::{GcdDomain, IntegralDomain};
use eqn_core::set::Set;
use eqn_core::symbol::Symbol;

use crate::univariate::Univariate;
use crate::{Monomial, Polynomial, PolynomialRing};

// ================================================================================
// R[x] over a GCD domain
// ================================================================================

impl<R: GcdDomain> Univariate<R> {
    /// The content: the gcd of the coefficients, zero for zero.
    pub fn content(&self) -> RingElem<R> {
        self.coefficients()
            .iter()
            .fold(R::zero(), |gcd, c| R::gcd(gcd, c.clone()))
    }

    /// The primitive part: the polynomial divided by its content, scaled by
    /// the normal unit of its leading coefficient.
    pub fn primitive_part(self) -> Self {
        let content = self.content();
        if content == R::zero() {
            return self;
        }
        self.divide_coefficients(&content).normalized()
    }

    /// Every coefficient divided by `divisor`, which divides them all.
    ///
    /// # Panics
    ///
    /// May panic if `divisor` is zero or does not divide every coefficient.
    pub fn divide_coefficients(self, divisor: &RingElem<R>) -> Self {
        self.map_coefficients(|c| R::divide_exactly(c, divisor))
    }

    /// The pseudo-remainder `lc(b)^{deg a - deg b + 1} a \bmod b`, computed
    /// without dividing coefficients; `a` itself when `deg a < deg b`.
    ///
    /// # Panics
    ///
    /// Panics if `b` is zero.
    pub fn pseudo_remainder(self, b: &Self) -> Self {
        let n = b.degree().expect("pseudo-division by the zero polynomial");
        let leading = Self::constant(b.leading().expect("nonzero").clone());
        let Some(steps) = self.degree().and_then(|m| (m + 1).checked_sub(n)) else {
            return self;
        };
        let mut remainder = self;
        let mut taken = 0;
        while let Some(m) = remainder.degree().filter(|&m| m >= n) {
            let shift = Self::monomial(remainder.leading().expect("nonzero").clone(), m - n);
            remainder = &leading * &remainder - &shift * b;
            taken += 1;
        }
        (taken..steps).fold(remainder, |r, _| &leading * &r)
    }

    /// The gcd in `R[x]`, normalized by the normal unit of its leading
    /// coefficient, by the subresultant polynomial remainder sequence.
    ///
    /// See Cohen, A Course in Computational Algebraic Number Theory,
    /// Algorithm 3.3.1.
    pub fn subresultant_gcd(self, other: Self) -> Self {
        let (mut a, mut b) = match (self.degree(), other.degree()) {
            (None, _) => return other.normalized(),
            (_, None) => return self.normalized(),
            (Some(m), Some(n)) if m < n => (other, self),
            _ => (self, other),
        };
        let d = R::gcd(a.content(), b.content());
        a = a.primitive_part();
        b = b.primitive_part();
        let (mut g, mut h) = (R::one(), R::one());
        loop {
            let delta = a.degree().expect("nonzero") - b.degree().expect("nonzero");
            let r = a.pseudo_remainder(&b);
            match r.degree() {
                None => return (&Self::constant(d) * &b.primitive_part()).normalized(),
                Some(0) => return Self::constant(R::normalize(d)),
                Some(_) => {}
            }
            let divisor = R::multiply(g, Self::power(&h, delta));
            a = b;
            b = r.divide_coefficients(&divisor);
            g = a.leading().expect("nonzero").clone();
            h = Self::reduced_power(h, &g, delta);
        }
    }

    /// The resultant `\mathrm{res}(a, b) \in R`, the determinant of the
    /// Sylvester matrix; zero when either is zero.
    ///
    /// See Cohen, A Course in Computational Algebraic Number Theory,
    /// Algorithm 3.3.7.
    pub fn resultant(self, other: Self) -> RingElem<R> {
        let (Some(m), Some(n)) = (self.degree(), other.degree()) else {
            return R::zero();
        };
        let (ca, cb) = (self.content(), other.content());
        let t = R::multiply(Self::power(&ca, n), Self::power(&cb, m));
        let (mut a, mut b) = (
            self.divide_coefficients(&ca),
            other.divide_coefficients(&cb),
        );
        let mut negate = false;
        if m < n {
            (a, b) = (b, a);
            negate = m % 2 == 1 && n % 2 == 1;
        }
        let (mut g, mut h) = (R::one(), R::one());
        while let Some(n) = b.degree().filter(|&n| n > 0) {
            let m = a.degree().expect("nonzero");
            let delta = m - n;
            negate ^= m % 2 == 1 && n % 2 == 1;
            let r = a.pseudo_remainder(&b);
            let divisor = R::multiply(g, Self::power(&h, delta));
            a = b;
            b = r.divide_coefficients(&divisor);
            g = a.leading().expect("nonzero").clone();
            h = Self::reduced_power(h, &g, delta);
        }
        let Some(last) = b.leading().cloned() else {
            return R::zero();
        };
        let m = a.degree().expect("nonzero");
        let h = Self::reduced_power(h, &last, m);
        let result = R::multiply(t, h);
        if negate { R::negate(result) } else { result }
    }

    /// `h^{1 - e} g^e`, an element of `R` whenever it is asked.
    fn reduced_power(h: RingElem<R>, g: &RingElem<R>, e: usize) -> RingElem<R> {
        match e.checked_sub(1) {
            None => h,
            Some(e_minus_one) => {
                R::divide_exactly(Self::power(g, e), &Self::power(&h, e_minus_one))
            }
        }
    }

    fn power(a: &RingElem<R>, e: usize) -> RingElem<R> {
        (0..e).fold(R::one(), |acc, _| R::multiply(acc, a.clone()))
    }

    /// `c x^k`.
    fn monomial(c: RingElem<R>, k: usize) -> Self {
        let mut coefficients = vec![R::zero(); k];
        coefficients.push(c);
        Self::new(coefficients)
    }

    fn normalized(self) -> Self {
        let Some(leading) = self.leading() else {
            return self;
        };
        let unit = R::normal_unit(leading);
        self.map_coefficients(|c| R::multiply(unit.clone(), c))
    }

    /// The quotient by `b`, which divides `self`, by long division whose
    /// steps divide exactly by `lc(b)`.
    ///
    /// # Panics
    ///
    /// Panics if `b` is zero or does not divide `self`.
    pub fn divide_exactly(self, b: &Self) -> Self {
        let n = b.degree().expect("division by the zero polynomial");
        let leading = b.leading().expect("nonzero");
        let mut quotient = Self::zero();
        let mut remainder = self;
        while let Some(m) = remainder.degree() {
            let m = m.checked_sub(n).expect("the divisor divides the dividend");
            let term = Self::monomial(
                R::divide_exactly(remainder.leading().expect("nonzero").clone(), leading),
                m,
            );
            remainder = remainder - &term * b;
            quotient = quotient + term;
        }
        quotient
    }
}

// ================================================================================
// R[x_1, ..., x_n] over a GCD domain
// ================================================================================

impl<D: Set> Monomial<D> {
    /// The lexicographic order with the symbols compared in their own order,
    /// the least symbol most significant: a monomial order, so it is
    /// preserved by multiplication.
    pub fn lex_cmp(&self, other: &Self) -> Ordering {
        let symbols: BTreeSet<_> = self.0.keys().chain(other.0.keys()).collect();
        symbols
            .into_iter()
            .map(|s| self.exponent(s).cmp(&other.exponent(s)))
            .find(|ordering| ordering.is_ne())
            .unwrap_or(Ordering::Equal)
    }

    /// The exponent of `s`, zero when `s` does not occur.
    pub fn exponent(&self, s: &Symbol<D>) -> usize {
        self.0.get(s).map_or(0, |e| e.get())
    }
}

impl<R: IntegralDomain> Polynomial<R> {
    /// The symbols that occur.
    pub fn symbols(&self) -> BTreeSet<Symbol<R::Domain>> {
        self.terms
            .keys()
            .flat_map(|m| m.0.keys().cloned())
            .collect()
    }

    /// The coefficient of the leading monomial in [`Monomial::lex_cmp`].
    pub fn leading_coefficient(&self) -> &RingElem<R> {
        self.terms
            .iter()
            .max_by(|(m, _), (n, _)| m.lex_cmp(n))
            .map_or(&self.constant, |(_, c)| c)
    }

    /// The same polynomial in `R[\ldots][s]`: a polynomial in `s` whose
    /// coefficients are polynomials in the other symbols.
    pub fn in_symbol(self, s: &Symbol<R::Domain>) -> Univariate<PolynomialRing<R>> {
        let mut coefficients: BTreeMap<usize, Vec<_>> = BTreeMap::new();
        for (mut monomial, coefficient) in self.into_terms() {
            let exponent = monomial.0.remove(s).map_or(0, NonZeroUsize::get);
            coefficients
                .entry(exponent)
                .or_default()
                .push((monomial, coefficient));
        }
        let length = coefficients.keys().next_back().map_or(0, |&e| e + 1);
        let mut dense = vec![Self::zero(); length];
        for (exponent, terms) in coefficients {
            dense[exponent] = terms.into_iter().collect();
        }
        Univariate::new(dense)
    }

    /// The inverse of [`Polynomial::in_symbol`].
    pub fn from_symbol(univariate: Univariate<PolynomialRing<R>>, s: &Symbol<R::Domain>) -> Self {
        univariate
            .into_coefficients()
            .into_iter()
            .enumerate()
            .flat_map(|(exponent, coefficient)| {
                let power = NonZeroUsize::new(exponent).map_or(Monomial::ONE, |e| {
                    Monomial(BTreeMap::from([(s.clone(), e)]))
                });
                coefficient
                    .into_terms()
                    .map(move |(monomial, c)| (monomial * power.clone(), c))
            })
            .collect()
    }
}

impl<R: GcdDomain> PolynomialRing<R> {
    /// The gcd of two polynomials in one symbol whose coefficients are
    /// constants, by the algorithm `R` has for polynomials over itself, if
    /// it has one.
    fn constant_gcd(
        a: &Univariate<PolynomialRing<R>>,
        b: &Univariate<PolynomialRing<R>>,
    ) -> Option<Univariate<PolynomialRing<R>>> {
        let constants = |p: &Univariate<PolynomialRing<R>>| -> Vec<RingElem<R>> {
            p.coefficients()
                .iter()
                .map(|c| c.constant.clone())
                .collect()
        };
        if a.is_zero() || b.is_zero() {
            return None;
        }
        let gcd = R::polynomial_gcd(&constants(a), &constants(b))?;
        Some(Univariate::new(
            gcd.into_iter().map(Polynomial::constant).collect(),
        ))
    }
}

impl<R: GcdDomain> Polynomial<R> {
    /// The resultant of `self` and `other` as polynomials in `s`, with
    /// coefficients polynomials in the other symbols: `s` is eliminated.
    pub fn resultant(self, other: Self, s: &Symbol<R::Domain>) -> Self {
        self.in_symbol(s).resultant(other.in_symbol(s))
    }
}

/// `R[x_1, ..., x_n]` over an integral domain is an integral domain,
/// normalized by the normal unit of the leading coefficient in the
/// lexicographic order.
impl<R: IntegralDomain> IntegralDomain for PolynomialRing<R> {
    fn normal_unit(a: &Polynomial<R>) -> Polynomial<R> {
        Polynomial::constant(R::normal_unit(a.leading_coefficient()))
    }
}

/// `R[x_1, ..., x_n]` over a GCD domain is a GCD domain (Gauss's lemma): a
/// gcd in `R[\ldots][x]` is the gcd of the contents times the gcd of the
/// primitive parts, both computed recursively in fewer symbols.
impl<R: GcdDomain> GcdDomain for PolynomialRing<R> {
    fn gcd(a: Polynomial<R>, b: Polynomial<R>) -> Polynomial<R> {
        let symbols = &a.symbols() | &b.symbols();
        let gcd = match symbols.first() {
            None => Polynomial::constant(R::gcd(a.constant, b.constant)),
            Some(s) => {
                let in_one_symbol = symbols.len() == 1;
                let (a, b) = (a.in_symbol(s), b.in_symbol(s));
                let fast = in_one_symbol.then(|| Self::constant_gcd(&a, &b)).flatten();
                Polynomial::from_symbol(fast.unwrap_or_else(|| a.subresultant_gcd(b)), s)
            }
        };
        Self::normalize(gcd)
    }

    fn divide_exactly(a: Polynomial<R>, b: &Polynomial<R>) -> Polynomial<R> {
        match b.symbols().first() {
            None => a
                .into_terms()
                .map(|(monomial, c)| (monomial, R::divide_exactly(c, &b.constant)))
                .collect(),
            Some(s) => {
                Polynomial::from_symbol(a.in_symbol(s).divide_exactly(&b.clone().in_symbol(s)), s)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::FractionField;
    use eqn_algebra::number::{ZAdd, ZMul};
    use eqn_algebra::ring::Ring;
    use eqn_core::set::Z;

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Rationals = FractionField<Integers>;
    type ZX = Univariate<Integers>;
    type Multivariate = PolynomialRing<Integers>;

    fn zx<const L: usize>(coefficients: [i64; L]) -> ZX {
        Univariate::new(coefficients.map(Z::from).to_vec())
    }

    fn poly(src: &str) -> Polynomial<Integers> {
        src.parse().unwrap()
    }

    fn symbol(name: &str) -> Symbol<Z> {
        Symbol::new(name)
    }

    /// Small polynomials over `Z` of degree at most three, with and
    /// without common factors.
    fn samples() -> Vec<ZX> {
        vec![
            zx([1]),
            zx([-3]),
            zx([0, 1]),
            zx([1, 1]),
            zx([-1, 0, 1]),
            zx([2, -3, 1]),
            zx([5, 0, 2]),
            zx([-1, 2, 0, 3]),
            zx([6, 11, 6, 1]),
            zx([0, 4, 0, -2]),
        ]
    }

    /// The determinant of the Sylvester matrix of `a` and `b`, by
    /// fraction-free (Bareiss) elimination: the specification the
    /// subresultant algorithm is tested against.
    fn sylvester_determinant(a: &ZX, b: &ZX) -> Z {
        let (m, n) = (a.degree().unwrap(), b.degree().unwrap());
        let size = m + n;
        if size == 0 {
            return Z::from(1);
        }
        let row = |p: &ZX, shift: usize| {
            let mut row = vec![Z::ZERO; size];
            for (k, c) in p.coefficients().iter().rev().enumerate() {
                row[shift + k] = c.clone();
            }
            row
        };
        let mut matrix: Vec<Vec<Z>> = (0..n)
            .map(|i| row(a, i))
            .chain((0..m).map(|i| row(b, i)))
            .collect();
        let mut sign = Z::from(1);
        let mut previous = Z::from(1);
        for k in 0..size - 1 {
            let Some(pivot) = (k..size).find(|&i| matrix[i][k] != Z::ZERO) else {
                return Z::ZERO;
            };
            if pivot != k {
                matrix.swap(pivot, k);
                sign = -sign;
            }
            for i in k + 1..size {
                for j in k + 1..size {
                    let value = &matrix[i][j] * &matrix[k][k] - &matrix[i][k] * &matrix[k][j];
                    matrix[i][j] = value / &previous;
                }
            }
            previous = matrix[k][k].clone();
        }
        sign * &matrix[size - 1][size - 1]
    }

    #[test]
    fn pseudo_remainder_is_a_remainder_of_the_scaled_dividend() {
        for a in samples() {
            for b in samples().into_iter().filter(|b| b.degree() > Some(0)) {
                let remainder = a.clone().pseudo_remainder(&b);
                assert!(remainder.degree() < b.degree());
                let steps = (a.degree().unwrap() + 1).saturating_sub(b.degree().unwrap());
                let scale = ZX::power(b.leading().unwrap(), steps);
                let scaled = &ZX::constant(scale) * &a - remainder;
                assert_eq!(&scaled.clone().divide_exactly(&b) * &b, scaled);
            }
        }
    }

    #[test]
    fn subresultant_resultant_is_the_sylvester_determinant() {
        for a in samples() {
            for b in samples() {
                assert_eq!(
                    a.clone().resultant(b.clone()),
                    sylvester_determinant(&a, &b),
                    "res({a:?}, {b:?})"
                );
            }
        }
        // Knuth's example, whose remainder sequence grows fast without care.
        let a = zx([-5, 2, 8, -3, -3, 0, 1, 0, 1]);
        let b = zx([21, -9, -4, 0, 5, 0, 3]);
        assert_eq!(
            a.clone().resultant(b.clone()),
            sylvester_determinant(&a, &b)
        );
        assert_eq!(a.subresultant_gcd(b), zx([1]));
    }

    #[test]
    fn subresultant_gcd_is_a_normalized_common_divisor_divided_by_every_common_divisor() {
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    let gcd = (&a * &c).subresultant_gcd(&b * &c);
                    let expected = &a.clone().subresultant_gcd(b.clone()) * &c;
                    assert_eq!(gcd, expected.normalized());
                    assert_eq!(&(&a * &c).divide_exactly(&gcd) * &gcd, &a * &c);
                }
            }
        }
    }

    /// Polynomials of higher degree with coefficients far beyond a machine
    /// word, and leading coefficients that a prime could divide.
    fn large_samples() -> Vec<ZX> {
        let big = |k: u32, sign: i64| Z::from(sign) * Z::from(3).pow(k) + Z::from(7);
        vec![
            Univariate::new(
                (0..9)
                    .map(|i| big(5 * i + 3, if i % 2 == 0 { 1 } else { -1 }))
                    .collect(),
            ),
            Univariate::new(vec![
                Z::from(4),
                big(80, -1),
                Z::from(0),
                Z::from(2).pow(70),
            ]),
            Univariate::new(vec![
                Z::from(-12),
                Z::from(30),
                Z::from(4_294_967_291_i64) * Z::from(6),
            ]),
            zx([6, 10, 15]),
            zx([0, 0, 0, 1]),
        ]
    }

    #[test]
    fn the_modular_gcd_of_integer_polynomials_is_the_subresultant_gcd() {
        let all: Vec<ZX> = samples().into_iter().chain(large_samples()).collect();
        for a in &all {
            for b in &all {
                for c in &all {
                    let (ac, bc) = (a * c, b * c);
                    let modular = Integers::polynomial_gcd(ac.coefficients(), bc.coefficients())
                        .map(Univariate::new);
                    assert_eq!(modular, Some(ac.subresultant_gcd(bc)), "{a:?} {b:?} {c:?}");
                }
            }
        }
    }

    #[test]
    fn the_gcd_of_polynomials_in_one_symbol_is_the_gcd_of_their_coefficients() {
        let a = poly("(x^2 + 3 x + 2) (6 x^3 - 4 x + 10)");
        let b = poly("(x^2 + 3 x + 2) (15 x^2 + 9)");
        assert_eq!(
            Multivariate::gcd(a.clone(), b.clone()),
            poly("x^2 + 3 x + 2") * poly("1")
        );
        assert_eq!(
            Multivariate::gcd(poly("0"), b.clone()),
            Multivariate::normalize(b)
        );
        assert_eq!(Multivariate::gcd(poly("-6"), poly("4")), poly("2"));
    }

    #[test]
    fn lexicographic_order_is_preserved_by_multiplication() {
        let monomials: Vec<Monomial<Z>> = ["x", "y", "x y", "x^2", "y^3", "x y^2 z", "z"]
            .into_iter()
            .map(|src| poly(src).terms.into_keys().next().unwrap())
            .collect();
        for m in &monomials {
            assert_eq!(Monomial::ONE.lex_cmp(m), Ordering::Less);
            for n in &monomials {
                for k in &monomials {
                    assert_eq!(
                        m.lex_cmp(n),
                        (m.clone() * k.clone()).lex_cmp(&(n.clone() * k.clone()))
                    );
                }
            }
        }
    }

    #[test]
    fn multivariate_polynomials_normalize_to_a_positive_leading_coefficient() {
        for src in ["x - y", "-x y + 3", "-2", "y^2 - x z"] {
            let a = poly(src);
            let normalized = Multivariate::normalize(a.clone());
            assert!(*normalized.leading_coefficient() > Z::ZERO);
            assert_eq!(Multivariate::normalize(Multivariate::negate(a)), normalized);
            assert_eq!(Multivariate::normalize(normalized.clone()), normalized);
        }
    }

    #[test]
    fn multivariate_gcd_recovers_the_shared_factor() {
        let cases = [
            ("x^2 - y^2", "x^2 - 2 x y + y^2", "x - y"),
            (
                "(x + y + z) (x - z)^2",
                "(x + y + z) (y^2 + 1) (x - z)",
                "(x + y + z) (x - z)",
            ),
            ("6 x y + 4 y", "9 x^2 y - 4 y", "3 x y + 2 y"),
            ("x^3 y + 1", "x y^3 - 1", "1"),
            ("0", "-2 x y", "2 x y"),
        ];
        for (a, b, gcd) in cases {
            let (a, b) = (poly(a), poly(b));
            let gcd = Multivariate::normalize(poly(gcd));
            assert_eq!(Multivariate::gcd(a.clone(), b.clone()), gcd);
            assert_eq!(Multivariate::gcd(b.clone(), a.clone()), gcd);
            for p in [a, b] {
                assert_eq!(
                    Multivariate::divide_exactly(p.clone(), &gcd) * gcd.clone(),
                    p
                );
            }
        }
    }

    #[test]
    fn multivariate_gcd_over_q_is_normalized_to_a_monic_leading_term() {
        type Q = PolynomialRing<Rationals>;
        let parse = |src: &str| src.parse::<Polynomial<Rationals>>().unwrap();
        let gcd = Q::gcd(parse("2 x^2 y - 2 y"), parse("3 x y + 3 y"));
        assert_eq!(gcd, parse("x y + y"));
    }

    #[test]
    fn the_resultant_eliminates_the_symbol() {
        let y = symbol("y");
        assert_eq!(
            poly("x^2 + y^2 - 1").resultant(poly("x - y"), &y),
            poly("2 x^2 - 1")
        );
        let resultant = poly("x y - 1").resultant(poly("x^2 + y^2 - 4"), &y);
        assert_eq!(resultant, poly("x^4 - 4 x^2 + 1"));
        assert_eq!(
            poly("x y + 1").resultant(poly("x^2 y^2 - 1"), &y),
            Polynomial::zero()
        );
        assert_eq!(poly("x y").resultant(poly("x y + x"), &y), poly("x^2"));
    }
}
