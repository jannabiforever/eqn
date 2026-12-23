//! Polynomial congruences `f(x) \equiv 0 \pmod n`, solved by splitting `n`
//! into prime powers: roots modulo each prime, lifted to the prime power
//! by Hensel's lemma, and recombined by the Chinese remainder theorem.
//!
//! One congruence to a modulus fixed in the type is an equation in
//! `\mathbb{Z} / n\mathbb{Z}`, and `CongruenceSolver` lists its roots
//! there. Several congruences, each to its own modulus, are a
//! `CongruenceSystem` about one integer: its solutions are the integers
//! in some residue classes modulo the least common multiple of the moduli,
//! a `ResidueClasses`.
//!
//! # Mental model
//!
//! A congruence modulo `n` is an equation in a ring that is not a domain.
//! The Chinese remainder theorem says that `\mathbb{Z} / n\mathbb{Z}` is the
//! product of the rings modulo the prime powers dividing `n`, so a
//! congruence is a family of independent smaller ones. Modulo a prime `p`
//! the ring is a field, and roots are found as in any field; modulo
//! `p^k` each root is lifted one power of `p` at a time (Hensel's lemma);
//! and the roots modulo the different prime powers are glued back, one
//! from each, in every possible way.
//!
//! # Why this shape
//!
//! Because the ring has zero divisors, `x^2 \equiv 1 \pmod 8` has four roots
//! and not two, so a root count equal to the degree is not available here
//! as a safety check. The solver answers with the roots that exist, and a
//! system of congruences is answered with residue classes: a modulus and
//! the residues that solve it, so an infinite set of integers has a finite,
//! exact description. The set can be empty, a single class, or several.
//!
//! The modulus of a single congruence is part of the type, so the
//! equation is read in the right ring and its roots are elements of it,
//! while a system has a modulus for each of its congruences and
//! is about the integers. The two do not mix by accident.
//!
//! # Examples
//!
//! Sun Zi's problem: the integers that leave the remainders 2, 3 and 2
//! on division by 3, 5 and 7 are the integers congruent to 23 modulo
//! 105:
//!
//! ```
//! use eqn_core::set::Z;
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::congruence::{CongruenceSolutionSet, CongruenceSystem, PolynomialCongruence};
//!
//! let system = CongruenceSystem::new(
//!     ["x = 2 (mod 3)", "x = 3 (mod 5)", "x = 2 (mod 7)"]
//!         .map(|src| src.parse::<PolynomialCongruence>().unwrap())
//!         .to_vec(),
//! );
//!
//! let CongruenceSolutionSet::Classes(classes) = system.solve_for(&Symbol::new("x")) else {
//!     panic!("the system is solved exactly");
//! };
//! assert_eq!(classes.modulus(), &Z::from(105));
//! assert!(classes.contains(&Z::from(23)));
//! assert!(classes.contains(&Z::from(128)));
//! assert!(!classes.contains(&Z::from(24)));
//! ```
//!
//! Incompatible congruences have no solution; `x \equiv 1 \pmod 4` and
//! `x \equiv 2 \pmod 6` disagree about the parity of `x`:
//!
//! ```
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::congruence::{CongruenceSolutionSet, CongruenceSystem, PolynomialCongruence};
//!
//! let system = CongruenceSystem::new(
//!     ["x = 1 (mod 4)", "x = 2 (mod 6)"]
//!         .map(|src| src.parse::<PolynomialCongruence>().unwrap())
//!         .to_vec(),
//! );
//!
//! let CongruenceSolutionSet::Classes(classes) = system.solve_for(&Symbol::new("x")) else {
//!     panic!("the system is solved exactly");
//! };
//! assert!(classes.is_empty());
//! ```
//!
//! In `\mathbb{Z} / 8\mathbb{Z}` a quadratic has four roots:
//!
//! ```
//! use eqn_algebra::number::IntegersModulo;
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::{Equation, SolutionSet};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::congruence::CongruenceSolver;
//!
//! let equation = "x^2 = 1"
//!     .parse::<Equation<RingExpr<IntegersModulo<8>>>>()
//!     .unwrap();
//! let SolutionSet::Finite(roots) =
//!     equation.solve_for(&Symbol::new("x"), &CongruenceSolver::<8>::new())
//! else {
//!     panic!("the roots are finite");
//! };
//!
//! assert_eq!(roots.len(), 4);
//! ```
//!
//! # See also
//!
//! - [`crate::solver`]: equations solved by factoring, which needs a domain; a
//!   ring with zero divisors is why this module exists.
//! - [`crate::linear_system`]: linear equations over the integers, where the
//!   answer is a family of integers and not residue classes.
//! - `eqn_algebra::ring::domain`: the unique factorization of the integers that
//!   splits the modulus into prime powers.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use eqn_algebra::number::{IntegersModulo, ZAdd, ZMul, Zn};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_core::quotient::Quotient;
use eqn_core::set::Z;
use eqn_core::solver::{Equation, SolutionSet, Solver};
use eqn_core::symbol::Symbol;
use num_integer::Integer;

use crate::{Monomial, Polynomial};

/// The polynomials over `\mathbb{F}_p` for a prime `p` chosen at run time,
/// as coefficient lists from the constant term up with no leading zero.
struct PrimeResidues {
    p: Z,
}

impl PrimeResidues {
    /// Primes up to this bound have their roots found by trying every
    /// residue.
    const EXHAUSTIVE: u64 = 1 << 12;

    /// `f` with its coefficients reduced modulo `p`.
    fn reduce(&self, f: &[Z]) -> Vec<Z> {
        let mut reduced: Vec<Z> = f.iter().map(|c| c.mod_floor(&self.p)).collect();
        while reduced.last() == Some(&Z::ZERO) {
            reduced.pop();
        }
        reduced
    }

    /// The inverse of nonzero `a` modulo `p`, by Fermat's little theorem.
    fn invert(&self, a: &Z) -> Z {
        a.modpow(&(&self.p - 2), &self.p)
    }

    /// The quotient and remainder of `f` by nonzero `g`.
    fn div_rem(&self, f: Vec<Z>, g: &[Z]) -> (Vec<Z>, Vec<Z>) {
        let lead = self.invert(g.last().expect("the divisor is nonzero"));
        let mut remainder = f;
        let mut quotient = vec![Z::ZERO; (remainder.len() + 1).saturating_sub(g.len())];
        while remainder.len() >= g.len() {
            let shift = remainder.len() - g.len();
            let factor =
                (remainder.last().expect("the remainder is nonzero") * &lead).mod_floor(&self.p);
            for (offset, c) in g.iter().enumerate() {
                remainder[shift + offset] =
                    (&remainder[shift + offset] - &factor * c).mod_floor(&self.p);
            }
            quotient[shift] = factor;
            remainder = self.reduce(&remainder);
        }
        (self.reduce(&quotient), remainder)
    }

    /// `f g` modulo `modulus`.
    fn multiply(&self, f: &[Z], g: &[Z], modulus: &[Z]) -> Vec<Z> {
        let mut product = vec![Z::ZERO; (f.len() + g.len()).saturating_sub(1)];
        for (i, a) in f.iter().enumerate() {
            for (j, b) in g.iter().enumerate() {
                product[i + j] += a * b;
            }
        }
        self.div_rem(self.reduce(&product), modulus).1
    }

    /// `f^{exponent}` modulo `modulus`, by repeated squaring.
    fn power(&self, f: &[Z], exponent: &Z, modulus: &[Z]) -> Vec<Z> {
        let mut result = self.div_rem(vec![Z::from(1)], modulus).1;
        let mut square = self.div_rem(f.to_vec(), modulus).1;
        let mut exponent = exponent.clone();
        while exponent > Z::ZERO {
            if exponent.is_odd() {
                result = self.multiply(&result, &square, modulus);
            }
            square = self.multiply(&square, &square, modulus);
            exponent >>= 1;
        }
        result
    }

    /// A greatest common divisor of `f` and `g`, by the Euclidean
    /// algorithm.
    fn gcd(&self, f: Vec<Z>, g: Vec<Z>) -> Vec<Z> {
        let (mut f, mut g) = (f, g);
        while !g.is_empty() {
            let remainder = self.div_rem(f, &g).1;
            f = g;
            g = remainder;
        }
        f
    }

    /// `f - 1`.
    fn minus_one(&self, f: Vec<Z>) -> Vec<Z> {
        let mut f = f;
        if f.is_empty() {
            f.push(Z::ZERO);
        }
        f[0] -= 1;
        self.reduce(&f)
    }

    /// The roots of `g`, a product of distinct linear factors over an odd
    /// prime field, by Cantor-Zassenhaus splitting: for a shift `a`, half
    /// of the nonzero values `r + a` are squares, and
    /// `\gcd(g, (x + a)^{(p - 1) / 2} - 1)` collects the roots `r` for
    /// which they are.
    fn split(&self, g: Vec<Z>, roots: &mut Vec<Z>) {
        match g.len() {
            0 | 1 => return,
            2 => {
                roots.push((-&g[0] * self.invert(&g[1])).mod_floor(&self.p));
                return;
            }
            _ => {}
        }
        let half = (&self.p - 1) / 2;
        let mut shift = Z::ZERO;
        loop {
            let power = self.power(&[shift.clone(), Z::from(1)], &half, &g);
            let part = self.gcd(g.clone(), self.minus_one(power));
            if part.len() > 1 && part.len() < g.len() {
                let (rest, _) = self.div_rem(g, &part);
                self.split(part, roots);
                self.split(rest, roots);
                return;
            }
            shift += 1;
        }
    }

    /// The common roots in `\mathbb{F}_p` of `polynomials`, or `None` when
    /// all of them vanish identically and `p` is too large for the roots
    /// to be listed.
    fn common_roots(&self, polynomials: &[&[Z]]) -> Option<Vec<Z>> {
        let polynomials: Vec<Vec<Z>> = polynomials.iter().map(|f| self.reduce(f)).collect();
        if self.p <= Z::from(Self::EXHAUSTIVE) {
            let mut roots = Vec::new();
            let mut candidate = Z::ZERO;
            while candidate < self.p {
                if polynomials
                    .iter()
                    .all(|f| Congruence::evaluate(f, &candidate, &self.p) == Z::ZERO)
                {
                    roots.push(candidate.clone());
                }
                candidate += 1;
            }
            return Some(roots);
        }
        // NOTE: the common roots of polynomials over a field are the
        // roots of their greatest common divisor.
        let f = polynomials
            .into_iter()
            .fold(Vec::new(), |common, f| self.gcd(common, f));
        if f.is_empty() {
            return None;
        }
        if f.len() == 1 {
            return Some(Vec::new());
        }
        // NOTE: `x^p - x` is the product of `x - r` over all of
        // `\mathbb{F}_p`, so its gcd with `f` is the product of `x - r`
        // over the roots of `f`.
        let x = [Z::ZERO, Z::from(1)];
        let mut frobenius = self.power(&x, &self.p, &f);
        frobenius.resize(frobenius.len().max(2), Z::ZERO);
        frobenius[1] -= 1;
        let linear = self.gcd(f, self.reduce(&frobenius));
        let mut roots = Vec::new();
        self.split(linear, &mut roots);
        Some(roots)
    }
}

impl<R: CommutativeRing> Polynomial<R> {
    /// The coefficients of the polynomial as a polynomial in `unknown`,
    /// from the constant term up, or `None` when another symbol occurs.
    // NOTE: the terms are read one by one; no law beyond those of a
    // commutative ring is used, so the ring may have zero divisors.
    fn coefficients_in(self, unknown: &Symbol<R::Domain>) -> Option<Vec<RingElem<R>>> {
        let mut coefficients = Vec::new();
        for (monomial, coefficient) in self.into_terms() {
            let degree = match monomial.0.iter().next() {
                None => 0,
                Some((symbol, exponent)) if symbol == unknown && monomial.0.len() == 1 => {
                    exponent.get()
                }
                Some(_) => return None,
            };
            coefficients.resize(coefficients.len().max(degree + 1), R::zero());
            coefficients[degree] = coefficient;
        }
        Some(coefficients)
    }
}

/// The congruence `f(x) \equiv 0 \pmod n`, with `f` an integer polynomial
/// given by its coefficients from the constant term up and `n \ge 1`.
struct Congruence {
    f: Vec<Z>,
    modulus: Z,
}

impl Congruence {
    /// `f(x)` modulo `modulus`, by Horner's rule.
    fn evaluate(f: &[Z], x: &Z, modulus: &Z) -> Z {
        f.iter()
            .rev()
            .fold(Z::ZERO, |value, c| (value * x + c).mod_floor(modulus))
    }

    /// `f'(x)` modulo `modulus`.
    fn evaluate_derivative(f: &[Z], x: &Z, modulus: &Z) -> Z {
        let derivative: Vec<Z> = f
            .iter()
            .enumerate()
            .skip(1)
            .map(|(degree, c)| c * Z::from(degree))
            .collect();
        Self::evaluate(&derivative, x, modulus)
    }

    /// The primes dividing `n \ge 1`.
    fn primes(n: &Z) -> impl Iterator<Item = Z> {
        <(ZAdd, ZMul)>::factor(n.clone())
            .factors
            .into_iter()
            .map(|(prime, _)| prime)
    }

    /// An equivalent congruence with `f` reduced modulo `n`, and then both
    /// divided by the greatest common divisor `g` of `n` and the
    /// coefficients: `g h(x) \equiv 0 \pmod{g m}` exactly when
    /// `h(x) \equiv 0 \pmod m`.
    fn reduced(self) -> Self {
        let mut f: Vec<Z> = self.f.iter().map(|c| c.mod_floor(&self.modulus)).collect();
        while f.last() == Some(&Z::ZERO) {
            f.pop();
        }
        let common = f.iter().fold(self.modulus.clone(), |g, c| g.gcd(c));
        Self {
            f: f.into_iter().map(|c| c / &common).collect(),
            modulus: self.modulus / common,
        }
    }

    /// Whether `f` has degree at most one.
    fn is_linear(&self) -> bool {
        self.f.len() <= 2
    }

    /// The largest `e` with `p^e` dividing the modulus.
    fn valuation(&self, p: &Z) -> u32 {
        let mut rest = self.modulus.clone();
        let mut exponent = 0;
        while rest.is_multiple_of(p) {
            rest /= p;
            exponent += 1;
        }
        exponent
    }

    /// The solutions of `a x + b \equiv 0 \pmod n`. With `g = \gcd(a, n)`
    /// there are none unless `g` divides `b`, and then they are one class
    /// modulo `n / g`; the modulus is not factored.
    fn linear_solutions(&self) -> ResidueClasses {
        let coefficient = |degree: usize| self.f.get(degree).cloned().unwrap_or(Z::ZERO);
        let (a, b) = (coefficient(1).mod_floor(&self.modulus), coefficient(0));
        let bezout = a.extended_gcd(&self.modulus);
        if !b.is_multiple_of(&bezout.gcd) {
            return ResidueClasses::new(Z::from(1), []);
        }
        ResidueClasses::new(&self.modulus / &bezout.gcd, [-(b / &bezout.gcd) * bezout.x])
    }
}

/// The congruences `f_i(x) \equiv 0 \pmod{n_i}`, all to hold of one `x`.
struct Congruences(Vec<Congruence>);

impl Congruences {
    /// A solver lists at most this many residues before it answers with a
    /// condition instead.
    const LISTED: usize = 1 << 16;

    /// With `p^{e_i}` the power of `p` dividing `n_i` and `k` the largest
    /// `e_i`: `p^k`, and the residues modulo `p^k` that are roots of every
    /// `f_i` modulo `p^{e_i}`, lifted from the common roots modulo `p` one
    /// power at a time. `None` when there are too many to list.
    ///
    /// A lift `r + t p^j` of a common root `r` modulo `p^j` is a root of
    /// `f_i` modulo `p^{j + 1}` when `f_i(r) / p^j + t f_i'(r) \equiv 0
    /// \pmod p`: one `t` when `f_i'(r) \not\equiv 0`, otherwise every `t`
    /// or none.
    fn roots_modulo_prime_power(&self, p: &Z) -> Option<(Z, Vec<Z>)> {
        let local: Vec<(&[Z], u32)> = self
            .0
            .iter()
            .map(|congruence| (congruence.f.as_slice(), congruence.valuation(p)))
            .filter(|(_, exponent)| *exponent > 0)
            .collect();
        let Some(k) = local.iter().map(|(_, exponent)| *exponent).max() else {
            return Some((Z::from(1), vec![Z::ZERO]));
        };
        let prime = PrimeResidues { p: p.clone() };
        let polynomials: Vec<&[Z]> = local.iter().map(|(f, _)| *f).collect();
        let mut roots = prime.common_roots(&polynomials)?;
        let mut modulus = p.clone();
        for level in 1..k {
            let next = &modulus * p;
            let mut lifted = Vec::new();
            for root in roots {
                // NOTE: each congruence that still constrains the lift,
                // as the pair `(f(r) / p^j, f'(r))` modulo `p`.
                let lines: Vec<(Z, Z)> = local
                    .iter()
                    .filter(|(_, exponent)| *exponent > level)
                    .map(|(f, _)| {
                        (
                            Congruence::evaluate(f, &root, &next) / &modulus,
                            Congruence::evaluate_derivative(f, &root, p),
                        )
                    })
                    .collect();
                match lines.iter().find(|(_, slope)| *slope != Z::ZERO) {
                    Some((value, slope)) => {
                        let step = (-value * prime.invert(slope)).mod_floor(p);
                        if lines
                            .iter()
                            .all(|(value, slope)| (value + slope * &step).is_multiple_of(p))
                        {
                            lifted.push(root + step * &modulus);
                        }
                    }
                    None if lines.iter().all(|(value, _)| *value == Z::ZERO) => {
                        let room = Self::LISTED.saturating_sub(lifted.len());
                        let steps = usize::try_from(p).ok().filter(|steps| *steps <= room)?;
                        lifted.extend((0..steps).map(|step| &root + Z::from(step) * &modulus));
                    }
                    None => {}
                }
            }
            roots = lifted;
            modulus = next;
        }
        (roots.len() <= Self::LISTED).then_some((modulus, roots))
    }

    /// With `n` the product over `primes` of the largest power dividing
    /// some `n_i`: `n`, and the residues in `[0, n)`, in increasing order,
    /// that satisfy every congruence modulo the part of its modulus made of
    /// those primes. `None` when there are too many to list.
    fn roots(&self, primes: &BTreeSet<Z>) -> Option<(Z, Vec<Z>)> {
        let mut roots = vec![Z::ZERO];
        let mut modulus = Z::from(1);
        for p in primes {
            let (power, local) = self.roots_modulo_prime_power(p)?;
            if roots.len().saturating_mul(local.len()) > Self::LISTED {
                return None;
            }
            // NOTE: the Chinese remainder theorem. `u` is the inverse of
            // `modulus` modulo `power`, so `r + modulus u (s - r)` is `r`
            // modulo `modulus` and `s` modulo `power`.
            let u = modulus.extended_gcd(&power).x;
            let next = &modulus * &power;
            roots = roots
                .iter()
                .flat_map(|r| {
                    local
                        .iter()
                        .map(|s| (r + &modulus * &u * (s - r)).mod_floor(&next))
                        .collect::<Vec<_>>()
                })
                .collect();
            modulus = next;
        }
        roots.sort();
        Some((modulus, roots))
    }
}

/// Solves polynomial equations in one unknown in
/// `\mathbb{Z} / n\mathbb{Z}`, when the coefficients are constants. The
/// ring has zero divisors for composite `n`, so a polynomial may have more
/// roots than its degree: the solver finds the roots modulo each prime
/// power dividing `n` and combines them. When the coefficients depend on
/// other symbols, or the roots are too many to list, the equation is
/// returned as a condition.
#[derive(Default)]
pub struct CongruenceSolver<const M: u64>;

impl<const M: u64> CongruenceSolver<M> {
    /// The solver modulo `M`.
    pub fn new() -> Self {
        Self
    }
}

impl<const M: u64> Solver for CongruenceSolver<M> {
    type Expr = RingExpr<IntegersModulo<M>>;

    fn solve(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<Zn<M>>,
    ) -> SolutionSet<Self::Expr> {
        let p = Polynomial::<IntegersModulo<M>>::of_equation(equation);
        if p == Polynomial::zero() {
            return SolutionSet::All;
        }
        let Some(coefficients) = p.clone().coefficients_in(unknown) else {
            return p.into_condition();
        };
        let modulus = Z::from(M);
        let primes = Congruence::primes(&modulus).collect();
        let congruence = Congruence {
            f: coefficients
                .into_iter()
                .map(Quotient::into_representative)
                .collect(),
            modulus,
        };
        match Congruences(vec![congruence]).roots(&primes) {
            Some((_, roots)) => SolutionSet::Finite(
                roots
                    .into_iter()
                    .map(|root| RingExpr::Const(Quotient::new(root)))
                    .collect(),
            ),
            None => p.into_condition(),
        }
    }
}

// ================================================================================
// Systems of congruences
// ================================================================================

/// The proposition `lhs \equiv rhs \pmod n` about integers, for a modulus
/// `n \ge 1`: the two sides are expressions over the integers, and the
/// congruence holds when `n` divides their difference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PolynomialCongruence {
    equation: Equation<RingExpr<(ZAdd, ZMul)>>,
    modulus: Z,
}

impl PolynomialCongruence {
    /// The congruence that `equation` holds modulo `modulus`.
    ///
    /// # Panics
    ///
    /// Panics if `modulus` is not positive. [`Self::checked_new`] returns
    /// `None` instead.
    pub fn new(equation: Equation<RingExpr<(ZAdd, ZMul)>>, modulus: Z) -> Self {
        Self::checked_new(equation, modulus).expect("the modulus of a congruence is positive")
    }

    /// The congruence that `equation` holds modulo `modulus`, or `None` if
    /// `modulus` is not positive.
    pub fn checked_new(equation: Equation<RingExpr<(ZAdd, ZMul)>>, modulus: Z) -> Option<Self> {
        (modulus >= Z::from(1)).then_some(Self { equation, modulus })
    }

    /// The two sides, as an equation between integer expressions.
    pub fn equation(&self) -> &Equation<RingExpr<(ZAdd, ZMul)>> {
        &self.equation
    }

    /// The modulus `n`.
    pub fn modulus(&self) -> &Z {
        &self.modulus
    }

    /// The congruence as `f(x) \equiv 0`, with `f` read as a polynomial in
    /// `unknown`, or `None` when another symbol occurs.
    fn in_unknown(&self, unknown: &Symbol<Z>) -> Option<Congruence> {
        let f = Polynomial::<(ZAdd, ZMul)>::of_equation(self.equation.clone())
            .coefficients_in(unknown)?;
        Some(Congruence {
            f,
            modulus: self.modulus.clone(),
        })
    }
}

/// An equation in `\mathbb{Z} / n\mathbb{Z}` is a congruence modulo `n`
/// between integers: each class is replaced by its representative and each
/// symbol by the integer symbol of the same name.
impl<const M: u64> From<Equation<RingExpr<IntegersModulo<M>>>> for PolynomialCongruence {
    fn from(equation: Equation<RingExpr<IntegersModulo<M>>>) -> Self {
        let lifted: Polynomial<(ZAdd, ZMul)> =
            Polynomial::<IntegersModulo<M>>::of_equation(equation)
                .into_terms()
                .map(|(monomial, coefficient)| {
                    let symbols = monomial
                        .0
                        .into_iter()
                        .map(|(symbol, exponent)| (Symbol::new(symbol.name()), exponent))
                        .collect();
                    (Monomial(symbols), coefficient.into_representative())
                })
                .collect();
        Self::new(
            Equation::new(lifted.into_expr(), RingExpr::Const(Z::ZERO)),
            Z::from(M),
        )
    }
}

/// `lhs = rhs (mod n)`, the equation in the syntax its [`FromStr`] reads.
impl fmt::Display for PolynomialCongruence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (mod {})", self.equation, self.modulus)
    }
}

/// An equation between integer expressions followed by the modulus in
/// parentheses, as in `x^2 = 1 (mod 8)`. The modulus is a positive
/// integer.
impl FromStr for PolynomialCongruence {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let (equation, modulus) = s
            .trim()
            .strip_suffix(')')
            .and_then(|rest| rest.rsplit_once("(mod"))
            .ok_or_else(|| {
                anyhow::anyhow!("a congruence ends with its modulus, as in `x = 2 (mod 3)`")
            })?;
        let modulus: Z = modulus.trim().parse()?;
        anyhow::ensure!(
            modulus >= Z::from(1),
            "the modulus of a congruence is positive"
        );
        Ok(Self {
            equation: equation.parse()?,
            modulus,
        })
    }
}

/// A finite system of congruences about integers, each to its own modulus:
/// the proposition that all of them hold at once.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CongruenceSystem {
    /// The congruences, in the order they were written.
    pub congruences: Vec<PolynomialCongruence>,
}

impl CongruenceSystem {
    /// The system of `congruences`.
    pub fn new(congruences: Vec<PolynomialCongruence>) -> Self {
        Self { congruences }
    }

    /// The integer values of `unknown` that satisfy every congruence, when
    /// no other symbol occurs: the integers in some residue classes modulo
    /// the least common multiple of the moduli.
    ///
    /// Congruences of degree at most one in `unknown` are combined by the
    /// Chinese remainder theorem without factoring their moduli. The
    /// moduli of the others are factored, and the common roots of the
    /// whole system are found modulo each of their prime powers. When
    /// another symbol occurs, or those roots are too many to list, the
    /// system is returned as a condition.
    pub fn solve_for(self, unknown: &Symbol<Z>) -> CongruenceSolutionSet {
        let Some(congruences) = self
            .congruences
            .iter()
            .map(|congruence| congruence.in_unknown(unknown))
            .collect::<Option<Vec<_>>>()
        else {
            return CongruenceSolutionSet::Condition(self);
        };
        let congruences: Vec<Congruence> =
            congruences.into_iter().map(Congruence::reduced).collect();
        let linear = congruences
            .iter()
            .filter(|congruence| congruence.is_linear())
            .fold(ResidueClasses::all(), |classes, congruence| {
                classes.intersection(&congruence.linear_solutions())
            });
        if linear.is_empty() {
            return CongruenceSolutionSet::Classes(linear);
        }
        // NOTE: a congruence of higher degree is decided by its roots
        // modulo the prime powers of its own modulus. The linear ones
        // take part at those primes too, where they cut the roots down
        // before they are listed.
        let primes = congruences
            .iter()
            .filter(|congruence| !congruence.is_linear())
            .flat_map(|congruence| Congruence::primes(&congruence.modulus))
            .collect();
        match Congruences(congruences).roots(&primes) {
            Some((modulus, roots)) => CongruenceSolutionSet::Classes(
                linear.intersection(&ResidueClasses::new(modulus, roots)),
            ),
            None => CongruenceSolutionSet::Condition(self),
        }
    }
}

/// The congruences in the syntax [`FromStr`] reads, separated by `; `.
impl fmt::Display for CongruenceSystem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, congruence) in self.congruences.iter().enumerate() {
            if index > 0 {
                f.write_str("; ")?;
            }
            congruence.fmt(f)?;
        }
        Ok(())
    }
}

/// Congruences in the syntax of [`PolynomialCongruence`], separated by `;`
/// or by line breaks. Blank entries are skipped, so a trailing separator
/// is allowed.
impl FromStr for CongruenceSystem {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        s.split([';', '\n'])
            .map(str::trim)
            .filter(|entry| !entry.is_empty())
            .map(str::parse)
            .collect::<Result<_, _>>()
            .map(Self::new)
    }
}

/// A set of integers that is a union of residue classes: the integers
/// congruent to one of finitely many residues modulo `n \ge 1`. The set is
/// held by its least such `n` and the residues in `[0, n)`, so two values
/// are equal exactly when they are the same set of integers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResidueClasses {
    modulus: Z,
    residues: Vec<Z>,
}

impl ResidueClasses {
    /// The integers congruent to one of `residues` modulo `modulus`.
    ///
    /// # Panics
    ///
    /// Panics if `modulus` is not positive. [`Self::checked_new`] returns
    /// `None` instead.
    pub fn new(modulus: Z, residues: impl IntoIterator<Item = Z>) -> Self {
        Self::checked_new(modulus, residues).expect("the modulus of a residue class is positive")
    }

    /// The integers congruent to one of `residues` modulo `modulus`, or
    /// `None` if `modulus` is not positive.
    pub fn checked_new(modulus: Z, residues: impl IntoIterator<Item = Z>) -> Option<Self> {
        if modulus < Z::from(1) {
            return None;
        }
        let mut residues: BTreeSet<Z> = residues
            .into_iter()
            .map(|residue| residue.mod_floor(&modulus))
            .collect();
        if residues.is_empty() {
            return Some(Self {
                modulus: Z::from(1),
                residues: Vec::new(),
            });
        }
        // NOTE: the translations that preserve the set form a subgroup of
        // `\mathbb{Z} / n\mathbb{Z}`. The set is a union of its cosets, so
        // its order `h` divides the number of residues as well as `n`,
        // and the least modulus is `n / h`. A subgroup of prime order `q`
        // preserves the set exactly when each residue modulo `n / q` that
        // occurs does so `q` times.
        let mut modulus = modulus;
        let mut order = usize::try_from(Z::from(residues.len()).gcd(&modulus))
            .expect("a divisor of the number of residues");
        let mut q = 2;
        while order > 1 {
            if !order.is_multiple_of(q) {
                q += 1;
                continue;
            }
            let coarser = &modulus / q;
            let images: BTreeSet<Z> = residues
                .iter()
                .map(|residue| residue.mod_floor(&coarser))
                .collect();
            if images.len() * q == residues.len() {
                residues = images;
                modulus = coarser;
                order /= q;
            } else {
                while order.is_multiple_of(q) {
                    order /= q;
                }
            }
        }
        Some(Self {
            modulus,
            residues: residues.into_iter().collect(),
        })
    }

    /// Every integer.
    pub fn all() -> Self {
        Self {
            modulus: Z::from(1),
            residues: vec![Z::ZERO],
        }
    }

    /// The least `n` such that the set is a union of classes modulo `n`.
    pub fn modulus(&self) -> &Z {
        &self.modulus
    }

    /// The members of the set in `[0, n)`, in increasing order.
    pub fn residues(&self) -> &[Z] {
        &self.residues
    }

    /// Whether the set has no member.
    pub fn is_empty(&self) -> bool {
        self.residues.is_empty()
    }

    /// Whether `integer` is in the set.
    pub fn contains(&self, integer: &Z) -> bool {
        self.residues
            .binary_search(&integer.mod_floor(&self.modulus))
            .is_ok()
    }

    /// The integers in both sets, by the Chinese remainder theorem: with
    /// `g = \gcd(m, n)`, a class modulo `m` meets a class modulo `n` when
    /// their residues agree modulo `g`, and then in exactly one class
    /// modulo `\operatorname{lcm}(m, n)`.
    pub fn intersection(&self, other: &Self) -> Self {
        let gcd = self.modulus.gcd(&other.modulus);
        let cofactor = &other.modulus / &gcd;
        let mut fibers: BTreeMap<Z, Vec<&Z>> = BTreeMap::new();
        for s in &other.residues {
            fibers.entry(s.mod_floor(&gcd)).or_default().push(s);
        }
        // NOTE: `u` is the inverse of `m / g` modulo `n / g`, so
        // `r + m u (s - r) / g` is `r` modulo `m` and `s` modulo `n`.
        let u = (&self.modulus / &gcd).extended_gcd(&cofactor).x;
        let mut common = Vec::new();
        for r in &self.residues {
            for s in fibers.get(&r.mod_floor(&gcd)).into_iter().flatten() {
                let step = ((*s - r) / &gcd * &u).mod_floor(&cofactor);
                common.push(r + &self.modulus * step);
            }
        }
        Self::new(&self.modulus * cofactor, common)
    }
}

/// `all` for every integer, `{}` for the empty set, and otherwise the
/// residues and then the modulus in braces: `{2, 9, 68, 75 (mod 77)}`.
impl fmt::Display for ResidueClasses {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return f.write_str("{}");
        }
        if self.modulus == Z::from(1) {
            return f.write_str("all");
        }
        let residues: Vec<String> = self.residues.iter().map(Z::to_string).collect();
        write!(f, "{{{} (mod {})}}", residues.join(", "), self.modulus)
    }
}

/// The set of integers that solve a [`CongruenceSystem`], as its solver
/// describes it: exactly, or coarsely, never wrongly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CongruenceSolutionSet {
    /// The integers in the listed classes and nothing else.
    Classes(ResidueClasses),
    /// The solutions of a system equivalent to the input, when the solver
    /// can say no more about it.
    Condition(CongruenceSystem),
}

/// The classes as [`ResidueClasses`] prints them, and a condition as its
/// system in braces: `{x^2 = a (mod 8)}`.
impl fmt::Display for CongruenceSolutionSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Classes(classes) => classes.fmt(f),
            Self::Condition(system) => write!(f, "{{{system}}}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn equation<const M: u64>(src: &str) -> Equation<RingExpr<IntegersModulo<M>>> {
        src.parse().unwrap()
    }

    fn x<const M: u64>() -> Symbol<Zn<M>> {
        Symbol::new("x")
    }

    fn class<const M: u64>(value: u64) -> RingExpr<IntegersModulo<M>> {
        RingExpr::Const(Quotient::new(Z::from(value)))
    }

    fn holds<const M: u64>(equation: Equation<RingExpr<IntegersModulo<M>>>) -> bool {
        Polynomial::of_equation(equation) == Polynomial::zero()
    }

    /// Checks that the solver returns exactly the residues that satisfy
    /// `src`, by trying every residue modulo `M`.
    fn assert_solves_exactly<const M: u64>(src: &str) {
        let expected: Vec<_> = (0..M)
            .map(class::<M>)
            .filter(|value| holds(equation::<M>(src).substituted(x(), value)))
            .collect();
        let solved = match equation::<M>(src).solve_for(&x(), &CongruenceSolver::new()) {
            SolutionSet::Finite(roots) => roots,
            SolutionSet::All => (0..M).map(class::<M>).collect(),
            SolutionSet::Condition(condition) => panic!("`{src}` came back as {condition:?}"),
        };
        assert_eq!(solved, expected, "{src} modulo {M}");
    }

    const EQUATIONS: [&str; 10] = [
        "x^2 = 1",
        "x^2 = 0",
        "x^2 + x = 0",
        "x^3 - x = 0",
        "2*x = 1",
        "2*x = 4",
        "6*x = 0",
        "x^2 + 1 = 0",
        "x^4 + 3*x^2 + 2 = 5*x",
        "x = x",
    ];

    #[test]
    fn roots_are_exactly_the_residues_that_satisfy_the_congruence() {
        for src in EQUATIONS {
            assert_solves_exactly::<1>(src);
            assert_solves_exactly::<2>(src);
            assert_solves_exactly::<7>(src);
            assert_solves_exactly::<8>(src);
            assert_solves_exactly::<12>(src);
            assert_solves_exactly::<27>(src);
            assert_solves_exactly::<49>(src);
            assert_solves_exactly::<360>(src);
        }
    }

    #[test]
    fn a_square_has_four_square_roots_modulo_a_product_of_two_odd_primes() {
        let SolutionSet::Finite(roots) =
            equation::<77>("x^2 = 4").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots, [2, 9, 68, 75].map(class::<77>));
    }

    #[test]
    fn roots_modulo_a_large_prime_are_found_without_trying_every_residue() {
        const P: u64 = 1_000_000_007;
        let SolutionSet::Finite(roots) =
            equation::<P>("x^3 - 6*x^2 + 11*x = 6").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots, [1, 2, 3].map(class::<P>));

        let SolutionSet::Finite(roots) =
            equation::<P>("x^2 = 2").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots.len(), 2);
        for root in roots {
            assert!(holds(equation::<P>("x^2 = 2").substituted(x(), &root)));
        }
    }

    #[test]
    fn simple_roots_lift_to_the_square_of_a_large_prime() {
        const Q: u64 = 1_000_003 * 1_000_003;
        let SolutionSet::Finite(roots) =
            equation::<Q>("x^2 = 9").solve_for(&x(), &CongruenceSolver::new())
        else {
            panic!("the congruence was not solved");
        };
        assert_eq!(roots, [3, Q - 3].map(class::<Q>));
    }

    #[test]
    fn roots_too_many_to_list_are_a_condition() {
        const Q: u64 = 1_000_003 * 1_000_003;
        assert!(matches!(
            equation::<Q>("x^2 = 0").solve_for(&x(), &CongruenceSolver::new()),
            SolutionSet::Condition(_)
        ));
    }

    #[test]
    fn coefficients_that_depend_on_other_symbols_are_a_condition() {
        assert!(matches!(
            equation::<12>("a*x = 1").solve_for(&x(), &CongruenceSolver::new()),
            SolutionSet::Condition(_)
        ));
    }

    // ============================================================================
    // Systems of congruences
    // ============================================================================

    fn system(src: &str) -> CongruenceSystem {
        src.parse().unwrap()
    }

    fn unknown() -> Symbol<Z> {
        Symbol::new("x")
    }

    fn solutions(system: CongruenceSystem) -> ResidueClasses {
        match system.solve_for(&unknown()) {
            CongruenceSolutionSet::Classes(classes) => classes,
            CongruenceSolutionSet::Condition(condition) => panic!("came back as {condition}"),
        }
    }

    /// Whether every congruence of `system` holds with `value` for `x`.
    fn satisfies(system: &CongruenceSystem, value: &Z) -> bool {
        system.congruences.iter().all(|congruence| {
            let equation = congruence
                .equation()
                .clone()
                .substituted(unknown(), &RingExpr::Const(value.clone()));
            Polynomial::of_equation(equation)
                .as_constant()
                .expect("no symbol is left")
                .is_multiple_of(congruence.modulus())
        })
    }

    const SYSTEMS: [&str; 17] = [
        "",
        "x = 2 (mod 3); x = 3 (mod 5); x = 2 (mod 7)",
        "x = 1 (mod 4); x = 3 (mod 6)",
        "x = 1 (mod 4); x = 2 (mod 6)",
        "2*x = 4 (mod 6); 3*x = 3 (mod 9)",
        "x^2 = 1 (mod 8); x = 3 (mod 4)",
        "x^2 = 1 (mod 8); x^2 = 4 (mod 12)",
        "x^2 = x (mod 6); x^3 = x (mod 10)",
        "x^2 + x = 0 (mod 12); x^2 = 0 (mod 9); 5*x = 0 (mod 10)",
        "x^2 = 4 (mod 77)",
        "6*x^2 = 0 (mod 12)",
        "x^2 = x (mod 2)",
        "0 = 0 (mod 5)",
        "1 = 0 (mod 5)",
        "x^2 = -1 (mod 25); x = 2 (mod 5)",
        "x^3 = 8 (mod 27); x^2 = 4 (mod 9)",
        "x^2 = 0 (mod 16); x = 4 (mod 8)",
    ];

    #[test]
    fn a_system_is_solved_by_exactly_the_integers_that_satisfy_every_congruence() {
        for src in SYSTEMS {
            let system = system(src);
            let period = system
                .congruences
                .iter()
                .fold(Z::from(1), |lcm, congruence| lcm.lcm(congruence.modulus()));
            let solved = solutions(system.clone());
            assert!(period.is_multiple_of(solved.modulus()), "{src}");

            let mut value = -&period;
            while value < &period * 2 {
                assert_eq!(
                    solved.contains(&value),
                    satisfies(&system, &value),
                    "{value} in {src}"
                );
                value += 1;
            }
        }
    }

    #[test]
    fn coprime_moduli_leave_one_class_modulo_their_product() {
        assert_eq!(
            solutions(system("x = 2 (mod 3); x = 3 (mod 5); x = 2 (mod 7)")),
            ResidueClasses::new(Z::from(105), [Z::from(23)])
        );
    }

    #[test]
    fn moduli_with_a_common_factor_need_the_residues_to_agree_modulo_it() {
        assert_eq!(
            solutions(system("x = 1 (mod 4); x = 3 (mod 6)")),
            ResidueClasses::new(Z::from(12), [Z::from(9)])
        );
        assert!(solutions(system("x = 1 (mod 4); x = 2 (mod 6)")).is_empty());
    }

    #[test]
    fn the_solutions_of_a_system_are_the_intersection_of_those_of_its_congruences() {
        for src in SYSTEMS {
            let one_by_one = system(src)
                .congruences
                .into_iter()
                .map(|congruence| solutions(CongruenceSystem::new(vec![congruence])))
                .fold(ResidueClasses::all(), |classes, next| {
                    classes.intersection(&next)
                });
            assert_eq!(solutions(system(src)), one_by_one, "{src}");
        }
    }

    #[test]
    fn an_intersection_holds_exactly_the_integers_in_both_sets() {
        let classes = |modulus: i64, residues: &[i64]| {
            ResidueClasses::new(Z::from(modulus), residues.iter().copied().map(Z::from))
        };
        let sets = [
            classes(4, &[1, 2]),
            classes(6, &[0, 1, 5]),
            classes(9, &[3]),
            classes(10, &[0, 2, 4, 6, 8]),
            classes(12, &[1, 5, 7, 11]),
            classes(7, &[]),
            ResidueClasses::all(),
        ];
        for a in &sets {
            for b in &sets {
                let both = a.intersection(b);
                for value in (-180..360).map(Z::from) {
                    assert_eq!(
                        both.contains(&value),
                        a.contains(&value) && b.contains(&value),
                        "{value} in {a} and {b}"
                    );
                }
            }
        }
    }

    #[test]
    fn sets_with_the_same_members_are_equal_whatever_modulus_they_were_given_by() {
        let classes = |modulus: i64, residues: &[i64]| {
            ResidueClasses::new(Z::from(modulus), residues.iter().copied().map(Z::from))
        };
        assert_eq!(classes(6, &[2, 5]), classes(3, &[2]));
        assert_eq!(classes(12, &[10, 1, 7, 4, -2]), classes(3, &[1]));
        assert_eq!(classes(4, &[0, 1, 2, 3]), ResidueClasses::all());
        assert_eq!(classes(36, &[5, 17, 29]), classes(12, &[5]));
        assert_eq!(classes(5, &[]), classes(8, &[]));
        assert_ne!(classes(12, &[1, 7, 5]), classes(6, &[1, 5]));
        assert_eq!(classes(12, &[1, 7, 5]).modulus(), &Z::from(12));
        assert_eq!(solutions(system("x^2 = x (mod 2)")), ResidueClasses::all());
        assert_eq!(solutions(system("2*x = 4 (mod 6)")), classes(3, &[2]));
    }

    #[test]
    fn a_set_of_classes_is_held_by_its_least_period() {
        for modulus in 1..=12u32 {
            for subset in 0..1u32 << modulus {
                let member = |value: u32| subset >> (value % modulus) & 1 == 1;
                let classes = ResidueClasses::new(
                    Z::from(modulus),
                    (0..modulus).filter(|value| member(*value)).map(Z::from),
                );
                let least = (1..=modulus)
                    .find(|period| {
                        (0..modulus).all(|value| member(value) == member(value + period))
                    })
                    .expect("the modulus is a period");

                for value in 0..modulus {
                    assert_eq!(classes.contains(&Z::from(value)), member(value));
                }
                match subset {
                    0 => assert_eq!(classes.modulus(), &Z::from(1)),
                    _ => assert_eq!(classes.modulus(), &Z::from(least)),
                }
            }
        }
    }

    #[test]
    fn linear_congruences_are_combined_without_factoring_their_moduli() {
        // NOTE: a product of two Mersenne primes, and a third one. Finding
        // the factors of the product is out of reach of the factoring the
        // solver has.
        let semiprime = (Z::from(2).pow(89) - 1) * (Z::from(2).pow(107) - 1);
        let prime = Z::from(2).pow(127) - 1;
        let system = system(&format!(
            "x = 12345 (mod {semiprime}); 3*x = 7 (mod {prime})"
        ));
        let solved = solutions(system.clone());

        assert_eq!(solved.modulus(), &(semiprime * prime));
        let [residue] = solved.residues() else {
            panic!("the solutions are not one class");
        };
        assert!(satisfies(&system, residue));
    }

    #[test]
    fn roots_are_found_modulo_a_product_of_primes_beyond_the_machine_word() {
        let modulus = (Z::from(2).pow(61) - 1) * (Z::from(2).pow(31) - 1);
        let system = system(&format!("x^2 = 1 (mod {modulus})"));
        let solved = solutions(system.clone());

        assert_eq!(solved.modulus(), &modulus);
        assert_eq!(solved.residues().len(), 4);
        for residue in solved.residues() {
            assert!(satisfies(&system, residue));
        }
    }

    #[test]
    fn a_linear_congruence_selects_among_roots_too_many_to_list() {
        const P: u64 = 1_000_003;
        assert!(matches!(
            system(&format!("x^2 = 0 (mod {})", P * P)).solve_for(&unknown()),
            CongruenceSolutionSet::Condition(_)
        ));
        assert_eq!(
            solutions(system(&format!(
                "x^2 = 0 (mod {}); x = {P} (mod {})",
                P * P,
                P * P
            ))),
            ResidueClasses::new(Z::from(P * P), [Z::from(P)])
        );
    }

    /// Checks that the roots of `src` in `\mathbb{Z} / M\mathbb{Z}` are the
    /// classes of the integers that solve it as a congruence modulo `M`.
    fn assert_roots_are_the_integer_solutions<const M: u64>(src: &str) {
        let roots = match equation::<M>(src).solve_for(&x(), &CongruenceSolver::new()) {
            SolutionSet::Finite(roots) => ResidueClasses::new(
                Z::from(M),
                roots.into_iter().map(|root| match root {
                    RingExpr::Const(class) => class.into_representative(),
                    other => panic!("{other:?} is not a residue"),
                }),
            ),
            SolutionSet::All => ResidueClasses::all(),
            SolutionSet::Condition(condition) => panic!("`{src}` came back as {condition:?}"),
        };
        let congruence = PolynomialCongruence::from(equation::<M>(src));
        assert_eq!(congruence.modulus(), &Z::from(M));
        assert_eq!(
            solutions(CongruenceSystem::new(vec![congruence])),
            roots,
            "{src} modulo {M}"
        );
    }

    #[test]
    fn an_equation_modulo_n_is_solved_by_the_classes_of_the_integers_solving_its_congruence() {
        for src in EQUATIONS {
            assert_roots_are_the_integer_solutions::<1>(src);
            assert_roots_are_the_integer_solutions::<2>(src);
            assert_roots_are_the_integer_solutions::<8>(src);
            assert_roots_are_the_integer_solutions::<12>(src);
            assert_roots_are_the_integer_solutions::<27>(src);
            assert_roots_are_the_integer_solutions::<360>(src);
        }
    }

    #[test]
    fn a_printed_system_reads_back_as_the_same_system() {
        for src in SYSTEMS {
            assert_eq!(system(src).to_string(), src);
            assert_eq!(system(&system(src).to_string()), system(src));
        }
    }

    #[test]
    fn a_congruence_without_a_positive_modulus_does_not_parse() {
        for src in [
            "x = 2",
            "x = 2 (mod 0)",
            "x = 2 (mod -3)",
            "x = 2 (mod n)",
            "x (mod 3)",
        ] {
            assert!(src.parse::<PolynomialCongruence>().is_err(), "{src}");
        }
    }

    #[test]
    fn solution_sets_print_their_residues_before_the_modulus() {
        assert_eq!(
            solutions(system("x^2 = 4 (mod 77)")).to_string(),
            "{2, 9, 68, 75 (mod 77)}"
        );
        assert_eq!(solutions(system("x^2 = x (mod 2)")).to_string(), "all");
        assert_eq!(solutions(system("1 = 0 (mod 5)")).to_string(), "{}");
        assert_eq!(
            system("a*x = 1 (mod 12)").solve_for(&unknown()).to_string(),
            "{a*x = 1 (mod 12)}"
        );
    }

    #[test]
    fn a_system_with_another_symbol_is_a_condition() {
        let system = system("x = 2 (mod 3); a*x = 1 (mod 12)");
        assert_eq!(
            system.clone().solve_for(&unknown()),
            CongruenceSolutionSet::Condition(system)
        );
    }

    #[test]
    fn a_nonpositive_modulus_is_not_a_checked_congruence_or_residue_class() {
        assert!(ResidueClasses::checked_new(Z::from(0), [Z::from(1)]).is_none());
        assert!(ResidueClasses::checked_new(Z::from(-3), [Z::from(1)]).is_none());
        assert_eq!(
            ResidueClasses::checked_new(Z::from(6), [Z::from(1), Z::from(4)]),
            Some(ResidueClasses::new(Z::from(6), [Z::from(1), Z::from(4)]))
        );
        let equation = "x = 1".parse().unwrap();
        assert!(PolynomialCongruence::checked_new(equation, Z::from(0)).is_none());
    }
}
