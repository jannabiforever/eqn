//! The real algebraic numbers: the real roots of polynomials over the
//! rationals, as an ordered field with exact arithmetic. A number is held
//! by its minimal polynomial and its place among the real roots, located
//! by Sturm sequences.
//!
//! # Mental model
//!
//! A real algebraic number is a name: "the third real root of this
//! irreducible polynomial". The polynomial and the place among its real
//! roots determine the number, and nothing else is stored. To add or
//! multiply two of them, build a polynomial that has the answer as a root
//! (a resultant of the two minimal polynomials), find which of its roots is
//! the answer by squeezing intervals around the operands, and factor out
//! the minimal polynomial. To compare two, count roots with a Sturm sequence
//! until the intervals separate.
//!
//! # Why this shape
//!
//! Numbers are held exactly, so equality is decidable and not a matter of
//! tolerance: `\sqrt{2} \cdot \sqrt{2}` is the rational number `2`, and
//! `\sqrt{2} - \sqrt{2}` is zero, not something small. That is what it
//! takes for the real algebraic numbers to be a field the rest of the
//! library can use as coefficients, with the laws that rewriters rely on,
//! and for a root of a polynomial to be a value that can be compared and
//! computed with instead of an approximation.
//!
//! The order is part of the structure. The result is an ordered field,
//! which the complex numbers in [`crate::algebraic`] are not, so
//! the real ones are the setting in which a sign and an inequality are
//! meaningful.
//!
//! # Examples
//!
//! Exact arithmetic: `\sqrt{2} \cdot \sqrt{2}` is `2`, and
//! `\sqrt{2} + \sqrt{3}` is a root of a degree-four polynomial, which sits
//! above `3`:
//!
//! ```
//! use eqn_poly::real_algebraic::RealAlgebraic;
//!
//! let two = "sqrt(2)".parse::<RealAlgebraic>().unwrap();
//! let three = "sqrt(3)".parse::<RealAlgebraic>().unwrap();
//!
//! assert_eq!(
//!     two.clone().product(two.clone()),
//!     "2".parse::<RealAlgebraic>().unwrap()
//! );
//! assert_eq!(
//!     two.clone().sum(two.clone().negative()),
//!     RealAlgebraic::zero()
//! );
//!
//! let sum = two.sum(three);
//! assert_eq!(sum.degree(), 4);
//! assert!(sum > "3".parse::<RealAlgebraic>().unwrap());
//! ```
//!
//! The real roots of a rational polynomial, ordered, which is what a
//! solver over the rationals leaves out:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::real_algebraic::RealAlgebraic;
//! use eqn_poly::univariate::Univariate;
//!
//! let f = "x^2 - 2".parse::<Polynomial<(QAdd, QMul)>>().unwrap();
//! let roots = RealAlgebraic::roots_of(&Univariate::try_from(f).unwrap());
//!
//! assert_eq!(roots.len(), 2);
//! assert!(roots[0] < roots[1]);
//! assert_eq!(roots[0].clone().negative(), roots[1]);
//! ```
//!
//! # See also
//!
//! - [`crate::algebraic`]: the complex roots, built from pairs of real
//!   algebraic numbers.
//! - [`crate::factor`]: the factoring of the minimal polynomials.
//! - [`crate::solver`]: roots that lie in the coefficient ring, and so the
//!   reason these numbers are needed.
//! - [`crate::constant_coefficients`], [`crate::integration`]: callers that
//!   complete their answers with roots found here.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg};
use std::str::FromStr;

use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::field::{Field, SquareRoot};
use eqn_algebra::number::{Q, QAdd, QMul, ZAdd, ZMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::quotient::Quotient;
use eqn_core::set::{Set, Z};
use eqn_core::symbol::Symbol;
use eqn_parser::{Assoc, Ast, FromAst, FromLiteral, Grammar, ParseError, Role, ToAst};

use crate::Polynomial;
use crate::arithmetic::Arithmetic;
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Integers = (ZAdd, ZMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;

// ================================================================================
// Rational intervals
// ================================================================================

/// A closed interval with rational endpoints that holds exactly one real
/// root of the irreducible polynomial `minimal`, which changes sign on
/// it; a single point for a rational number.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Enclosure {
    minimal: Univariate<Rationals>,
    lower: Q,
    upper: Q,
}

impl Enclosure {
    /// `a - b`.
    fn difference(a: &Q, b: &Q) -> Q {
        Rationals::add(a.clone(), Rationals::negate(b.clone()))
    }

    /// The sign of `a`, as its order against zero.
    fn sign(a: &Q) -> Ordering {
        a.representative().numerator().cmp(&Z::from(0))
    }

    /// The order of `a` and `b`.
    fn order(a: &Q, b: &Q) -> Ordering {
        Self::sign(&Self::difference(a, b))
    }

    /// The midpoint of `a` and `b`.
    fn midpoint(a: &Q, b: &Q) -> Q {
        let half = Rationals::invert(Rationals::from_usize(2));
        Rationals::multiply(Rationals::add(a.clone(), b.clone()), half)
    }

    /// The same root in an interval of half the width.
    fn refine(&mut self) {
        if self.lower == self.upper {
            return;
        }
        let middle = Self::midpoint(&self.lower, &self.upper);
        let at_lower = Self::sign(&self.minimal.eval(self.lower.clone()));
        let at_middle = Self::sign(&self.minimal.eval(middle.clone()));
        // NOTE: an irreducible polynomial of degree above one has no
        // rational root, so neither sign is zero.
        match at_lower == at_middle {
            true => self.lower = middle,
            false => self.upper = middle,
        }
    }

    /// Whether the interval meets `[lower, upper]`.
    fn meets(&self, lower: &Q, upper: &Q) -> bool {
        Self::order(&self.lower, upper).is_le() && Self::order(lower, &self.upper).is_le()
    }

    /// `[a + b]` for `a` in `self` and `b` in `other`.
    fn sum(&self, other: &Self) -> (Q, Q) {
        (
            Rationals::add(self.lower.clone(), other.lower.clone()),
            Rationals::add(self.upper.clone(), other.upper.clone()),
        )
    }

    /// `[a b]` for `a` in `self` and `b` in `other`.
    fn product(&self, other: &Self) -> (Q, Q) {
        let corners = [
            Rationals::multiply(self.lower.clone(), other.lower.clone()),
            Rationals::multiply(self.lower.clone(), other.upper.clone()),
            Rationals::multiply(self.upper.clone(), other.lower.clone()),
            Rationals::multiply(self.upper.clone(), other.upper.clone()),
        ];
        let least = corners
            .iter()
            .min_by(|a, b| Self::order(a, b))
            .expect("four corners");
        let greatest = corners
            .iter()
            .max_by(|a, b| Self::order(a, b))
            .expect("four corners");
        (least.clone(), greatest.clone())
    }
}

// ================================================================================
// Real algebraic numbers
// ================================================================================

/// A real algebraic number: the real root of the monic irreducible
/// polynomial `minimal` over the rationals that comes at the place
/// `index`, counted from zero, among its real roots in increasing order.
/// The two determine the number and are determined by it, so equality of
/// values is equality of numbers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RealAlgebraic {
    minimal: Univariate<Rationals>,
    index: usize,
}

impl Set for RealAlgebraic {}

impl From<Q> for RealAlgebraic {
    fn from(q: Q) -> Self {
        Self {
            minimal: Univariate::new(vec![Rationals::negate(q), Rationals::one()]),
            index: 0,
        }
    }
}

impl RealAlgebraic {
    /// Zero.
    pub fn zero() -> Self {
        Self::from(Rationals::zero())
    }

    /// One.
    pub fn one() -> Self {
        Self::from(Rationals::one())
    }

    /// The minimal polynomial: the monic polynomial of least degree over
    /// the rationals with this number as a root.
    pub const fn minimal_polynomial(&self) -> &Univariate<Rationals> {
        &self.minimal
    }

    /// The degree of the number over the rationals.
    pub fn degree(&self) -> usize {
        self.minimal
            .degree()
            .expect("a minimal polynomial is not zero")
    }

    /// The number as a rational, when its degree is one.
    pub fn as_rational(&self) -> Option<Q> {
        match self.minimal.coefficients() {
            [constant, _] => Some(Rationals::negate(constant.clone())),
            _ => None,
        }
    }

    /// The Sturm sequence of the square-free `f`: `f`, `f'`, and then
    /// the negated remainders.
    fn sturm_sequence(f: &Univariate<Rationals>) -> Vec<Univariate<Rationals>> {
        let mut sequence = vec![f.clone(), f.clone().derive()];
        while !sequence[sequence.len() - 1].is_zero() {
            let [.., previous, last] = sequence.as_slice() else {
                unreachable!("the sequence starts with two members");
            };
            let next = -(previous.clone() % last);
            sequence.push(next);
        }
        sequence.pop();
        sequence
    }

    /// The number of sign changes of the sequence at `point`, zeros left
    /// out.
    fn variations(sequence: &[Univariate<Rationals>], point: &Q) -> usize {
        let signs: Vec<Ordering> = sequence
            .iter()
            .map(|f| Enclosure::sign(&f.eval(point.clone())))
            .filter(|sign| sign.is_ne())
            .collect();
        signs.windows(2).filter(|pair| pair[0] != pair[1]).count()
    }

    /// Isolating intervals of the real roots of `minimal`, irreducible of
    /// degree above one, in `(lower, upper]`, in increasing order. The
    /// counts are the variations at the endpoints.
    fn isolated(
        sequence: &[Univariate<Rationals>],
        (lower, below): (Q, usize),
        (upper, above): (Q, usize),
        found: &mut Vec<(Q, Q)>,
    ) {
        match below - above {
            0 => {}
            1 => found.push((lower, upper)),
            _ => {
                let middle = Enclosure::midpoint(&lower, &upper);
                let between = Self::variations(sequence, &middle);
                Self::isolated(sequence, (lower, below), (middle.clone(), between), found);
                Self::isolated(sequence, (middle, between), (upper, above), found);
            }
        }
    }

    /// The enclosures of the real roots of the monic irreducible
    /// `minimal`, in increasing order.
    fn enclosures(minimal: &Univariate<Rationals>) -> Vec<Enclosure> {
        if let [constant, _] = minimal.coefficients() {
            let root = Rationals::negate(constant.clone());
            return vec![Enclosure {
                minimal: minimal.clone(),
                lower: root.clone(),
                upper: root,
            }];
        }
        // NOTE: Cauchy's bound: every root of a monic polynomial is
        // below one plus the sum of the absolute values of its other
        // coefficients.
        let bound = minimal
            .coefficients()
            .iter()
            .map(|c| match Enclosure::sign(c) {
                Ordering::Less => Rationals::negate(c.clone()),
                _ => c.clone(),
            })
            .fold(Rationals::zero(), Rationals::add);
        let sequence = Self::sturm_sequence(minimal);
        let lower = Rationals::negate(bound.clone());
        let below = Self::variations(&sequence, &lower);
        let above = Self::variations(&sequence, &bound);
        let mut found = Vec::new();
        Self::isolated(&sequence, (lower, below), (bound, above), &mut found);
        found
            .into_iter()
            .map(|(lower, upper)| Enclosure {
                minimal: minimal.clone(),
                lower,
                upper,
            })
            .collect()
    }

    /// An interval that holds this number and no other real root of its
    /// minimal polynomial.
    fn enclosure(&self) -> Enclosure {
        Self::enclosures(&self.minimal).swap_remove(self.index)
    }

    /// The real roots of the monic irreducible `minimal`, in increasing
    /// order.
    fn roots_of_irreducible(minimal: &Univariate<Rationals>) -> Vec<Self> {
        (0..Self::enclosures(minimal).len())
            .map(|index| Self {
                minimal: minimal.clone(),
                index,
            })
            .collect()
    }

    /// The distinct real roots of `f`, in increasing order.
    ///
    /// # Panics
    ///
    /// Panics if `f` is zero.
    pub fn roots_of(f: &Univariate<Rationals>) -> Vec<Self> {
        let mut roots: Vec<Self> = Polynomials::factor(f.clone())
            .factors
            .iter()
            .flat_map(|(factor, _)| Self::roots_of_irreducible(factor))
            .collect();
        roots.sort();
        roots
    }

    /// The distinct real roots of `f` with their multiplicities, in the
    /// order of `roots_of`.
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

    /// The root of `f` in the interval that `enclose` returns, which
    /// holds one and shrinks to it as the enclosures it is given are
    /// refined.
    fn selected(
        f: &Univariate<Rationals>,
        mut operands: Vec<Enclosure>,
        enclose: impl Fn(&[Enclosure]) -> Option<(Q, Q)>,
    ) -> Self {
        let mut candidates: Vec<(Self, Enclosure)> = Polynomials::factor(f.clone())
            .factors
            .iter()
            .flat_map(|(factor, _)| Self::roots_of_irreducible(factor))
            .map(|root| {
                let enclosure = root.enclosure();
                (root, enclosure)
            })
            .collect();
        loop {
            if let Some((lower, upper)) = enclose(&operands) {
                candidates.retain(|(_, enclosure)| enclosure.meets(&lower, &upper));
                if let [(root, _)] = candidates.as_slice() {
                    return root.clone();
                }
            }
            operands.iter_mut().for_each(Enclosure::refine);
            candidates.iter_mut().for_each(|(_, e)| e.refine());
        }
    }

    /// An interval with rational endpoints that holds the number and is
    /// no wider than `width`, which is positive.
    pub fn approximation(&self, width: &Q) -> (Q, Q) {
        let mut enclosure = self.enclosure();
        while Enclosure::order(
            &Enclosure::difference(&enclosure.upper, &enclosure.lower),
            width,
        )
        .is_gt()
        {
            enclosure.refine();
        }
        (enclosure.lower, enclosure.upper)
    }

    /// The nonnegative square root, or `None` for a negative number.
    pub fn square_root(&self) -> Option<Self> {
        if self.sign().is_lt() {
            return None;
        }
        // NOTE: a square root of a root of `m` is a root of `m(x^2)`.
        let spread: Vec<Q> = self
            .minimal
            .coefficients()
            .iter()
            .enumerate()
            .flat_map(|(k, c)| match k {
                0 => vec![c.clone()],
                _ => vec![Rationals::zero(), c.clone()],
            })
            .collect();
        let root = Self::roots_of(&Univariate::new(spread))
            .into_iter()
            .find(|w| w.sign().is_ge() && w.clone() * w.clone() == *self)
            .expect("a nonnegative real algebraic number has a square root");
        Some(root)
    }

    /// The sign, as the order against zero.
    pub fn sign(&self) -> Ordering {
        if let Some(q) = self.as_rational() {
            return Enclosure::sign(&q);
        }
        // NOTE: the number is irrational, so the interval ends up on one
        // side of zero.
        let mut enclosure = self.enclosure();
        loop {
            if Enclosure::sign(&enclosure.lower).is_ge() {
                return Ordering::Greater;
            }
            if Enclosure::sign(&enclosure.upper).is_le() {
                return Ordering::Less;
            }
            enclosure.refine();
        }
    }

    /// `p(x - y)` or `y^n p(x / y)` for the polynomial `p` of degree
    /// `n`, as a polynomial in the symbols `x` and `y`.
    fn twisted(p: &Univariate<Rationals>, product: bool) -> Polynomial<Rationals> {
        let x = Polynomial::from(Symbol::new("x"));
        let y = Polynomial::from(Symbol::new("y"));
        let step = match product {
            true => x.clone(),
            false => x + -y.clone(),
        };
        // NOTE: Horner's rule; for the product, the coefficient of
        // `x^i` also takes `y^{n - i}`.
        let mut scale = Polynomial::one();
        let mut terms = Vec::new();
        for c in p.coefficients().iter().rev() {
            terms.push(Polynomial::constant(c.clone()) * scale.clone());
            if product {
                scale = scale * y.clone();
            }
        }
        // NOTE: `terms` runs from the leading coefficient down, the
        // `k`-th scaled by `y^k`, which is `y^{n - i}` for `i = n - k`.
        terms
            .into_iter()
            .fold(Polynomial::zero(), |sum, term| sum * step.clone() + term)
    }

    /// A polynomial with `a \circ b` as a root for all roots `a` of `p`
    /// and `b` of `q`, where `\circ` is the product or the sum: the
    /// resultant in `y` of the twisted `p` and `q(y)`.
    fn combined(
        p: &Univariate<Rationals>,
        q: &Univariate<Rationals>,
        product: bool,
    ) -> Univariate<Rationals> {
        let y = Symbol::new("y");
        let in_y = q
            .coefficients()
            .iter()
            .rev()
            .fold(Polynomial::zero(), |sum, c| {
                sum * Polynomial::from(y.clone()) + Polynomial::constant(c.clone())
            });
        let resultant = Self::twisted(p, product).resultant(in_y, &y);
        Univariate::try_from(resultant).expect("the resultant is a polynomial in one symbol")
    }

    /// `self + other`.
    pub fn sum(self, other: Self) -> Self {
        let f = Self::combined(&self.minimal, &other.minimal, false);
        Self::selected(&f, vec![self.enclosure(), other.enclosure()], |e| {
            Some(e[0].sum(&e[1]))
        })
    }

    /// `-self`.
    pub fn negative(self) -> Self {
        let mut sign = Rationals::one();
        let mirrored = self
            .minimal
            .coefficients()
            .iter()
            .map(|c| {
                let term = Rationals::multiply(sign.clone(), c.clone());
                sign = Rationals::negate(sign.clone());
                term
            })
            .collect();
        let minimal = Univariate::new(mirrored).monic();
        let count = Self::enclosures(&minimal).len();
        Self {
            minimal,
            index: count - 1 - self.index,
        }
    }

    /// `self \cdot other`.
    pub fn product(self, other: Self) -> Self {
        if self == Self::zero() || other == Self::zero() {
            return Self::zero();
        }
        let f = Self::combined(&self.minimal, &other.minimal, true);
        Self::selected(&f, vec![self.enclosure(), other.enclosure()], |e| {
            Some(e[0].product(&e[1]))
        })
    }

    /// `1 / self`.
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
        let reversed = self.minimal.coefficients().iter().rev().cloned().collect();
        let f = Univariate::new(reversed).monic();
        Some(Self::selected(&f, vec![self.enclosure()], |e| {
            // NOTE: the reciprocal is monotone on an interval away from
            // zero.
            let apart = Enclosure::sign(&e[0].lower) == Enclosure::sign(&e[0].upper)
                && Enclosure::sign(&e[0].lower).is_ne();
            apart.then(|| {
                (
                    Rationals::invert(e[0].upper.clone()),
                    Rationals::invert(e[0].lower.clone()),
                )
            })
        }))
    }
}

/// The order of the real numbers.
impl Ord for RealAlgebraic {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        // NOTE: distinct numbers end up in disjoint intervals.
        let (mut a, mut b) = (self.enclosure(), other.enclosure());
        loop {
            if Enclosure::order(&a.upper, &b.lower).is_lt() {
                return Ordering::Less;
            }
            if Enclosure::order(&b.upper, &a.lower).is_lt() {
                return Ordering::Greater;
            }
            a.refine();
            b.refine();
        }
    }
}

impl PartialOrd for RealAlgebraic {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl RealAlgebraic {
    /// `(p, k, d)` with `self = p + k \sqrt{d}` and `d` a square-free
    /// integer above one, for a number of degree two.
    fn radical_form(&self) -> Option<(Q, Q, Z)> {
        let [c, b, _] = self.minimal.coefficients() else {
            return None;
        };
        // NOTE: the roots of `x^2 + b x + c` are `-b/2 \mp \sqrt{b^2 - 4c}/2`
        // in increasing order, and `\sqrt{n/m} = s \sqrt{d} / |m|` for
        // `n m = s^2 d`.
        let half = Rationals::invert(Rationals::from_usize(2));
        let discriminant = Rationals::add(
            Rationals::multiply(b.clone(), b.clone()),
            Rationals::negate(Rationals::multiply(Rationals::from_usize(4), c.clone())),
        );
        let fraction = discriminant.representative();
        let radicand = fraction.numerator() * fraction.denominator();
        let mut outside = Z::from(1);
        let mut inside = Z::from(1);
        for (prime, exponent) in Integers::factor(radicand).factors {
            for _ in 0..exponent.get() / 2 {
                outside *= &prime;
            }
            if exponent.get() % 2 == 1 {
                inside *= &prime;
            }
        }
        let scale = Quotient::new(Fraction::new(
            outside,
            Z::from(2) * Z::from(fraction.denominator().magnitude().clone()),
        ));
        let coefficient = match self.index {
            0 => Rationals::negate(scale),
            _ => scale,
        };
        Some((
            Rationals::negate(Rationals::multiply(b.clone(), half)),
            coefficient,
            inside,
        ))
    }
}

/// A rational as its literal, a number of degree two as
/// `p + k*sqrt(d)`, and any other as `RootOf(f, k)`: the real root of
/// index `k`, from zero in increasing order, of its minimal polynomial `f`.
impl ToAst for RealAlgebraic {
    fn notation() -> anyhow::Result<Grammar> {
        Univariate::<Rationals>::notation()?
            .infix(Rationals::DIV_SYMBOL, 2, Assoc::Left)?
            .role(Rationals::DIV_SYMBOL, Role::Quotient)
    }

    fn to_ast(&self) -> Ast {
        if let Some(q) = self.as_rational() {
            return Ast::literal_of(&q, "-");
        }
        let Some((shift, coefficient, radicand)) = self.radical_form() else {
            return Ast::Call(
                "RootOf".to_owned(),
                vec![self.minimal.to_ast(), Ast::Number(self.index.to_string())],
            );
        };
        let radical = Ast::Call("sqrt".to_owned(), vec![Ast::Number(radicand.to_string())]);
        let negative = Enclosure::sign(&coefficient).is_lt();
        let magnitude = match negative {
            true => Rationals::negate(coefficient.clone()),
            false => coefficient.clone(),
        };
        let unscaled = magnitude == Rationals::one();
        let term = match unscaled {
            true => radical.clone(),
            false => Ast::infix("*", Ast::literal_of(&magnitude, "-"), radical.clone()),
        };
        // NOTE: the negation binds tighter than the product, so a negative
        // multiple carries its sign on the coefficient: `-2*sqrt(3)`.
        match (shift == Rationals::zero(), negative) {
            (true, true) if unscaled => Ast::prefixed("-", radical),
            (true, true) => Ast::infix("*", Ast::literal_of(&coefficient, "-"), radical),
            (true, false) => term,
            (false, true) => Ast::infix("-", Ast::literal_of(&shift, "-"), term),
            (false, false) => Ast::infix("+", Ast::literal_of(&shift, "-"), term),
        }
    }
}

/// The syntax of [`ToAst`]: `3/4`, `1/2 + 1/2*sqrt(5)`, `RootOf(x^3 - 2, 0)`.
impl fmt::Display for RealAlgebraic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

// ================================================================================
// Reading
// ================================================================================

/// The rational functions in `x` over the rationals, written as
/// arithmetic of rational literals and `x`.
impl Arithmetic for Functions {
    fn constant(ast: Ast) -> Result<Frac<Polynomials>, ParseError> {
        let polynomial = match ast {
            Ast::Number(text) => Univariate::constant(Q::from_literal(&text)?),
            Ast::Ident(name) if name == "x" => {
                Univariate::new(vec![Rationals::zero(), Rationals::one()])
            }
            ast => {
                return Err(ParseError::new(format!(
                    "`{ast}` is not part of a polynomial in `x`"
                )));
            }
        };
        Ok(Quotient::new(Fraction::integral(polynomial)))
    }
}

impl RealAlgebraic {
    /// The polynomial in `x` over the rationals that `ast` evaluates to.
    fn polynomial(ast: Ast) -> Result<Univariate<Rationals>, ParseError> {
        let source = ast.to_string();
        let function = Functions::value(ast)?;
        let fraction = function.representative();
        match fraction.denominator() == &Univariate::one() {
            true => Ok(fraction.numerator().clone()),
            false => Err(ParseError::new(format!("`{source}` is not a polynomial"))),
        }
    }

    /// `RootOf(f, k)`: the real root of index `k`, from zero in increasing
    /// order, among the distinct real roots of the nonzero polynomial `f`.
    fn indexed_root(arguments: Vec<Ast>) -> Result<Self, ParseError> {
        let [polynomial, index] = <[Ast; 2]>::try_from(arguments)
            .map_err(|_| ParseError::new("`RootOf` takes a polynomial and an index"))?;
        let index = index
            .integer(Rationals::SUB_SYMBOL)
            .and_then(|k| usize::try_from(k).ok())
            .ok_or_else(|| {
                ParseError::new(format!(
                    "the index of a root must be a natural number literal, found `{index}`"
                ))
            })?;
        let polynomial = Self::polynomial(polynomial)?;
        if polynomial.is_zero() {
            return Err(ParseError::new(
                "every number is a root of the zero polynomial",
            ));
        }
        let mut roots = Self::roots_of(&polynomial);
        match index < roots.len() {
            true => Ok(roots.swap_remove(index)),
            false => Err(ParseError::new(format!(
                "`{polynomial}` has no real root of index {index}"
            ))),
        }
    }
}

/// The constants are the rational literals, `sqrt(a)` for a nonnegative
/// number `a`, and `RootOf(f, k)`.
impl Arithmetic for RealAlgebraicNumbers {
    fn constant(ast: Ast) -> Result<RealAlgebraic, ParseError> {
        match ast {
            Ast::Number(text) => Q::from_literal(&text).map(RealAlgebraic::from),
            Ast::Call(name, arguments) if name == "RootOf" => {
                RealAlgebraic::indexed_root(arguments)
            }
            Ast::Call(name, arguments) if name == "sqrt" => {
                let radicand = Self::value(Self::sole_argument(&name, arguments)?)?;
                radicand
                    .square_root()
                    .ok_or_else(|| ParseError::new("a negative number has no real square root"))
            }
            Ast::Call(name, _) => Err(ParseError::new(format!("unknown function `{name}`"))),
            ast => Err(ParseError::new(format!("unknown constant `{ast}`"))),
        }
    }
}

/// The notation of [`ToAst`] read as arithmetic: rational literals,
/// `sqrt(a)` and `RootOf(f, k)`, combined by sums, differences, products,
/// quotients and integer powers. The polynomial `f` of `RootOf` is any
/// nonzero polynomial in `x` over the rationals, and `k` counts its
/// distinct real roots from zero in increasing order.
impl FromAst for RealAlgebraic {
    fn grammar() -> anyhow::Result<Grammar> {
        Self::notation()
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        RealAlgebraicNumbers::value(ast)
    }
}

/// Reads what [`Display`](fmt::Display) writes back to the same number.
impl FromStr for RealAlgebraic {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

impl Add for RealAlgebraic {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.sum(rhs)
    }
}

impl Neg for RealAlgebraic {
    type Output = Self;

    fn neg(self) -> Self {
        self.negative()
    }
}

impl Mul for RealAlgebraic {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        self.product(rhs)
    }
}

// ================================================================================
// The field
// ================================================================================

/// Addition of real algebraic numbers.
#[derive(BinaryOperator)]
#[operator(
    domain = RealAlgebraic,
    symbol = "+",
    apply = RealAlgebraic::sum,
    identity = RealAlgebraic::zero(),
    inverse = RealAlgebraic::negative,
    inverse_symbol = "-",
    associative,
    commutative
)]
pub struct RealAlgebraicAdd;

/// Multiplication of real algebraic numbers.
#[derive(BinaryOperator)]
#[operator(
    domain = RealAlgebraic,
    symbol = "*",
    apply = RealAlgebraic::product,
    identity = RealAlgebraic::one(),
    inverse = RealAlgebraic::reciprocal,
    inverse_symbol = "/",
    associative,
    commutative
)]
pub struct RealAlgebraicMul;

/// The field of real algebraic numbers.
pub type RealAlgebraicNumbers = (RealAlgebraicAdd, RealAlgebraicMul);

/// The nonnegative square root of a nonnegative real algebraic number, which
/// is again real algebraic.
impl SquareRoot for RealAlgebraic {
    fn square_root(&self) -> Option<RealAlgebraic> {
        RealAlgebraic::square_root(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type R = RealAlgebraicNumbers;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn rational(numerator: i64, denominator: i64) -> RealAlgebraic {
        let fraction = Fraction::new(Z::from(numerator), Z::from(denominator));
        RealAlgebraic::from(Quotient::new(fraction))
    }

    /// The greatest real root of the polynomial.
    fn greatest_root(src: &str) -> RealAlgebraic {
        RealAlgebraic::roots_of(&over_q(src)).pop().unwrap()
    }

    fn samples() -> Vec<RealAlgebraic> {
        vec![
            rational(0, 1),
            rational(1, 1),
            rational(-7, 3),
            greatest_root("x^2 - 2"),
            -greatest_root("x^2 - 2"),
            greatest_root("x^2 - 3"),
            greatest_root("x^2 - x - 1"),
        ]
    }

    #[test]
    fn the_real_roots_of_a_polynomial_come_in_increasing_order() {
        let roots = RealAlgebraic::roots_of(&over_q("(x^2 - 2) * (x - 1) * (x^2 + 1) * (x^3 - 2)"));
        assert_eq!(roots.len(), 4);
        assert!(roots.windows(2).all(|pair| pair[0] < pair[1]));
        assert_eq!(roots[1], rational(1, 1));
        assert_eq!(roots[2].minimal_polynomial(), &over_q("x^3 - 2"));
        assert_eq!(roots[3].minimal_polynomial(), &over_q("x^2 - 2"));
    }

    #[test]
    fn a_repeated_root_is_listed_once() {
        assert_eq!(
            RealAlgebraic::roots_of(&over_q("(x^2 - 2)^3 * x^2")).len(),
            3
        );
    }

    #[test]
    fn the_square_root_of_two_squares_to_two() {
        let root = greatest_root("x^2 - 2");
        assert_eq!(root.clone() * root.clone(), rational(2, 1));
        assert_eq!(root.clone() + -root.clone(), rational(0, 1));
        assert_eq!(root.clone() * root.clone().reciprocal(), rational(1, 1));
        assert_eq!(root.clone().reciprocal() + root.clone().reciprocal(), root);
    }

    #[test]
    fn the_sum_of_two_square_roots_has_degree_four() {
        let sum = greatest_root("x^2 - 2") + greatest_root("x^2 - 3");
        assert_eq!(sum.minimal_polynomial(), &over_q("x^4 - 10*x^2 + 1"));
        assert_eq!(sum.degree(), 4);
        // NOTE: `(\sqrt{2} + \sqrt{3})^2 = 5 + 2 \sqrt{6}`.
        let six = greatest_root("x^2 - 6");
        assert_eq!(sum.clone() * sum, rational(5, 1) + rational(2, 1) * six);
    }

    #[test]
    fn the_golden_ratio_is_one_more_than_its_reciprocal() {
        let phi = greatest_root("x^2 - x - 1");
        assert_eq!(phi.clone().reciprocal() + rational(1, 1), phi);
    }

    #[test]
    fn addition_and_multiplication_are_associative_and_commutative() {
        let samples = samples();
        for a in &samples {
            for b in &samples {
                assert_eq!(a.clone() + b.clone(), b.clone() + a.clone());
                assert_eq!(a.clone() * b.clone(), b.clone() * a.clone());
                for c in &samples[2..5] {
                    assert_eq!(
                        (a.clone() + b.clone()) + c.clone(),
                        a.clone() + (b.clone() + c.clone())
                    );
                    assert_eq!(
                        (a.clone() * b.clone()) * c.clone(),
                        a.clone() * (b.clone() * c.clone())
                    );
                }
            }
        }
    }

    #[test]
    fn multiplication_distributes_over_addition() {
        let samples = samples();
        for a in &samples[2..] {
            for b in &samples {
                for c in &samples[3..6] {
                    assert_eq!(
                        a.clone() * (b.clone() + c.clone()),
                        a.clone() * b.clone() + a.clone() * c.clone()
                    );
                }
            }
        }
    }

    #[test]
    fn every_number_has_a_negative_and_every_nonzero_number_a_reciprocal() {
        for a in samples() {
            assert_eq!(R::add(a.clone(), R::negate(a.clone())), R::zero());
            if a != R::zero() {
                assert_eq!(R::multiply(a.clone(), R::invert(a.clone())), R::one());
            }
        }
    }

    #[test]
    fn the_order_is_total_and_compatible_with_the_operations() {
        let samples = samples();
        for a in &samples {
            for b in &samples {
                assert_eq!(a.cmp(b), b.cmp(a).reverse());
                assert_eq!(a.cmp(b).is_eq(), a == b);
                for c in &samples[3..5] {
                    assert_eq!(
                        (a.clone() + c.clone()).cmp(&(b.clone() + c.clone())),
                        a.cmp(b)
                    );
                }
                if a.sign().is_gt() && b.sign().is_gt() {
                    assert!((a.clone() * b.clone()).sign().is_gt());
                }
            }
        }
    }

    #[test]
    fn the_sign_is_the_order_against_zero() {
        for a in samples() {
            assert_eq!(a.sign(), a.cmp(&rational(0, 1)));
        }
    }

    #[test]
    fn an_approximation_encloses_the_number_within_the_width() {
        let root = greatest_root("x^2 - 2");
        let width = Quotient::new(Fraction::new(Z::from(1), Z::from(1000)));
        let (lower, upper) = root.approximation(&width);
        assert!(
            RealAlgebraic::from(lower.clone()) < root && root < RealAlgebraic::from(upper.clone())
        );
        assert!(Enclosure::order(&Enclosure::difference(&upper, &lower), &width).is_le());
        // NOTE: `1.414 < \sqrt{2} < 1.416`.
        assert!(rational(1414, 1000) < root && root < rational(1416, 1000));
    }

    #[test]
    fn a_rational_is_recovered_from_a_number_of_degree_one() {
        assert_eq!(rational(-7, 3).as_rational(), rational(-7, 3).as_rational());
        assert!(rational(-7, 3).as_rational().is_some());
        assert_eq!(greatest_root("x^2 - 2").as_rational(), None);
    }

    #[test]
    #[should_panic(expected = "zero has no reciprocal")]
    fn zero_has_no_reciprocal() {
        rational(0, 1).reciprocal();
    }

    /// `f(z)` by Horner's rule.
    fn value(f: &Univariate<Rationals>, z: &RealAlgebraic) -> RealAlgebraic {
        f.coefficients()
            .iter()
            .rev()
            .fold(RealAlgebraic::zero(), |sum, c| {
                sum * z.clone() + RealAlgebraic::from(c.clone())
            })
    }

    #[test]
    fn a_root_of_multiplicity_m_annihilates_exactly_the_first_m_derivatives() {
        for src in [
            "x^2 * (x^2 - 2)^3",
            "(x^3 - 2)^2 * (x - 1)",
            "(x^2 + 1)^2 * (x^2 + x + 1)",
        ] {
            let f = over_q(src);
            let roots = RealAlgebraic::roots_with_multiplicities_of(&f);
            for (root, multiplicity) in &roots {
                let mut derived = f.clone();
                for _ in 0..*multiplicity {
                    assert_eq!(value(&derived, root), RealAlgebraic::zero(), "{src}");
                    derived = derived.derive();
                }
                assert_ne!(value(&derived, root), RealAlgebraic::zero(), "{src}");
            }
        }
    }

    #[test]
    fn a_number_of_degree_two_is_its_radical_form() {
        for src in [
            "x^2 - 2",
            "x^2 - x - 1",
            "x^2 - 12",
            "9 x^2 - 6 x - 1",
            "2 x^2 - 1",
        ] {
            for root in RealAlgebraic::roots_of(&over_q(src)) {
                let (shift, coefficient, radicand) = root.radical_form().unwrap();
                let square = over_q("x^2")
                    + Univariate::constant(Rationals::negate(Quotient::new(Fraction::integral(
                        radicand,
                    ))));
                let radical = RealAlgebraic::roots_of(&square).pop().unwrap();
                let rebuilt =
                    RealAlgebraic::from(shift) + RealAlgebraic::from(coefficient) * radical;
                assert_eq!(rebuilt, root, "{src}");
            }
        }
    }

    #[test]
    fn real_algebraic_numbers_print_as_literals_radicals_and_indexed_roots() {
        assert_eq!(rational(-3, 4).to_string(), "-3/4");
        let printed = |src: &str| {
            RealAlgebraic::roots_of(&over_q(src))
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
        };
        assert_eq!(printed("x^2 - 2"), ["-sqrt(2)", "sqrt(2)"]);
        assert_eq!(printed("x^2 - 12"), ["-2*sqrt(3)", "2*sqrt(3)"]);
        assert_eq!(
            printed("x^2 - x - 1"),
            ["1/2 - 1/2*sqrt(5)", "1/2 + 1/2*sqrt(5)"]
        );
        assert_eq!(printed("x^3 - 2"), ["RootOf(x^3 - 2, 0)"]);
    }

    #[test]
    fn the_square_root_of_a_nonnegative_number_squares_back_to_it() {
        let numbers = [rational(0, 1), rational(9, 4), rational(2, 1)]
            .into_iter()
            .chain(RealAlgebraic::roots_of(&over_q("x^2 - x - 1")).pop())
            .chain(RealAlgebraic::roots_of(&over_q("x^3 - 2")));
        for a in numbers {
            let root = a.square_root().unwrap();
            assert!(root.sign().is_ge(), "{a}");
            assert_eq!(root.clone() * root, a, "{a}");
        }
    }

    fn read(src: &str) -> RealAlgebraic {
        src.parse().unwrap()
    }

    fn error(src: &str) -> ParseError {
        src.parse::<RealAlgebraic>()
            .unwrap_err()
            .downcast()
            .unwrap()
    }

    #[test]
    fn a_printed_number_is_read_back_as_the_same_number() {
        let numbers = samples()
            .into_iter()
            .chain(RealAlgebraic::roots_of(&over_q(
                "(x^3 - 2) * (2 x^3 - 1) * (9 x^2 - 6 x - 1) * (x^5 - x - 1)",
            )))
            .chain([greatest_root("x^2 - 2") + greatest_root("x^2 - 3")]);
        for a in numbers {
            assert_eq!(read(&a.to_string()), a, "{a}");
            assert_eq!(RealAlgebraic::from_ast(a.to_ast()), Ok(a));
        }
    }

    #[test]
    fn arithmetic_notation_is_read_by_the_field_operations() {
        let two = || greatest_root("x^2 - 2");
        let three = || greatest_root("x^2 - 3");
        for (src, number) in [
            ("sqrt(2) + sqrt(3)", two() + three()),
            ("sqrt(2) - sqrt(3)", two() + -three()),
            ("sqrt(2) * sqrt(3)", two() * three()),
            ("sqrt(2) / sqrt(3)", two() * three().reciprocal()),
            ("-sqrt(2)", -two()),
            ("2 sqrt(3)", rational(2, 1) * three()),
            ("(1 + sqrt(2))^2", rational(3, 1) + rational(2, 1) * two()),
            ("sqrt(2)^-3", rational(1, 4) * two()),
            ("sqrt(3)^0", rational(1, 1)),
            ("1 - 2 - 3/4/3", rational(-5, 4)),
        ] {
            assert_eq!(read(src), number, "{src}");
        }
    }

    #[test]
    fn a_square_root_is_read_as_the_nonnegative_root() {
        assert_eq!(read("sqrt(9/4)"), rational(3, 2));
        assert_eq!(read("sqrt(8)"), rational(2, 1) * greatest_root("x^2 - 2"));
        let nested = read("sqrt(1 + sqrt(2))");
        assert!(nested.sign().is_gt());
        assert_eq!(
            nested.clone() * nested,
            rational(1, 1) + greatest_root("x^2 - 2")
        );
    }

    #[test]
    fn an_indexed_root_counts_the_distinct_real_roots_in_increasing_order() {
        let f = "(x^2 - 2)^2 * (2 x - 1) * (x^2 + 1) * (x^3 - 2)";
        let roots = RealAlgebraic::roots_of(&over_q(f));
        for (index, root) in roots.iter().enumerate() {
            assert_eq!(&read(&format!("RootOf({f}, {index})")), root);
        }
        assert_eq!(
            error("RootOf(x^2 - 2, 2)"),
            ParseError::new("`x^2 - 2` has no real root of index 2")
        );
    }

    #[test]
    fn notation_for_no_real_number_is_rejected() {
        for (src, message) in [
            ("i", "unknown constant `i`"),
            ("sqrt(-1)", "a negative number has no real square root"),
            ("1/(sqrt(2)^2 - 2)", "division by zero"),
            ("0^-1", "division by zero"),
            (
                "2^sqrt(2)",
                "exponent must be an integer literal, found `sqrt(2)`",
            ),
            ("log(2)", "unknown function `log`"),
            ("sqrt(2, 3)", "`sqrt` takes one argument"),
            (
                "RootOf(x^3 - 2)",
                "`RootOf` takes a polynomial and an index",
            ),
            (
                "RootOf(x^3 - 2, -1)",
                "the index of a root must be a natural number literal, found `-1`",
            ),
            (
                "RootOf(x^2 + 1, 0)",
                "`x^2 + 1` has no real root of index 0",
            ),
            (
                "RootOf(x - x, 0)",
                "every number is a root of the zero polynomial",
            ),
            (
                "RootOf(x*y - 1, 0)",
                "`y` is not part of a polynomial in `x`",
            ),
            ("RootOf(1/x, 0)", "`1 / x` is not a polynomial"),
        ] {
            assert_eq!(error(src), ParseError::new(message), "{src}");
        }
    }

    #[test]
    fn a_negative_number_has_no_real_square_root() {
        assert_eq!(rational(-1, 1).square_root(), None);
        let negative = RealAlgebraic::roots_of(&over_q("x^2 - 2")).remove(0);
        assert_eq!(negative.square_root(), None);
    }

    #[test]
    fn zero_has_no_checked_reciprocal() {
        assert_eq!(RealAlgebraic::zero().checked_reciprocal(), None);
        let two = rational(2, 1);
        assert_eq!(two.clone().checked_reciprocal(), Some(two.reciprocal()));
    }
}
