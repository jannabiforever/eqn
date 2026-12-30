//! Constructible numbers: the real numbers reached from the rationals by
//! field operations and square roots, held as elements of a tower of
//! quadratic extensions.
//!
//! # Mental model
//!
//! A tower is a list of square roots adjoined one at a time: the first is
//! the root of a positive rational, and each later one is the root of a
//! positive number that already lives in the field built so far, such as
//! `\sqrt{1 + \sqrt{2}}`. Every element of the field the tower spans is a
//! pair `a + b \sqrt{r}`, where `r` is the last radicand and `a` and `b`
//! lie in the field below, so an element is a binary tree of rationals.
//! Adding is adding coordinates, multiplying is the rule for
//! `(a + b \sqrt{r})(c + d \sqrt{r})`, and inverting divides by the norm
//! `a^2 - b^2 r`, which lies one level down.
//!
//! These are the numbers a straightedge and compass can reach, since a
//! line meets a circle, and two circles meet, in a point whose coordinates
//! are one square root away from the coordinates of the data.
//!
//! # Why this shape
//!
//! A radicand is adjoined only when it is not already a square in the
//! field below. That is what makes `1` and `\sqrt{r}` independent over the
//! lower field, so each element has exactly one pair `(a, b)` and equality
//! is equality of trees. Adjoining a root blindly would leave `\sqrt{4}` as
//! a new symbol that equals `2`, and no comparison would be decidable.
//! [`SquareRootTower::square_root`] therefore asks first whether the root
//! is already in the field, which is how `\sqrt{2} \sqrt{3}` and
//! `\sqrt{6}` end up as the same element and `\sqrt{3 + 2 \sqrt{2}}` as
//! `1 + \sqrt{2}`.
//!
//! The degree of an element over the rationals divides `2^n` for a tower
//! of `n` roots, and the arithmetic touches only the levels the operands
//! use. A real algebraic number in [`crate::real_algebraic`] is instead
//! named by a minimal polynomial and pays a resultant and a factorization
//! for every operation, so the tower is the representation to use for as
//! long as the numbers stay constructible.
//!
//! The tower is a value, shared by its elements. Elements of one tower can
//! be combined, and elements of two towers cannot: their levels name
//! different roots. Rational elements belong to no tower in particular.
//!
//! # Examples
//!
//! Roots that are already in the field are found, not adjoined:
//!
//! ```
//! use eqn_poly::constructible::{Constructible, SquareRootTower};
//!
//! let tower = SquareRootTower::new();
//! let two = Constructible::from(2);
//! let three = Constructible::from(3);
//!
//! let root_two = tower.square_root(&two).unwrap();
//! let root_three = tower.square_root(&three).unwrap();
//! let root_six = tower.square_root(&Constructible::from(6)).unwrap();
//!
//! assert_eq!(root_two.clone().product(root_three), root_six);
//! assert_eq!(tower.depth(), 2);
//! assert_eq!(root_two.clone().product(root_two), two);
//! ```
//!
//! A nested radical that denests:
//!
//! ```
//! use eqn_poly::constructible::{Constructible, SquareRootTower};
//!
//! let tower = SquareRootTower::new();
//! let root_two = tower.square_root(&Constructible::from(2)).unwrap();
//! let radicand = Constructible::from(3).sum(root_two.clone().product(Constructible::from(2)));
//!
//! let denested = tower.square_root(&radicand).unwrap();
//! assert_eq!(denested, Constructible::one().sum(root_two));
//! assert_eq!(tower.depth(), 1);
//! ```
//!
//! Whether a real algebraic number is constructible, and if so, how:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::constructible::SquareRootTower;
//! use eqn_poly::real_algebraic::RealAlgebraic;
//! use eqn_poly::univariate::Univariate;
//!
//! let roots = |text: &str| {
//!     let f = text.parse::<Polynomial<(QAdd, QMul)>>().unwrap();
//!     RealAlgebraic::roots_of(&Univariate::try_from(f).unwrap())
//! };
//!
//! // The golden ratio is a square root away from the rationals.
//! let golden = roots("x^2 - x - 1").pop().unwrap();
//! let tower = SquareRootTower::new();
//! assert_eq!(
//!     tower.construct(&golden).unwrap().to_string(),
//!     "1/2 + 1/2*sqrt(5)"
//! );
//!
//! // Doubling the cube and trisecting 60 degrees are impossible.
//! assert!(!roots("x^3 - 2").pop().unwrap().is_constructible());
//! assert!(!roots("x^3 - 3*x - 1").pop().unwrap().is_constructible());
//! ```
//!
//! # See also
//!
//! - [`crate::real_algebraic`]: the real algebraic numbers, which every
//!   constructible number is, and the conversion back
//!   (`RealAlgebraic::from(&number)`).

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Add, Mul, Neg, Sub};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};

use eqn_algebra::field::fraction::Fraction;
use eqn_algebra::field::ordered::OrderedField;
use eqn_algebra::field::{Field, SquareRoot};
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::quotient::Quotient;
use eqn_core::set::{Set, Z};
use eqn_parser::{Ast, Grammar, Role, ToAst};

use crate::real_algebraic::RealAlgebraic;

type Rationals = (QAdd, QMul);

// ================================================================================
// Values of a tower
// ================================================================================

/// An element of the field of a tower, without the tower: a rational, or
/// `base + coefficient \sqrt{r}` for the radicand `r` of the level.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Value {
    Rational(Q),
    Extended(Box<Extended>),
}

/// `base + coefficient \sqrt{r}` where `r` is the radicand of `level` and
/// `base` and `coefficient` lie in the field of the levels below `level`.
/// The coefficient is never zero, since that value is `base`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Extended {
    level: usize,
    base: Value,
    coefficient: Value,
}

impl Value {
    fn zero() -> Self {
        Self::Rational(Rationals::zero())
    }

    fn one() -> Self {
        Self::Rational(Rationals::one())
    }

    fn is_zero(&self) -> bool {
        matches!(self, Self::Rational(q) if *q == Rationals::zero())
    }

    /// The level whose root the value involves, or `None` for a rational.
    fn level(&self) -> Option<usize> {
        match self {
            Self::Rational(_) => None,
            Self::Extended(extended) => Some(extended.level),
        }
    }

    /// `base + coefficient \sqrt{r}`, which is `base` when the coefficient
    /// is zero.
    fn extended(level: usize, base: Self, coefficient: Self) -> Self {
        match coefficient.is_zero() {
            true => base,
            false => Self::Extended(Box::new(Extended {
                level,
                base,
                coefficient,
            })),
        }
    }

    fn negated(&self) -> Self {
        match self {
            Self::Rational(q) => Self::Rational(Rationals::negate(q.clone())),
            Self::Extended(e) => Self::extended(e.level, e.base.negated(), e.coefficient.negated()),
        }
    }
}

/// The radicands of a tower, from the first level to the last: the field
/// whose elements are the values over these levels.
#[derive(Clone, Copy)]
struct Levels<'a>(&'a [Value]);

impl Levels<'_> {
    /// The field of the first `depth` levels.
    fn below(&self, depth: usize) -> Levels<'_> {
        Levels(&self.0[..depth])
    }

    fn add(&self, a: &Value, b: &Value) -> Value {
        match (a, b) {
            (Value::Rational(x), Value::Rational(y)) => {
                Value::Rational(Rationals::add(x.clone(), y.clone()))
            }
            (Value::Extended(x), Value::Extended(y)) if x.level == y.level => Value::extended(
                x.level,
                self.add(&x.base, &y.base),
                self.add(&x.coefficient, &y.coefficient),
            ),
            _ => {
                let (high, low) = match a.level() > b.level() {
                    true => (a, b),
                    false => (b, a),
                };
                let Value::Extended(x) = high else {
                    unreachable!("two rationals were added above")
                };
                Value::extended(x.level, self.add(&x.base, low), x.coefficient.clone())
            }
        }
    }

    fn subtract(&self, a: &Value, b: &Value) -> Value {
        self.add(a, &b.negated())
    }

    fn multiply(&self, a: &Value, b: &Value) -> Value {
        if a.is_zero() || b.is_zero() {
            return Value::zero();
        }
        match (a, b) {
            (Value::Rational(x), Value::Rational(y)) => {
                Value::Rational(Rationals::multiply(x.clone(), y.clone()))
            }
            (Value::Extended(x), Value::Extended(y)) if x.level == y.level => {
                // NOTE: `(a + b w)(c + d w) = (ac + bd r) + (ad + bc) w` for
                // `w^2 = r`.
                let radicand = &self.0[x.level];
                let squares =
                    self.multiply(&self.multiply(&x.coefficient, &y.coefficient), radicand);
                Value::extended(
                    x.level,
                    self.add(&self.multiply(&x.base, &y.base), &squares),
                    self.add(
                        &self.multiply(&x.base, &y.coefficient),
                        &self.multiply(&x.coefficient, &y.base),
                    ),
                )
            }
            _ => {
                let (high, low) = match a.level() > b.level() {
                    true => (a, b),
                    false => (b, a),
                };
                let Value::Extended(x) = high else {
                    unreachable!("two rationals were multiplied above")
                };
                Value::extended(
                    x.level,
                    self.multiply(&x.base, low),
                    self.multiply(&x.coefficient, low),
                )
            }
        }
    }

    /// The reciprocal, or `None` for zero.
    fn invert(&self, a: &Value) -> Option<Value> {
        match a {
            Value::Rational(q) => {
                (*q != Rationals::zero()).then(|| Value::Rational(Rationals::invert(q.clone())))
            }
            Value::Extended(x) => {
                // NOTE: `1 / (a + b w) = (a - b w) / (a^2 - b^2 r)`, and the
                // norm is nonzero because `r` is not a square below.
                let radicand = &self.0[x.level];
                let below = self.below(x.level);
                let norm = below.subtract(
                    &below.multiply(&x.base, &x.base),
                    &below.multiply(&below.multiply(&x.coefficient, &x.coefficient), radicand),
                );
                let inverse = below.invert(&norm)?;
                Some(Value::extended(
                    x.level,
                    below.multiply(&x.base, &inverse),
                    below.multiply(&x.coefficient.negated(), &inverse),
                ))
            }
        }
    }

    /// The sign of the value in the real numbers, taking every root
    /// positive.
    fn sign(&self, a: &Value) -> Ordering {
        match a {
            Value::Rational(q) => Rationals::sign(q),
            Value::Extended(x) => {
                let below = self.below(x.level);
                let base = below.sign(&x.base);
                let coefficient = below.sign(&x.coefficient);
                if base == Ordering::Equal || base == coefficient {
                    return coefficient;
                }
                // NOTE: the terms have opposite signs, so the value has the
                // sign of the larger in absolute value, and
                // `a^2 > b^2 r` says that it is `a`.
                let radicand = &self.0[x.level];
                let norm = below.subtract(
                    &below.multiply(&x.base, &x.base),
                    &below.multiply(&below.multiply(&x.coefficient, &x.coefficient), radicand),
                );
                match below.sign(&norm) {
                    Ordering::Greater => base,
                    _ => coefficient,
                }
            }
        }
    }

    /// The nonnegative square root of the value in the field of these
    /// levels, or `None` when it has none there.
    fn square_root(&self, a: &Value) -> Option<Value> {
        match self.sign(a) {
            Ordering::Less => return None,
            Ordering::Equal => return Some(Value::zero()),
            Ordering::Greater => {}
        }
        let Some(top) = self.0.len().checked_sub(1) else {
            let Value::Rational(q) = a else {
                unreachable!("a value without levels is rational")
            };
            return q.square_root().map(Value::Rational);
        };
        let below = self.below(top);
        let radicand = &self.0[top];
        let two = Value::Rational(Rationals::from_usize(2));
        let half = Value::Rational(Rationals::invert(Rationals::from_usize(2)));
        match a {
            Value::Extended(x) if x.level == top => {
                // NOTE: if `(c + d w)^2 = a + b w` then `a^2 - b^2 r =
                // (c^2 - d^2 r)^2`, so with `s` the root of the norm,
                // `c^2 = (a + s) / 2` or `(a - s) / 2`, and `d = b / 2c`.
                let norm = below.subtract(
                    &below.multiply(&x.base, &x.base),
                    &below.multiply(&below.multiply(&x.coefficient, &x.coefficient), radicand),
                );
                let root = below.square_root(&norm)?;
                [root.clone(), root.negated()].iter().find_map(|s| {
                    let square = below.multiply(&below.add(&x.base, s), &half);
                    let c = below.square_root(&square).filter(|c| !c.is_zero())?;
                    let d =
                        below.multiply(&x.coefficient, &below.invert(&below.multiply(&two, &c))?);
                    let y = Value::extended(top, c, d);
                    Some(match self.sign(&y) {
                        Ordering::Less => y.negated(),
                        _ => y,
                    })
                })
            }
            _ => {
                // NOTE: a root `c + d w` of a value `a` below has `c d = 0`,
                // so it is a root in the field below or `d w` with `d^2 r =
                // a`.
                below.square_root(a).or_else(|| {
                    let quotient = below.multiply(a, &below.invert(radicand)?);
                    below
                        .square_root(&quotient)
                        .map(|d| Value::extended(top, Value::zero(), d))
                })
            }
        }
    }

    fn ast(&self, a: &Value) -> Ast {
        let Value::Extended(x) = a else {
            let Value::Rational(q) = a else {
                unreachable!("a value is rational or extended")
            };
            return Ast::literal_of(q, "-");
        };
        let radical = Ast::Call("sqrt".to_owned(), vec![self.ast(&self.0[x.level])]);
        let (negative, magnitude) = match &x.coefficient {
            Value::Rational(q) if Rationals::sign(q).is_lt() => {
                (true, Value::Rational(Rationals::negate(q.clone())))
            }
            other => (false, other.clone()),
        };
        let unscaled = magnitude == Value::one();
        let term = match unscaled {
            true => radical.clone(),
            false => Ast::infix("*", self.ast(&magnitude), radical.clone()),
        };
        // NOTE: the negation binds tighter than the product, so a negative
        // rational multiple carries its sign on the coefficient.
        match (x.base.is_zero(), negative) {
            (true, true) if unscaled => Ast::prefixed("-", radical),
            (true, true) => Ast::infix("*", self.ast(&x.coefficient), radical),
            (true, false) => term,
            (false, true) => Ast::infix("-", self.ast(&x.base), term),
            (false, false) => Ast::infix("+", self.ast(&x.base), term),
        }
    }
}

// ================================================================================
// The tower
// ================================================================================

/// A tower of square roots: the field `Q(\sqrt{r_1}, \sqrt{r_2}, ...)` where
/// each `r_i` is a positive element of the field before it and not a
/// square there.
///
/// The tower grows when [`square_root`](Self::square_root) meets a root the
/// field lacks and never shrinks. A clone is another handle to the same
/// tower, and the elements made from it keep it alive.
#[derive(Clone, Debug, Default)]
pub struct SquareRootTower {
    levels: Arc<RwLock<Vec<Value>>>,
}

impl SquareRootTower {
    /// A tower with no roots, whose field is the rationals.
    pub fn new() -> Self {
        Self::default()
    }

    /// The number of roots adjoined, so the field has degree `2^n` over the
    /// rationals.
    pub fn depth(&self) -> usize {
        self.read().len()
    }

    /// The nonnegative square root of `a`, in the field of this tower when
    /// it is there and in the tower extended by one root when it is not.
    /// `None` for a negative number.
    ///
    /// # Panics
    ///
    /// Panics if `a` belongs to another tower.
    pub fn square_root(&self, a: &Constructible) -> Option<Constructible> {
        let tower = Constructible::shared(a.tower.as_ref(), Some(self));
        let mut levels = self.write();
        let radicands = Levels(&levels);
        let value = match radicands.square_root(&a.value) {
            Some(root) => root,
            None if radicands.sign(&a.value).is_lt() => return None,
            None => {
                let level = levels.len();
                levels.push(a.value.clone());
                Value::extended(level, Value::zero(), Value::one())
            }
        };
        drop(levels);
        Some(Constructible::with_tower(tower.cloned(), value))
    }

    /// The constructible number that the real algebraic number is, in the
    /// field of this tower extended as far as it takes, or `None` when the
    /// number is not constructible.
    ///
    /// The answer is a certificate: the returned number is built by field
    /// operations and square roots, and equals the given one. A number of
    /// high degree with many real conjugates takes long to refuse, since
    /// each conjugate is tried.
    pub fn construct(&self, number: &RealAlgebraic) -> Option<Constructible> {
        if let Some(q) = number.as_rational() {
            return Some(Constructible::from(q));
        }
        let degree = number.degree();
        if !degree.is_power_of_two() {
            return None;
        }
        let conjugates = RealAlgebraic::roots_of(number.minimal_polynomial());
        conjugates
            .iter()
            .filter(|other| *other != number)
            .find_map(|other| self.construct_by_pair(number, other, degree / 2))
    }

    /// The number as a root of `y^2 - (a + a')y + a a'` for its conjugate
    /// `a'`, when the sum and the product are constructible of degree at
    /// most `bound`.
    ///
    /// NOTE: this is complete. A constructible number of degree `2^m` has a
    /// subfield of index two, since a group of order a power of two has a
    /// subgroup of index two containing any given subgroup; the nontrivial
    /// automorphism of the field over that subfield sends the number to a
    /// conjugate `a'`, and the coefficients of its quadratic over the
    /// subfield generate the subfield. So the sum and the product of the
    /// pair have degree dividing `2^{m-1}`, and are constructible.
    fn construct_by_pair(
        &self,
        number: &RealAlgebraic,
        other: &RealAlgebraic,
        bound: usize,
    ) -> Option<Constructible> {
        let sum = number.clone().sum(other.clone());
        if sum.degree() > bound {
            return None;
        }
        let product = number.clone().product(other.clone());
        if product.degree() > bound {
            return None;
        }
        let (sum, product) = (self.construct(&sum)?, self.construct(&product)?);
        let four = Constructible::from(4);
        let discriminant = sum
            .clone()
            .product(sum.clone())
            .sum(four.product(product).negative());
        let root = self.square_root(&discriminant)?;
        let half = Constructible::from(Quotient::new(Fraction::new(Z::from(1), Z::from(2))));
        let candidates = [
            sum.clone().sum(root.clone()).product(half.clone()),
            sum.sum(root.negative()).product(half),
        ];
        // NOTE: the two candidates are the two conjugates, which are apart,
        // so a narrow enough enclosure of the number holds only one.
        let mut width = Rationals::one();
        loop {
            let (lower, upper) = number.approximation(&width);
            let (lower, upper) = (Constructible::from(lower), Constructible::from(upper));
            let inside: Vec<_> = candidates
                .iter()
                .filter(|c| {
                    lower.partial_cmp(c).is_some_and(Ordering::is_le)
                        && (*c).partial_cmp(&upper).is_some_and(Ordering::is_le)
                })
                .collect();
            match inside.as_slice() {
                [only] => return Some((*only).clone()),
                [] => return None,
                _ => {
                    width = Rationals::multiply(width, Rationals::invert(Rationals::from_usize(2)))
                }
            }
        }
    }

    fn read(&self) -> RwLockReadGuard<'_, Vec<Value>> {
        self.levels.read().unwrap_or_else(|e| e.into_inner())
    }

    fn write(&self) -> RwLockWriteGuard<'_, Vec<Value>> {
        self.levels.write().unwrap_or_else(|e| e.into_inner())
    }
}

// ================================================================================
// Constructible numbers
// ================================================================================

/// A constructible real number, as an element of the field of a
/// [`SquareRootTower`].
///
/// Two numbers are equal when they are the same element of the same tower,
/// and numbers of different towers are not equal: the tower is part of what
/// the number is. A rational number belongs to no tower and equals the
/// same rational in any tower.
#[derive(Clone, Debug)]
pub struct Constructible {
    tower: Option<SquareRootTower>,
    value: Value,
}

impl Set for Constructible {}

impl PartialEq for Constructible {
    fn eq(&self, other: &Self) -> bool {
        let same_tower = match (&self.tower, &other.tower) {
            (Some(a), Some(b)) => Arc::ptr_eq(&a.levels, &b.levels),
            (None, None) => true,
            _ => false,
        };
        same_tower && self.value == other.value
    }
}

impl Eq for Constructible {}

impl Hash for Constructible {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.value.hash(state);
    }
}

impl From<Q> for Constructible {
    fn from(q: Q) -> Self {
        Self {
            tower: None,
            value: Value::Rational(q),
        }
    }
}

impl From<i64> for Constructible {
    fn from(n: i64) -> Self {
        Self::from(Quotient::new(Fraction::new(Z::from(n), Z::from(1))))
    }
}

impl Constructible {
    /// Zero.
    pub fn zero() -> Self {
        Self::with_tower(None, Value::zero())
    }

    /// One.
    pub fn one() -> Self {
        Self::with_tower(None, Value::one())
    }

    /// The number as a rational, when it is one.
    pub fn as_rational(&self) -> Option<Q> {
        match &self.value {
            Value::Rational(q) => Some(q.clone()),
            Value::Extended(_) => None,
        }
    }

    /// The number of roots of the tower that the number uses, counted by
    /// the highest level involved.
    pub fn level(&self) -> usize {
        self.value.level().map_or(0, |level| level + 1)
    }

    fn with_tower(tower: Option<SquareRootTower>, value: Value) -> Self {
        Self {
            tower: tower.filter(|_| value.level().is_some()),
            value,
        }
    }

    /// The tower two numbers share.
    ///
    /// # Panics
    ///
    /// Panics if both have a tower and the towers differ.
    fn shared<'a>(
        a: Option<&'a SquareRootTower>,
        b: Option<&'a SquareRootTower>,
    ) -> Option<&'a SquareRootTower> {
        match (a, b) {
            (Some(x), Some(y)) => {
                assert!(
                    Arc::ptr_eq(&x.levels, &y.levels),
                    "numbers of different towers cannot be combined"
                );
                Some(x)
            }
            (x, y) => x.or(y),
        }
    }

    fn combined(
        self,
        other: Self,
        operation: impl Fn(Levels<'_>, &Value, &Value) -> Value,
    ) -> Self {
        let tower = Self::shared(self.tower.as_ref(), other.tower.as_ref()).cloned();
        let value = match &tower {
            Some(tower) => operation(Levels(&tower.read()), &self.value, &other.value),
            None => operation(Levels(&[]), &self.value, &other.value),
        };
        Self::with_tower(tower, value)
    }

    /// `self + other`.
    ///
    /// # Panics
    ///
    /// Panics if the numbers belong to different towers.
    pub fn sum(self, other: Self) -> Self {
        self.combined(other, |levels, a, b| levels.add(a, b))
    }

    /// `-self`.
    pub fn negative(self) -> Self {
        Self::with_tower(self.tower, self.value.negated())
    }

    /// `self \cdot other`.
    ///
    /// # Panics
    ///
    /// Panics if the numbers belong to different towers.
    pub fn product(self, other: Self) -> Self {
        self.combined(other, |levels, a, b| levels.multiply(a, b))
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
        let value = match &self.tower {
            Some(tower) => Levels(&tower.read()).invert(&self.value)?,
            None => Levels(&[]).invert(&self.value)?,
        };
        Some(Self::with_tower(self.tower, value))
    }

    /// The number as `base + coefficient \sqrt{radicand}` over the field
    /// below its top level, or `None` for a rational number.
    ///
    /// The coefficient is not zero and the radicand is positive, and
    /// neither has a square root in the field of `base` and `coefficient`.
    pub fn as_quadratic(&self) -> Option<Quadratic> {
        let (Value::Extended(x), Some(tower)) = (&self.value, &self.tower) else {
            return None;
        };
        let part = |value: &Value| Self::with_tower(Some(tower.clone()), value.clone());
        let radicand = tower.read()[x.level].clone();
        Some(Quadratic {
            base: part(&x.base),
            coefficient: part(&x.coefficient),
            radicand: part(&radicand),
        })
    }

    /// The sign, as the order against zero.
    pub fn sign(&self) -> Ordering {
        match &self.tower {
            Some(tower) => Levels(&tower.read()).sign(&self.value),
            None => Levels(&[]).sign(&self.value),
        }
    }
}

/// A constructible number written as `base + coefficient \sqrt{radicand}`;
/// see [`Constructible::as_quadratic`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Quadratic {
    /// The part of the number below its top root.
    pub base: Constructible,
    /// What multiplies the top root.
    pub coefficient: Constructible,
    /// What lies under the top root.
    pub radicand: Constructible,
}

/// The order of the real numbers, between numbers of one tower.
impl PartialOrd for Constructible {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        if let (Some(a), Some(b)) = (&self.tower, &other.tower)
            && !Arc::ptr_eq(&a.levels, &b.levels)
        {
            return None;
        }
        Some(self.clone().sum(other.clone().negative()).sign())
    }
}

impl Add for Constructible {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.sum(rhs)
    }
}

impl Neg for Constructible {
    type Output = Self;

    fn neg(self) -> Self {
        self.negative()
    }
}

impl Sub for Constructible {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.sum(rhs.negative())
    }
}

impl Mul for Constructible {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        self.product(rhs)
    }
}

/// A rational as its literal and a root as `sqrt(r)` of its radicand, so
/// that `1 + sqrt(2)` and `sqrt(1 + sqrt(2))` read as they are built.
impl ToAst for Constructible {
    fn notation() -> anyhow::Result<Grammar> {
        RealAlgebraic::notation()?.role("/", Role::Quotient)
    }

    fn to_ast(&self) -> Ast {
        match &self.tower {
            Some(tower) => Levels(&tower.read()).ast(&self.value),
            None => Levels(&[]).ast(&self.value),
        }
    }
}

/// The syntax of [`ToAst`]: `3/4`, `1 + sqrt(2)`, `sqrt(1 + sqrt(2))`.
impl fmt::Display for Constructible {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_source(f)
    }
}

/// The same real number as a real algebraic number, which is how a
/// constructible number is compared with a root of a polynomial.
impl From<&Constructible> for RealAlgebraic {
    fn from(number: &Constructible) -> Self {
        let Some(tower) = &number.tower else {
            return number
                .as_rational()
                .map(RealAlgebraic::from)
                .expect("a number without a tower is rational");
        };
        let levels = tower.read();
        Levels(&levels).real_algebraic(&number.value)
    }
}

impl Levels<'_> {
    fn real_algebraic(&self, a: &Value) -> RealAlgebraic {
        match a {
            Value::Rational(q) => RealAlgebraic::from(q.clone()),
            Value::Extended(x) => {
                let radicand = self.real_algebraic(&self.0[x.level]);
                let root = radicand
                    .square_root()
                    .expect("the radicand of a level is positive");
                self.real_algebraic(&x.base) + self.real_algebraic(&x.coefficient) * root
            }
        }
    }
}

impl RealAlgebraic {
    /// Whether the number is constructible: reachable from the rationals by
    /// field operations and square roots, which is what a straightedge and
    /// compass reach.
    pub fn is_constructible(&self) -> bool {
        SquareRootTower::new().construct(self).is_some()
    }
}

// ================================================================================
// The field
// ================================================================================

/// Addition of constructible numbers.
#[derive(BinaryOperator)]
#[operator(
    domain = Constructible,
    symbol = "+",
    apply = Constructible::sum,
    identity = Constructible::zero(),
    inverse = Constructible::negative,
    inverse_symbol = "-",
    associative,
    commutative
)]
pub struct ConstructibleAdd;

/// Multiplication of constructible numbers.
#[derive(BinaryOperator)]
#[operator(
    domain = Constructible,
    symbol = "*",
    apply = Constructible::product,
    identity = Constructible::one(),
    inverse = Constructible::reciprocal,
    inverse_symbol = "/",
    associative,
    commutative
)]
pub struct ConstructibleMul;

/// The field of the constructible numbers of a tower.
pub type ConstructibleNumbers = (ConstructibleAdd, ConstructibleMul);

#[cfg(test)]
mod tests {
    use super::*;

    fn n(value: i64) -> Constructible {
        Constructible::from(value)
    }

    fn root(tower: &SquareRootTower, value: &Constructible) -> Constructible {
        tower.square_root(value).unwrap()
    }

    /// Numbers of a tower of depth four: `\sqrt{2}`, `\sqrt{3}`,
    /// `\sqrt{1 + \sqrt{2}}` and the root of `\sqrt{3} + \sqrt{1 + \sqrt{2}}`.
    fn samples() -> (SquareRootTower, Vec<Constructible>) {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        let three = root(&tower, &n(3));
        let nested = root(&tower, &n(1).sum(two.clone()));
        let deep = root(&tower, &three.clone().sum(nested.clone()));
        let numbers = vec![
            n(0),
            n(1),
            n(-3),
            two,
            three.negative(),
            nested,
            deep.clone().sum(n(1)),
            deep.negative().product(n(2)),
        ];
        (tower, numbers)
    }

    /// A few numbers of a tower of depth three, small enough that the real
    /// algebraic numbers can follow them.
    fn small_samples() -> Vec<Constructible> {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        let three = root(&tower, &n(3));
        let nested = root(&tower, &n(1).sum(two.clone()));
        vec![n(-3), two.sum(n(1)), three.negative(), nested]
    }

    #[test]
    fn a_rational_square_adjoins_no_root() {
        let tower = SquareRootTower::new();
        assert_eq!(root(&tower, &n(9)), n(3));
        assert_eq!(tower.depth(), 0);
    }

    #[test]
    fn the_root_of_two_squares_to_two() {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        assert_eq!(tower.depth(), 1);
        assert_ne!(two, n(1));
        assert_eq!(two.clone().product(two.clone()), n(2));
        assert_eq!(two.clone().product(two.clone().reciprocal()), n(1));
        assert_eq!(two.clone().sum(two.negative()), n(0));
    }

    #[test]
    fn the_root_of_six_is_the_product_of_the_roots_of_two_and_three() {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        let three = root(&tower, &n(3));
        assert_eq!(root(&tower, &n(6)), two.product(three));
        assert_eq!(tower.depth(), 2);
    }

    #[test]
    fn the_root_of_eight_is_twice_the_root_of_two() {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        assert_eq!(root(&tower, &n(8)), two.product(n(2)));
        assert_eq!(tower.depth(), 1);
    }

    #[test]
    fn a_nested_radical_denests_when_its_root_is_in_the_field() {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        let radicand = n(3).sum(two.clone().product(n(2)));
        assert_eq!(root(&tower, &radicand), n(1).sum(two));
        assert_eq!(tower.depth(), 1);
    }

    #[test]
    fn the_root_of_two_plus_the_root_of_three_needs_the_root_of_two_to_be_found() {
        let alone = SquareRootTower::new();
        let three = root(&alone, &n(3));
        let radicand = n(2).sum(three.clone());
        let found = root(&alone, &radicand);
        assert_eq!(alone.depth(), 2);
        assert_eq!(found.clone().product(found), radicand);

        let both = SquareRootTower::new();
        let (two, three) = (root(&both, &n(2)), root(&both, &n(3)));
        let radicand = n(2).sum(three.clone());
        let found = root(&both, &radicand);
        assert_eq!(both.depth(), 2);
        let expected = two.clone().product(three).sum(two).product(half());
        assert_eq!(found, expected);
    }

    fn half() -> Constructible {
        Constructible::from(Quotient::new(Fraction::new(Z::from(1), Z::from(2))))
    }

    #[test]
    fn a_negative_number_has_no_square_root() {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        assert_eq!(tower.square_root(&n(-1)), None);
        assert_eq!(tower.square_root(&n(1).sum(two.negative())), None);
        assert_eq!(tower.depth(), 1);
    }

    #[test]
    fn a_square_root_is_nonnegative_and_squares_back() {
        let (tower, numbers) = samples();
        for number in &numbers {
            let square = number.clone().product(number.clone());
            let found = root(&tower, &square);
            assert!(found.sign().is_ge());
            assert_eq!(found.clone().product(found), square);
        }
    }

    #[test]
    fn addition_and_multiplication_agree_with_real_algebraic_numbers() {
        let numbers = small_samples();
        for a in &numbers {
            for b in &numbers {
                let (x, y) = (RealAlgebraic::from(a), RealAlgebraic::from(b));
                assert_eq!(
                    RealAlgebraic::from(&a.clone().sum(b.clone())),
                    x.clone() + y.clone()
                );
                assert_eq!(RealAlgebraic::from(&a.clone().product(b.clone())), x * y);
            }
        }
    }

    #[test]
    fn the_reciprocal_agrees_with_real_algebraic_numbers() {
        let numbers = small_samples();
        for a in numbers.iter().filter(|a| **a != n(0)) {
            let reciprocal = a.clone().reciprocal();
            assert_eq!(
                RealAlgebraic::from(&reciprocal),
                RealAlgebraic::from(a).reciprocal()
            );
            assert_eq!(a.clone().product(reciprocal), n(1));
        }
    }

    #[test]
    fn the_order_agrees_with_real_algebraic_numbers() {
        let numbers = small_samples();
        for a in &numbers {
            for b in &numbers {
                assert_eq!(
                    a.partial_cmp(b),
                    Some(RealAlgebraic::from(a).cmp(&RealAlgebraic::from(b)))
                );
            }
        }
    }

    #[test]
    fn the_operations_satisfy_the_field_laws_on_a_tower() {
        let (_, numbers) = samples();
        for a in &numbers {
            assert_eq!(a.clone().sum(n(0)), *a);
            assert_eq!(a.clone().product(n(1)), *a);
            assert_eq!(a.clone().sum(a.clone().negative()), n(0));
            for b in &numbers {
                assert_eq!(a.clone().sum(b.clone()), b.clone().sum(a.clone()));
                assert_eq!(a.clone().product(b.clone()), b.clone().product(a.clone()));
                for c in &numbers {
                    assert_eq!(
                        a.clone().sum(b.clone()).sum(c.clone()),
                        a.clone().sum(b.clone().sum(c.clone()))
                    );
                    assert_eq!(
                        a.clone().product(b.clone()).product(c.clone()),
                        a.clone().product(b.clone().product(c.clone()))
                    );
                    assert_eq!(
                        a.clone().product(b.clone().sum(c.clone())),
                        a.clone()
                            .product(b.clone())
                            .sum(a.clone().product(c.clone()))
                    );
                }
            }
        }
    }

    #[test]
    fn equal_numbers_built_differently_hash_alike() {
        use std::hash::DefaultHasher;

        let hash = |number: &Constructible| {
            let mut hasher = DefaultHasher::new();
            number.hash(&mut hasher);
            hasher.finish()
        };
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        let three = root(&tower, &n(3));
        let by_root = root(&tower, &n(6));
        let by_product = two.product(three);
        assert_eq!(hash(&by_root), hash(&by_product));
    }

    #[test]
    fn numbers_of_different_towers_are_not_equal_and_not_ordered() {
        let (first, second) = (SquareRootTower::new(), SquareRootTower::new());
        let (a, b) = (root(&first, &n(2)), root(&second, &n(2)));
        assert_ne!(a, b);
        assert_eq!(a.partial_cmp(&b), None);
        assert_eq!(n(1).sum(a.clone()).sum(n(-1)), a);
    }

    #[test]
    #[should_panic(expected = "different towers")]
    fn combining_numbers_of_different_towers_panics() {
        let (first, second) = (SquareRootTower::new(), SquareRootTower::new());
        let _ = root(&first, &n(2)).sum(root(&second, &n(3)));
    }

    #[test]
    fn zero_has_no_reciprocal() {
        assert_eq!(n(0).checked_reciprocal(), None);
    }

    #[test]
    fn a_number_prints_as_the_expression_that_builds_it() {
        let tower = SquareRootTower::new();
        let two = root(&tower, &n(2));
        let nested = root(&tower, &n(1).sum(two.clone()));
        assert_eq!(two.to_string(), "sqrt(2)");
        assert_eq!(two.clone().negative().to_string(), "-sqrt(2)");
        assert_eq!(
            n(1).sum(two.clone().product(n(3))).to_string(),
            "1 + 3*sqrt(2)"
        );
        assert_eq!(n(1).sum(two.negative()).to_string(), "1 - sqrt(2)");
        assert_eq!(nested.to_string(), "sqrt(1 + sqrt(2))");
    }

    #[test]
    fn the_operators_form_a_field_on_a_tower() {
        let (_, numbers) = samples();
        type C = ConstructibleNumbers;
        for a in numbers.iter().filter(|a| **a != n(0)) {
            assert_eq!(C::multiply(a.clone(), C::invert(a.clone())), C::one());
            assert_eq!(C::add(a.clone(), C::negate(a.clone())), C::zero());
        }
    }
}

#[cfg(test)]
mod construction_tests {
    use super::*;
    use crate::Polynomial;
    use crate::univariate::Univariate;

    fn roots(src: &str) -> Vec<RealAlgebraic> {
        let f = Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
        RealAlgebraic::roots_of(&f)
    }

    #[test]
    fn a_root_of_a_quadratic_is_constructible_and_equals_itself() {
        let tower = SquareRootTower::new();
        for root in roots("x^2 - x - 1") {
            let built = tower.construct(&root).unwrap();
            assert_eq!(RealAlgebraic::from(&built), root);
        }
    }

    #[test]
    fn a_fourth_root_of_two_is_constructible() {
        let tower = SquareRootTower::new();
        for root in roots("x^4 - 2") {
            let built = tower.construct(&root).unwrap();
            assert_eq!(RealAlgebraic::from(&built), root);
        }
    }

    #[test]
    fn the_cosine_of_two_pi_over_fifteen_is_constructible() {
        // NOTE: `2 cos(2 pi / 15)` has degree four.
        let tower = SquareRootTower::new();
        for root in roots("x^4 - x^3 - 4*x^2 + 4*x + 1") {
            let built = tower.construct(&root).unwrap();
            assert_eq!(RealAlgebraic::from(&built), root);
        }
    }

    #[test]
    fn the_cube_root_of_two_is_not_constructible() {
        let root = roots("x^3 - 2").pop().unwrap();
        assert!(!root.is_constructible());
    }

    #[test]
    fn the_cosine_of_twenty_degrees_is_not_constructible() {
        // NOTE: `2 cos(20 degrees)` is a root of `x^3 - 3x - 1`, which is
        // why an angle of 60 degrees has no trisection.
        for root in roots("x^3 - 3*x - 1") {
            assert!(!root.is_constructible());
        }
    }

    #[test]
    fn a_root_of_a_quartic_with_symmetric_group_is_not_constructible() {
        // NOTE: the Galois group of `x^4 - x - 1` is the symmetric group
        // of order 24.
        for root in roots("x^4 - x - 1") {
            assert!(!root.is_constructible());
        }
    }

    /// `f(c)` for the coefficients of `f` from the constant term up.
    fn evaluated(coefficients: &[i64], c: &Constructible) -> Constructible {
        coefficients
            .iter()
            .rev()
            .fold(Constructible::zero(), |sum, k| {
                sum.product(c.clone()).sum(Constructible::from(*k))
            })
    }

    #[test]
    fn the_regular_heptadecagon_is_constructible_in_three_quadratic_steps() {
        // NOTE: `2 cos(2 pi / 17)` is a root of this polynomial of degree
        // eight, the first case that Gauss found.
        let coefficients = [1, -4, -10, 10, 15, -6, -7, 1, 1];
        let polynomial = "x^8 + x^7 - 7*x^6 - 6*x^5 + 15*x^4 + 10*x^3 - 10*x^2 - 4*x + 1";
        let tower = SquareRootTower::new();
        let all = roots(polynomial);
        assert_eq!(all.len(), 8);
        let built = tower.construct(&all[7]).unwrap();
        assert_eq!(evaluated(&coefficients, &built), Constructible::zero());
        assert_eq!(tower.depth(), 3);
        // NOTE: the greatest root is `2 cos(2 pi / 17)`, near 1.8649.
        let approximation = built.sum(Constructible::from(Quotient::new(Fraction::new(
            Z::from(-18649),
            Z::from(10000),
        ))));
        let width = Constructible::from(Quotient::new(Fraction::new(Z::from(1), Z::from(10000))));
        assert!(approximation.clone().partial_cmp(&width).unwrap().is_lt());
        assert!(
            approximation
                .negative()
                .partial_cmp(&width)
                .unwrap()
                .is_lt()
        );
    }
}
