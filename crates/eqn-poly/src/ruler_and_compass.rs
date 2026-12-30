//! Constructions with a straightedge and a compass: the steps that draw a
//! given constructible number as a point on a line.
//!
//! # Mental model
//!
//! Start with two points, the origin `O = (0, 0)` and the unit point
//! `U = (1, 0)`. A step draws the line through two points, draws the circle
//! around a point through another, or marks one of the (at most two) points
//! where two such curves meet. A number `t` is drawn when the point
//! `(t, 0)` has been marked. Sums, products, quotients and square roots are
//! the classical constructions: a sum is a reflection in a midpoint, a
//! product and a quotient are similar triangles read off the `y` axis, and a
//! square root is the height of a right triangle on a diameter.
//!
//! # Why this shape
//!
//! A construction is data, a list of steps each naming earlier ones, and not
//! a drawing. The same list can then be printed as instructions, replayed
//! exactly with [`RulerAndCompass::points`], counted, or turned into the
//! objects of a drawing program. Every step is checked while the list is
//! built: the point a step marks is the one the algorithm wanted, compared
//! as an exact number, so a list that is returned has been verified.
//!
//! A number is drawn from its description as a tower of square roots
//! ([`Constructible::as_quadratic`]), one root per level, so the list has the
//! shape of the number: a root that appears in many places is drawn once,
//! and so is every number that occurs twice.
//!
//! # Examples
//!
//! The golden ratio takes one square root:
//!
//! ```
//! use eqn_poly::constructible::{Constructible, SquareRootTower};
//! use eqn_poly::ruler_and_compass::RulerAndCompass;
//!
//! let tower = SquareRootTower::new();
//! let five = tower.square_root(&Constructible::from(5)).unwrap();
//! let half = Constructible::from("1/2".parse::<eqn_algebra::number::Q>().unwrap());
//! let golden = Constructible::from(1).sum(five).product(half);
//!
//! let construction = RulerAndCompass::constructing(&tower, &golden);
//! let points = construction.points(&tower);
//! let (x, y) = points[construction.result()].clone().unwrap();
//! assert_eq!(x, golden);
//! assert_eq!(y, Constructible::zero());
//! ```
//!
//! From a root of a polynomial to instructions, which is the whole path from
//! an equation to a drawing. The root of `x^2 - 2` is `\sqrt{2}`, the
//! diagonal of the unit square:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_poly::Polynomial;
//! use eqn_poly::constructible::SquareRootTower;
//! use eqn_poly::real_algebraic::RealAlgebraic;
//! use eqn_poly::ruler_and_compass::RulerAndCompass;
//! use eqn_poly::univariate::Univariate;
//!
//! let f = "x^2 - 2".parse::<Polynomial<(QAdd, QMul)>>().unwrap();
//! let root = RealAlgebraic::roots_of(&Univariate::try_from(f).unwrap())
//!     .pop()
//!     .unwrap();
//!
//! let tower = SquareRootTower::new();
//! let number = tower
//!     .construct(&root)
//!     .expect("a root of a quadratic is constructible");
//! let construction = RulerAndCompass::constructing(&tower, &number);
//!
//! assert!(
//!     construction
//!         .to_string()
//!         .starts_with("P0 = point (0, 0)\nP1 = point (1, 0)\n")
//! );
//! assert!(construction.circles() > 0);
//! ```
//!
//! # See also
//!
//! - [`crate::constructible`]: the numbers drawn here and how to decide whether
//!   a real algebraic number is one of them.

use std::collections::HashMap;
use std::fmt;

use eqn_algebra::number::Q;
use eqn_core::set::{Set, Z};

use crate::constructible::{Constructible, SquareRootTower};

// ================================================================================
// Steps
// ================================================================================

/// One step of a construction. The steps of a [`RulerAndCompass`] are
/// numbered from zero in order, and a step names the earlier steps it uses
/// by number.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Step {
    /// A given point.
    Point {
        /// The abscissa.
        x: Q,
        /// The ordinate.
        y: Q,
    },
    /// The line through two points.
    Line {
        /// The two points.
        through: [usize; 2],
    },
    /// The circle around a point that passes through another.
    Circle {
        /// The center.
        center: usize,
        /// A point on the circle.
        through: usize,
    },
    /// A point where two curves meet.
    ///
    /// Two lines meet in one point, branch zero. A line, written as
    /// `a x + b y + c = 0` for the line through `p` and `q` with `a = p_y -
    /// q_y` and `b = q_x - p_x`, meets a circle in the point of the foot of
    /// the perpendicular from the center plus or minus the half chord along
    /// `(-b, a)`: branch zero is the plus. Two circles meet where the first
    /// meets their radical line, `2 (x_2 - x_1) x + 2 (y_2 - y_1) y + c =
    /// 0`, the same way.
    Meeting {
        /// The first curve.
        first: usize,
        /// The second curve.
        second: usize,
        /// Which of the two points.
        branch: usize,
    },
}

impl Set for Step {}

// ================================================================================
// Plane geometry over a tower
// ================================================================================

/// What a step is in the plane, with coordinates in a tower.
#[derive(Clone, Debug)]
enum Shape {
    Point(Constructible, Constructible),
    Line(Constructible, Constructible, Constructible),
    Circle(Constructible, Constructible, Constructible),
}

impl Shape {
    fn line_through(p: &Self, q: &Self) -> Option<Self> {
        let (Self::Point(px, py), Self::Point(qx, qy)) = (p, q) else {
            return None;
        };
        let a = py.clone() - qy.clone();
        let b = qx.clone() - px.clone();
        if a == Constructible::zero() && b == Constructible::zero() {
            return None;
        }
        let c = -(a.clone() * px.clone() + b.clone() * py.clone());
        Some(Self::Line(a, b, c))
    }

    fn circle_around(center: &Self, through: &Self) -> Option<Self> {
        let (Self::Point(cx, cy), Self::Point(px, py)) = (center, through) else {
            return None;
        };
        let dx = px.clone() - cx.clone();
        let dy = py.clone() - cy.clone();
        let r2 = dx.clone() * dx + dy.clone() * dy;
        (r2 != Constructible::zero()).then(|| Self::Circle(cx.clone(), cy.clone(), r2))
    }

    fn meeting(
        tower: &SquareRootTower,
        first: &Self,
        second: &Self,
        branch: usize,
    ) -> Option<Self> {
        match (first, second) {
            (Self::Line(..), Self::Line(..)) => Self::lines_meeting(first, second, branch),
            (Self::Line(..), Self::Circle(..)) => {
                Self::line_circle_meeting(tower, first, second, branch)
            }
            (Self::Circle(..), Self::Line(..)) => {
                Self::line_circle_meeting(tower, second, first, branch)
            }
            (Self::Circle(..), Self::Circle(..)) => {
                Self::circles_meeting(tower, first, second, branch)
            }
            _ => None,
        }
    }

    fn lines_meeting(first: &Self, second: &Self, branch: usize) -> Option<Self> {
        let (Self::Line(a1, b1, c1), Self::Line(a2, b2, c2)) = (first, second) else {
            return None;
        };
        let det = a1.clone() * b2.clone() - a2.clone() * b1.clone();
        if branch != 0 {
            return None;
        }
        let inverse = det.checked_reciprocal()?;
        let x = (b1.clone() * c2.clone() - b2.clone() * c1.clone()) * inverse.clone();
        let y = (c1.clone() * a2.clone() - c2.clone() * a1.clone()) * inverse;
        Some(Self::Point(x, y))
    }

    fn line_circle_meeting(
        tower: &SquareRootTower,
        line: &Self,
        circle: &Self,
        branch: usize,
    ) -> Option<Self> {
        let (Self::Line(a, b, c), Self::Circle(cx, cy, r2)) = (line, circle) else {
            return None;
        };
        let normal2 = a.clone() * a.clone() + b.clone() * b.clone();
        let offset = a.clone() * cx.clone() + b.clone() * cy.clone() + c.clone();
        let discriminant = r2.clone() * normal2.clone() - offset.clone() * offset.clone();
        let sign = discriminant.sign();
        if sign.is_lt() || (sign.is_eq() && branch > 0) || branch > 1 {
            return None;
        }
        let inverse = normal2.checked_reciprocal()?;
        let scale = offset * inverse.clone();
        let foot_x = cx.clone() - a.clone() * scale.clone();
        let foot_y = cy.clone() - b.clone() * scale;
        let mut half = tower.square_root(&discriminant)? * inverse;
        if branch == 1 {
            half = -half;
        }
        Some(Self::Point(
            foot_x - half.clone() * b.clone(),
            foot_y + half * a.clone(),
        ))
    }

    fn circles_meeting(
        tower: &SquareRootTower,
        first: &Self,
        second: &Self,
        branch: usize,
    ) -> Option<Self> {
        let (Self::Circle(x1, y1, r1), Self::Circle(x2, y2, r2)) = (first, second) else {
            return None;
        };
        let two = Constructible::from(2);
        let a = two.clone() * (x2.clone() - x1.clone());
        let b = two * (y2.clone() - y1.clone());
        if a == Constructible::zero() && b == Constructible::zero() {
            return None;
        }
        let power1 = x1.clone() * x1.clone() + y1.clone() * y1.clone() - r1.clone();
        let power2 = x2.clone() * x2.clone() + y2.clone() * y2.clone() - r2.clone();
        let radical = Self::Line(a, b, power1 - power2);
        Self::line_circle_meeting(tower, &radical, first, branch)
    }
}

impl Step {
    /// What the step draws, given the shapes of the steps before it.
    fn shape(&self, tower: &SquareRootTower, before: &[Option<Shape>]) -> Option<Shape> {
        let earlier = |index: &usize| before.get(*index)?.as_ref();
        match self {
            Self::Point { x, y } => Some(Shape::Point(
                Constructible::from(x.clone()),
                Constructible::from(y.clone()),
            )),
            Self::Line { through } => {
                Shape::line_through(earlier(&through[0])?, earlier(&through[1])?)
            }
            Self::Circle { center, through } => {
                Shape::circle_around(earlier(center)?, earlier(through)?)
            }
            Self::Meeting {
                first,
                second,
                branch,
            } => Shape::meeting(tower, earlier(first)?, earlier(second)?, *branch),
        }
    }
}

// ================================================================================
// The construction
// ================================================================================

/// A construction that starts from the origin and the unit point, and
/// marks the point `(t, 0)` for a constructible number `t`.
///
/// The first two steps are the origin and the unit point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RulerAndCompass {
    steps: Vec<Step>,
    result: usize,
}

impl Set for RulerAndCompass {}

impl RulerAndCompass {
    /// The steps that draw `number`, whose tower is `tower`.
    pub fn constructing(tower: &SquareRootTower, number: &Constructible) -> Self {
        let mut plane = Plane::new(tower.clone());
        let result = plane.number(number);
        Self {
            steps: plane.steps,
            result,
        }
    }

    /// The steps, in order.
    pub fn steps(&self) -> &[Step] {
        &self.steps
    }

    /// The number of the step that marks the point `(t, 0)`.
    pub const fn result(&self) -> usize {
        self.result
    }

    /// The number of lines drawn.
    pub fn lines(&self) -> usize {
        self.count(|step| matches!(step, Step::Line { .. }))
    }

    /// The number of circles drawn.
    pub fn circles(&self) -> usize {
        self.count(|step| matches!(step, Step::Circle { .. }))
    }

    fn count(&self, kind: impl Fn(&Step) -> bool) -> usize {
        self.steps.iter().filter(|step| kind(step)).count()
    }

    /// The coordinates of every step that marks a point, by replaying the
    /// construction exactly in `tower`. A step that draws a curve, or a point
    /// that does not exist, is `None`.
    pub fn points(&self, tower: &SquareRootTower) -> Vec<Option<(Constructible, Constructible)>> {
        let mut shapes: Vec<Option<Shape>> = Vec::with_capacity(self.steps.len());
        for step in &self.steps {
            let shape = step.shape(tower, &shapes);
            shapes.push(shape);
        }
        shapes
            .into_iter()
            .map(|shape| match shape {
                Some(Shape::Point(x, y)) => Some((x, y)),
                _ => None,
            })
            .collect()
    }
}

/// The steps as instructions: `P4 = branch 1 of C2 and L3`.
impl fmt::Display for RulerAndCompass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = |steps: &[Step], index: usize| match steps[index] {
            Step::Line { .. } => format!("L{index}"),
            Step::Circle { .. } => format!("C{index}"),
            _ => format!("P{index}"),
        };
        for (index, step) in self.steps.iter().enumerate() {
            let text = match step {
                Step::Point { x, y } => format!("point ({x}, {y})"),
                Step::Line { through } => format!(
                    "line through {} and {}",
                    name(&self.steps, through[0]),
                    name(&self.steps, through[1])
                ),
                Step::Circle { center, through } => format!(
                    "circle around {} through {}",
                    name(&self.steps, *center),
                    name(&self.steps, *through)
                ),
                Step::Meeting {
                    first,
                    second,
                    branch,
                } => format!(
                    "meeting {branch} of {} and {}",
                    name(&self.steps, *first),
                    name(&self.steps, *second)
                ),
            };
            writeln!(f, "{} = {text}", name(&self.steps, index))?;
        }
        Ok(())
    }
}

// ================================================================================
// The builder
// ================================================================================

/// A construction under way: the steps so far, what each is exactly, and
/// the steps already used for numbers and curves.
struct Plane {
    tower: SquareRootTower,
    steps: Vec<Step>,
    shapes: Vec<Shape>,
    lines: HashMap<[usize; 2], usize>,
    circles: HashMap<[usize; 2], usize>,
    meetings: HashMap<[usize; 3], usize>,
    /// The point `(t, 0)` of each number drawn.
    numbers: HashMap<Constructible, usize>,
    /// The point `(0, t)` of each number drawn on the `y` axis.
    heights: HashMap<Constructible, usize>,
    y_axis: Option<usize>,
}

impl Plane {
    const ORIGIN: usize = 0;
    const UNIT: usize = 1;
    const AXIS: usize = 2;

    fn new(tower: SquareRootTower) -> Self {
        let mut plane = Self {
            tower,
            steps: Vec::new(),
            shapes: Vec::new(),
            lines: HashMap::new(),
            circles: HashMap::new(),
            meetings: HashMap::new(),
            numbers: HashMap::new(),
            heights: HashMap::new(),
            y_axis: None,
        };
        let zero = "0".parse::<Q>().expect("a rational literal");
        let one = "1".parse::<Q>().expect("a rational literal");
        plane.push(
            Step::Point {
                x: zero.clone(),
                y: zero.clone(),
            },
            Shape::Point(Constructible::zero(), Constructible::zero()),
        );
        plane.push(
            Step::Point { x: one, y: zero },
            Shape::Point(Constructible::one(), Constructible::zero()),
        );
        plane.line(Self::ORIGIN, Self::UNIT);
        plane.numbers.insert(Constructible::zero(), Self::ORIGIN);
        plane.numbers.insert(Constructible::one(), Self::UNIT);
        plane
    }

    fn push(&mut self, step: Step, shape: Shape) -> usize {
        self.steps.push(step);
        self.shapes.push(shape);
        self.steps.len() - 1
    }

    fn coordinates(&self, point: usize) -> (Constructible, Constructible) {
        match &self.shapes[point] {
            Shape::Point(x, y) => (x.clone(), y.clone()),
            _ => unreachable!("step {point} is not a point"),
        }
    }

    fn line(&mut self, p: usize, q: usize) -> usize {
        if let Some(line) = self.lines.get(&[p, q]) {
            return *line;
        }
        let shape = Shape::line_through(&self.shapes[p], &self.shapes[q])
            .expect("a line is drawn through two different points");
        let line = self.push(Step::Line { through: [p, q] }, shape);
        self.lines.insert([p, q], line);
        line
    }

    fn circle(&mut self, center: usize, through: usize) -> usize {
        if let Some(circle) = self.circles.get(&[center, through]) {
            return *circle;
        }
        let shape = Shape::circle_around(&self.shapes[center], &self.shapes[through])
            .expect("a circle passes through a point apart from its center");
        let circle = self.push(Step::Circle { center, through }, shape);
        self.circles.insert([center, through], circle);
        circle
    }

    /// The point where two curves meet that is `at`, or the branch zero if
    /// `at` is `None`.
    fn meeting(
        &mut self,
        first: usize,
        second: usize,
        at: Option<(Constructible, Constructible)>,
    ) -> usize {
        let branches = match at {
            Some(_) => 0..2,
            None => 0..1,
        };
        for branch in branches {
            if let Some(known) = self.meetings.get(&[first, second, branch]) {
                if at.is_none() || Some(self.coordinates(*known)) == at {
                    return *known;
                }
                continue;
            }
            let Some(shape) = Shape::meeting(
                &self.tower,
                &self.shapes[first],
                &self.shapes[second],
                branch,
            ) else {
                continue;
            };
            let Shape::Point(x, y) = &shape else {
                continue;
            };
            if at
                .as_ref()
                .is_some_and(|target| *target != (x.clone(), y.clone()))
            {
                continue;
            }
            let point = self.push(
                Step::Meeting {
                    first,
                    second,
                    branch,
                },
                shape,
            );
            self.meetings.insert([first, second, branch], point);
            return point;
        }
        unreachable!("the curves meet where the construction expects")
    }

    /// The point `(x, y)` where `first` and `second` meet.
    fn meeting_at(
        &mut self,
        first: usize,
        second: usize,
        x: Constructible,
        y: Constructible,
    ) -> usize {
        self.meeting(first, second, Some((x, y)))
    }

    fn half() -> Constructible {
        Constructible::from("1/2".parse::<Q>().expect("a rational literal"))
    }

    /// The midpoint of two different points, from the line through the two
    /// points where the circles around each through the other meet.
    fn midpoint(&mut self, p: usize, q: usize) -> usize {
        let (px, py) = self.coordinates(p);
        let (qx, qy) = self.coordinates(q);
        let first = self.circle(p, q);
        let second = self.circle(q, p);
        let low = self.meeting(first, second, None);
        let high = self.meeting_branch(first, second, 1);
        let bisector = self.line(low, high);
        let through = self.line(p, q);
        let half = Self::half();
        self.meeting_at(
            bisector,
            through,
            (px + qx) * half.clone(),
            (py + qy) * half,
        )
    }

    /// The branch `branch` of two curves.
    fn meeting_branch(&mut self, first: usize, second: usize, branch: usize) -> usize {
        if let Some(known) = self.meetings.get(&[first, second, branch]) {
            return *known;
        }
        let shape = Shape::meeting(
            &self.tower,
            &self.shapes[first],
            &self.shapes[second],
            branch,
        )
        .expect("the curves meet in two points");
        let point = self.push(
            Step::Meeting {
                first,
                second,
                branch,
            },
            shape,
        );
        self.meetings.insert([first, second, branch], point);
        point
    }

    /// The point `2 m - p`, the reflection of `p` in the point `m`.
    fn reflection(&mut self, p: usize, m: usize) -> usize {
        let (px, py) = self.coordinates(p);
        let (mx, my) = self.coordinates(m);
        let two = Constructible::from(2);
        let circle = self.circle(m, p);
        let line = self.line(p, m);
        self.meeting_at(circle, line, two.clone() * mx - px, two * my - py)
    }

    fn y_axis(&mut self) -> usize {
        if let Some(axis) = self.y_axis {
            return axis;
        }
        let minus_one = self.negative(Self::UNIT);
        let first = self.circle(Self::UNIT, minus_one);
        let second = self.circle(minus_one, Self::UNIT);
        let low = self.meeting_branch(first, second, 0);
        let high = self.meeting_branch(first, second, 1);
        let axis = self.line(low, high);
        self.y_axis = Some(axis);
        axis
    }

    /// The point `(0, t)` for the point `(t, 0)` of a number.
    fn height(&mut self, number: usize) -> usize {
        let (t, _) = self.coordinates(number);
        if let Some(point) = self.heights.get(&t) {
            return *point;
        }
        let axis = self.y_axis();
        let circle = self.circle(Self::ORIGIN, number);
        let point = self.meeting_at(circle, axis, Constructible::zero(), t.clone());
        self.heights.insert(t, point);
        point
    }

    /// The point `(t, 0)` for the point `(0, t)`.
    fn depth(&mut self, point: usize, t: Constructible) -> usize {
        let circle = self.circle(Self::ORIGIN, point);
        let axis = Self::AXIS;
        let drawn = self.meeting_at(circle, axis, t.clone(), Constructible::zero());
        self.numbers.insert(t, drawn);
        drawn
    }

    fn negative(&mut self, number: usize) -> usize {
        let (t, _) = self.coordinates(number);
        let target = -t;
        if let Some(known) = self.numbers.get(&target) {
            return *known;
        }
        let circle = self.circle(Self::ORIGIN, number);
        let point = self.meeting_at(circle, Self::AXIS, target.clone(), Constructible::zero());
        self.numbers.insert(target, point);
        point
    }

    fn sum(&mut self, a: usize, b: usize) -> usize {
        let ((s, _), (t, _)) = (self.coordinates(a), self.coordinates(b));
        let target = s.clone() + t.clone();
        if let Some(known) = self.numbers.get(&target) {
            return *known;
        }
        let point = if s == t {
            let circle = self.circle(a, Self::ORIGIN);
            self.meeting_at(circle, Self::AXIS, target.clone(), Constructible::zero())
        } else {
            let middle = self.midpoint(a, b);
            let circle = self.circle(middle, Self::ORIGIN);
            self.meeting_at(circle, Self::AXIS, target.clone(), Constructible::zero())
        };
        self.numbers.insert(target, point);
        point
    }

    fn product(&mut self, a: usize, b: usize) -> usize {
        let ((s, _), (t, _)) = (self.coordinates(a), self.coordinates(b));
        let target = s.clone() * t.clone();
        if let Some(known) = self.numbers.get(&target) {
            return *known;
        }
        // NOTE: the line through the unit point and `(0, t)` has a parallel
        // through `(s, 0)` that meets the `y` axis at `(0, s t)`. The
        // parallel is the line to the fourth vertex of a parallelogram.
        let raised = self.height(b);
        let middle = self.midpoint(a, raised);
        let corner = self.reflection(Self::UNIT, middle);
        let parallel = self.line(a, corner);
        let axis = self.y_axis();
        let top = self.meeting_at(parallel, axis, Constructible::zero(), target.clone());
        self.depth(top, target)
    }

    fn quotient(&mut self, a: usize, b: usize) -> usize {
        let ((s, _), (t, _)) = (self.coordinates(a), self.coordinates(b));
        let target = s * t
            .clone()
            .checked_reciprocal()
            .expect("the divisor is not zero");
        if let Some(known) = self.numbers.get(&target) {
            return *known;
        }
        // NOTE: the line through `(0, 1)` parallel to the one through
        // `(s, 0)` and `(0, t)` meets the `x` axis at `(s / t, 0)`.
        let raised = self.height(b);
        let one = self.height(Self::UNIT);
        let middle = self.midpoint(raised, one);
        let corner = self.reflection(a, middle);
        let parallel = self.line(one, corner);
        let point = self.meeting_at(parallel, Self::AXIS, target.clone(), Constructible::zero());
        self.numbers.insert(target, point);
        point
    }

    fn square_root(&mut self, number: usize) -> usize {
        let (t, _) = self.coordinates(number);
        let root = self
            .tower
            .square_root(&t)
            .expect("the number under a root is not negative");
        if let Some(known) = self.numbers.get(&root) {
            return *known;
        }
        // NOTE: the height over the foot of a right triangle on the
        // diameter from `(-1, 0)` to `(t, 0)` is `\sqrt{t}`.
        let minus_one = self.negative(Self::UNIT);
        let middle = self.midpoint(minus_one, number);
        let circle = self.circle(middle, number);
        let axis = self.y_axis();
        let top = self.meeting_at(circle, axis, Constructible::zero(), root.clone());
        self.depth(top, root)
    }

    /// The point `(n, 0)` for an integer `n`, by doubling.
    fn integer(&mut self, n: &Z) -> usize {
        let zero = Z::from(0);
        let one = Z::from(1);
        if *n < zero {
            let positive = self.integer(&-n.clone());
            return self.negative(positive);
        }
        if *n == zero {
            return Self::ORIGIN;
        }
        if *n == one {
            return Self::UNIT;
        }
        let two = Z::from(2);
        let half = self.integer(&(n / &two));
        let doubled = self.sum(half, half);
        match n % &two == one {
            true => self.sum(doubled, Self::UNIT),
            false => doubled,
        }
    }

    /// The point `(t, 0)` for a constructible number `t`.
    fn number(&mut self, number: &Constructible) -> usize {
        if let Some(known) = self.numbers.get(number) {
            return *known;
        }
        let point = match number.as_quadratic() {
            None => {
                let q = number
                    .as_rational()
                    .expect("a number that is not quadratic is rational");
                let fraction = q.representative();
                let numerator = self.integer(fraction.numerator());
                match *fraction.denominator() == Z::from(1) {
                    true => numerator,
                    false => {
                        let denominator = self.integer(fraction.denominator());
                        self.quotient(numerator, denominator)
                    }
                }
            }
            Some(quadratic) => {
                let radicand = self.number(&quadratic.radicand);
                let root = self.square_root(radicand);
                let term = match quadratic.coefficient == Constructible::one() {
                    true => root,
                    false => {
                        let coefficient = self.number(&quadratic.coefficient);
                        self.product(coefficient, root)
                    }
                };
                match quadratic.base == Constructible::zero() {
                    true => term,
                    false => {
                        let base = self.number(&quadratic.base);
                        self.sum(base, term)
                    }
                }
            }
        };
        self.numbers.insert(number.clone(), point);
        point
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rational(text: &str) -> Constructible {
        Constructible::from(text.parse::<Q>().unwrap())
    }

    /// The construction of `number`, replayed, marks `(number, 0)`.
    fn drawn(tower: &SquareRootTower, number: &Constructible) -> RulerAndCompass {
        let construction = RulerAndCompass::constructing(tower, number);
        let points = construction.points(tower);
        let (x, y) = points[construction.result()].clone().unwrap();
        assert_eq!(&x, number);
        assert_eq!(y, Constructible::zero());
        construction
    }

    #[test]
    fn a_sum_is_drawn_by_a_reflection_in_a_midpoint() {
        let tower = SquareRootTower::new();
        let construction = drawn(&tower, &Constructible::from(3));
        assert!(construction.circles() <= 8);
    }

    #[test]
    fn rationals_are_drawn_as_quotients_of_integers() {
        let tower = SquareRootTower::new();
        for text in ["0", "1", "-1", "2", "-5", "7/2", "-3/4", "13/7", "22/7"] {
            drawn(&tower, &rational(text));
        }
    }

    #[test]
    fn a_product_and_a_quotient_of_irrational_numbers_are_drawn() {
        let tower = SquareRootTower::new();
        let two = tower.square_root(&Constructible::from(2)).unwrap();
        let three = tower.square_root(&Constructible::from(3)).unwrap();
        drawn(&tower, &two.clone().product(three.clone()));
        drawn(&tower, &two.clone().product(three.clone().reciprocal()));
        drawn(&tower, &two.clone().sum(three.negative()));
    }

    #[test]
    fn the_golden_ratio_is_drawn() {
        let tower = SquareRootTower::new();
        let five = tower.square_root(&Constructible::from(5)).unwrap();
        let golden = Constructible::one().sum(five).product(rational("1/2"));
        let construction = drawn(&tower, &golden);
        assert!(construction.to_string().contains("circle"));
    }

    #[test]
    fn a_nested_root_is_drawn() {
        let tower = SquareRootTower::new();
        let two = tower.square_root(&Constructible::from(2)).unwrap();
        let nested = tower.square_root(&Constructible::from(1).sum(two)).unwrap();
        drawn(&tower, &nested);
    }

    #[test]
    fn a_root_that_occurs_twice_is_drawn_once() {
        let tower = SquareRootTower::new();
        let two = tower.square_root(&Constructible::from(2)).unwrap();
        let alone = RulerAndCompass::constructing(&tower, &two);
        let twice = RulerAndCompass::constructing(
            &tower,
            &two.clone().product(two.clone().sum(Constructible::one())),
        );
        let points = twice.points(&tower);
        assert!(points[twice.result()].is_some());
        assert!(twice.steps().len() < 4 * alone.steps().len());
    }
}

#[cfg(test)]
mod heptadecagon {
    use super::*;

    /// `f(2 c)` for Gauss's polynomial of degree eight, which `2 cos(2 pi /
    /// 17)` is a root of.
    fn gauss(c: &Constructible) -> Constructible {
        let two_c = c.clone().product(Constructible::from(2));
        [1, -4, -10, 10, 15, -6, -7, 1, 1]
            .iter()
            .rev()
            .fold(Constructible::zero(), |sum, k| {
                sum.product(two_c.clone()).sum(Constructible::from(*k))
            })
    }

    #[test]
    fn the_cosine_of_the_central_angle_of_the_regular_heptadecagon_is_drawn() {
        // NOTE: Gauss's formula, `16 cos(2 pi / 17) = -1 + sqrt(17) +
        // sqrt(34 - 2 sqrt(17)) + 2 sqrt(17 + 3 sqrt(17) - sqrt(34 - 2
        // sqrt(17)) - 2 sqrt(34 + 2 sqrt(17)))`.
        let tower = SquareRootTower::new();
        let n = Constructible::from;
        let root = |x: &Constructible| tower.square_root(x).unwrap();
        let s17 = root(&n(17));
        let a = root(&(n(34) - n(2) * s17.clone()));
        let b = root(&(n(34) + n(2) * s17.clone()));
        let c = root(&(n(17) + n(3) * s17.clone() - a.clone() - n(2) * b));
        let sixteen_cosine = n(-1) + s17 + a + n(2) * c;
        let cosine = sixteen_cosine * Constructible::from("1/16".parse::<Q>().unwrap());
        assert_eq!(gauss(&cosine), Constructible::zero());

        let construction = RulerAndCompass::constructing(&tower, &cosine);
        let points = construction.points(&tower);
        let (x, y) = points[construction.result()].clone().unwrap();
        assert_eq!(x, cosine);
        assert_eq!(y, Constructible::zero());
        assert!(construction.steps().len() < 1000);
    }
}
