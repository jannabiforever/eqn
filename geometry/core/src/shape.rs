//! Points, lines, segments, circles, polygons, and where they meet.

use crate::scalar::Scalar;

/// What an object of a construction is, evaluated in the scalar `S`.
#[derive(Clone, Debug)]
pub enum Shape<S> {
    /// The point `(x, y)`.
    Point { x: S, y: S },
    /// The line `a x + b y + c = 0`, with `(a, b)` not zero.
    Line { a: S, b: S, c: S },
    /// The circle `(x - cx)^2 + (y - cy)^2 = r2`, with `r2` positive.
    Circle { cx: S, cy: S, r2: S },
    /// The segment between two different points.
    Segment { from: (S, S), to: (S, S) },
    /// The polygon with these vertices, at least three, in order.
    Polygon { vertices: Vec<(S, S)> },
    /// An object that does not exist at the moment: a line through two equal
    /// points, or the second meeting of a tangent.
    Missing,
}

impl<S: Scalar> Shape<S> {
    /// The line through two points, or [`Shape::Missing`] if they coincide.
    pub fn line_through(p: &Self, q: &Self) -> Self {
        let (Self::Point { x: px, y: py }, Self::Point { x: qx, y: qy }) = (p, q) else {
            return Self::Missing;
        };
        let a = py.minus(qy);
        let b = qx.minus(px);
        if a.is_zero() && b.is_zero() {
            return Self::Missing;
        }
        let c = zero::<S>().minus(&a.times(px).plus(&b.times(py)));
        Self::Line { a, b, c }
    }

    /// The segment between two points, or [`Shape::Missing`] if they
    /// coincide.
    pub fn segment_between(p: &Self, q: &Self) -> Self {
        match (Self::line_through(p, q), p, q) {
            (Self::Line { .. }, Self::Point { x: px, y: py }, Self::Point { x: qx, y: qy }) => {
                Self::Segment {
                    from: (px.clone(), py.clone()),
                    to: (qx.clone(), qy.clone()),
                }
            }
            _ => Self::Missing,
        }
    }

    /// The midpoint of two points.
    pub fn midpoint_of(p: &Self, q: &Self) -> Self {
        let (Self::Point { x: px, y: py }, Self::Point { x: qx, y: qy }) = (p, q) else {
            return Self::Missing;
        };
        let two = S::integer(2);
        match (px.plus(qx).quotient(&two), py.plus(qy).quotient(&two)) {
            (Some(x), Some(y)) => Self::Point { x, y },
            _ => Self::Missing,
        }
    }

    /// The line through the point `through` perpendicular to the line or
    /// segment `to`.
    pub fn perpendicular_through(through: &Self, to: &Self) -> Self {
        let (Self::Point { x, y }, Some((a, b, _))) = (through, to.coefficients()) else {
            return Self::Missing;
        };
        let c = b.times(x).minus(&a.times(y));
        Self::Line {
            a: zero::<S>().minus(&b),
            b: a,
            c,
        }
    }

    /// The line through the point `through` parallel to the line or segment
    /// `to`.
    pub fn parallel_through(through: &Self, to: &Self) -> Self {
        let (Self::Point { x, y }, Some((a, b, _))) = (through, to.coefficients()) else {
            return Self::Missing;
        };
        let c = zero::<S>().minus(&a.times(x).plus(&b.times(y)));
        Self::Line { a, b, c }
    }

    /// The perpendicular bisector of two points.
    pub fn bisector_of(p: &Self, q: &Self) -> Self {
        let (Self::Point { x: px, y: py }, Self::Point { x: qx, y: qy }) = (p, q) else {
            return Self::Missing;
        };
        let (a, b) = (qx.minus(px), qy.minus(py));
        if a.is_zero() && b.is_zero() {
            return Self::Missing;
        }
        let two = S::integer(2);
        // The midpoint `(px + qx, py + qy) / 2` lies on `a x + b y + c = 0`.
        let doubled = a.times(&px.plus(qx)).plus(&b.times(&py.plus(qy)));
        match doubled.quotient(&two) {
            Some(half) => Self::Line {
                a,
                b,
                c: zero::<S>().minus(&half),
            },
            None => Self::Missing,
        }
    }

    /// The polygon through the points, or [`Shape::Missing`] unless there
    /// are at least three and all exist.
    pub fn polygon_through(vertices: &[&Self]) -> Self {
        let points: Option<Vec<(S, S)>> = vertices
            .iter()
            .map(|shape| match shape {
                Self::Point { x, y } => Some((x.clone(), y.clone())),
                _ => None,
            })
            .collect();
        match points {
            Some(vertices) if vertices.len() >= 3 => Self::Polygon { vertices },
            _ => Self::Missing,
        }
    }

    /// The signed area of a polygon, positive when it runs counterclockwise,
    /// by the shoelace formula.
    pub fn signed_area(&self) -> Option<S> {
        let Self::Polygon { vertices } = self else {
            return None;
        };
        let mut twice = zero::<S>();
        for (index, (x1, y1)) in vertices.iter().enumerate() {
            let (x2, y2) = &vertices[(index + 1) % vertices.len()];
            twice = twice.plus(&x1.times(y2).minus(&x2.times(y1)));
        }
        twice.quotient(&S::integer(2))
    }

    /// The squared length of a segment.
    pub fn squared_length(&self) -> Option<S> {
        let Self::Segment { from, to } = self else {
            return None;
        };
        let (dx, dy) = (to.0.minus(&from.0), to.1.minus(&from.1));
        Some(dx.times(&dx).plus(&dy.times(&dy)))
    }

    /// `(a, b, c)` of the line `a x + b y + c = 0` that is, or carries,
    /// this shape: a line, or the line through a segment.
    pub fn coefficients(&self) -> Option<(S, S, S)> {
        match self {
            Self::Line { a, b, c } => Some((a.clone(), b.clone(), c.clone())),
            Self::Segment { from, to } => {
                let point = |p: &(S, S)| Self::Point {
                    x: p.0.clone(),
                    y: p.1.clone(),
                };
                match Self::line_through(&point(from), &point(to)) {
                    Self::Line { a, b, c } => Some((a, b, c)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether the point `(x, y)`, which is on the line through this
    /// segment, lies on the segment itself. Anything that is not a segment
    /// holds every point.
    fn holds_collinear_point(&self, x: &S, y: &S) -> bool {
        let Self::Segment { from, to } = self else {
            return true;
        };
        let (dx, dy) = (to.0.minus(&from.0), to.1.minus(&from.1));
        let along = x
            .minus(&from.0)
            .times(&dx)
            .plus(&y.minus(&from.1).times(&dy));
        let length = dx.times(&dx).plus(&dy.times(&dy));
        !along.sign().is_lt() && !length.minus(&along).sign().is_lt()
    }

    /// The circle around a center that passes through a point, or
    /// [`Shape::Missing`] if they coincide.
    pub fn circle_around(center: &Self, through: &Self) -> Self {
        let (Self::Point { x: cx, y: cy }, Self::Point { x: px, y: py }) = (center, through) else {
            return Self::Missing;
        };
        let dx = px.minus(cx);
        let dy = py.minus(cy);
        let r2 = dx.times(&dx).plus(&dy.times(&dy));
        if r2.is_zero() {
            return Self::Missing;
        }
        Self::Circle {
            cx: cx.clone(),
            cy: cy.clone(),
            r2,
        }
    }

    /// The `branch`-th point where two objects meet.
    ///
    /// Two lines meet in at most one point, branch 0. A line and a circle,
    /// or two circles, meet in at most two: branch 0 lies in the direction
    /// `(-b, a)` of the line, or of the radical line of the circles, from
    /// the foot of the perpendicular from the center, and branch 1 opposite.
    /// A tangent has only branch 0. A segment meets as the line through it
    /// does, except that a meeting off the segment does not exist, so one
    /// branch can be missing while the other is not.
    pub fn meeting(first: &Self, second: &Self, branch: usize, context: &S::Context) -> Self {
        let carrier = |shape: &Self| match shape {
            Self::Segment { .. } => shape
                .coefficients()
                .map_or(Self::Missing, |(a, b, c)| Self::Line { a, b, c }),
            other => other.clone(),
        };
        let (carrier_first, carrier_second) = (carrier(first), carrier(second));
        let found = match (&carrier_first, &carrier_second) {
            (Self::Line { .. }, Self::Line { .. }) => {
                Self::lines_meeting(&carrier_first, &carrier_second, branch)
            }
            (Self::Line { .. }, Self::Circle { .. }) => {
                Self::line_circle_meeting(&carrier_first, &carrier_second, branch, context)
            }
            (Self::Circle { .. }, Self::Line { .. }) => {
                Self::line_circle_meeting(&carrier_second, &carrier_first, branch, context)
            }
            (Self::Circle { .. }, Self::Circle { .. }) => {
                Self::circles_meeting(&carrier_first, &carrier_second, branch, context)
            }
            _ => Self::Missing,
        };
        match &found {
            Self::Point { x, y }
                if !first.holds_collinear_point(x, y) || !second.holds_collinear_point(x, y) =>
            {
                Self::Missing
            }
            _ => found,
        }
    }

    fn lines_meeting(first: &Self, second: &Self, branch: usize) -> Self {
        let (
            Self::Line {
                a: a1,
                b: b1,
                c: c1,
            },
            Self::Line {
                a: a2,
                b: b2,
                c: c2,
            },
        ) = (first, second)
        else {
            return Self::Missing;
        };
        let det = a1.times(b2).minus(&a2.times(b1));
        if branch != 0 || det.is_zero() {
            return Self::Missing;
        }
        let x = b1.times(c2).minus(&b2.times(c1)).quotient(&det);
        let y = c1.times(a2).minus(&c2.times(a1)).quotient(&det);
        match (x, y) {
            (Some(x), Some(y)) => Self::Point { x, y },
            _ => Self::Missing,
        }
    }

    fn line_circle_meeting(
        line: &Self,
        circle: &Self,
        branch: usize,
        context: &S::Context,
    ) -> Self {
        let (Self::Line { a, b, c }, Self::Circle { cx, cy, r2 }) = (line, circle) else {
            return Self::Missing;
        };
        let normal2 = a.times(a).plus(&b.times(b));
        let offset = a.times(cx).plus(&b.times(cy)).plus(c);
        // The foot of the perpendicular from the center, and the half chord
        // `sqrt(discriminant) / normal2` along `(-b, a)`.
        let discriminant = r2.times(&normal2).minus(&offset.times(&offset));
        let sign = discriminant.sign();
        if sign.is_lt() || (sign.is_eq() && branch > 0) || branch > 1 {
            return Self::Missing;
        }
        let Some(scale) = offset.quotient(&normal2) else {
            return Self::Missing;
        };
        let foot_x = cx.minus(&a.times(&scale));
        let foot_y = cy.minus(&b.times(&scale));
        let Some(half) = discriminant
            .square_root(context)
            .and_then(|root| root.quotient(&normal2))
        else {
            return Self::Missing;
        };
        let half = if branch == 0 {
            half
        } else {
            zero::<S>().minus(&half)
        };
        Self::Point {
            x: foot_x.minus(&half.times(b)),
            y: foot_y.plus(&half.times(a)),
        }
    }

    fn circles_meeting(first: &Self, second: &Self, branch: usize, context: &S::Context) -> Self {
        let (
            Self::Circle {
                cx: x1,
                cy: y1,
                r2: r1,
            },
            Self::Circle { cx: x2, cy: y2, r2 },
        ) = (first, second)
        else {
            return Self::Missing;
        };
        // Subtracting the two equations leaves the radical line.
        let two = S::integer(2);
        let a = two.times(&x2.minus(x1));
        let b = two.times(&y2.minus(y1));
        if a.is_zero() && b.is_zero() {
            return Self::Missing;
        }
        let power1 = x1.times(x1).plus(&y1.times(y1)).minus(r1);
        let power2 = x2.times(x2).plus(&y2.times(y2)).minus(r2);
        let radical = Self::Line {
            a,
            b,
            c: power1.minus(&power2),
        };
        Self::line_circle_meeting(&radical, first, branch, context)
    }
}

fn zero<S: Scalar>() -> S {
    S::integer(0)
}
