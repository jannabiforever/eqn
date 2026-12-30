//! Points, lines and circles, and where they meet.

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
    /// A tangent has only branch 0.
    pub fn meeting(first: &Self, second: &Self, branch: usize) -> Self {
        match (first, second) {
            (Self::Line { .. }, Self::Line { .. }) => Self::lines_meeting(first, second, branch),
            (Self::Line { .. }, Self::Circle { .. }) => {
                Self::line_circle_meeting(first, second, branch)
            }
            (Self::Circle { .. }, Self::Line { .. }) => {
                Self::line_circle_meeting(second, first, branch)
            }
            (Self::Circle { .. }, Self::Circle { .. }) => {
                Self::circles_meeting(first, second, branch)
            }
            _ => Self::Missing,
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

    fn line_circle_meeting(line: &Self, circle: &Self, branch: usize) -> Self {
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
            .square_root()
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

    fn circles_meeting(first: &Self, second: &Self, branch: usize) -> Self {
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
        Self::line_circle_meeting(&radical, first, branch)
    }
}

fn zero<S: Scalar>() -> S {
    S::integer(0)
}
