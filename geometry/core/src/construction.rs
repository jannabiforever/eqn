//! A construction: objects that depend on earlier objects.

use eqn_algebra::number::Q;

use crate::scalar::Scalar;
use crate::shape::Shape;

/// The position of an object in its [`Construction`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Id(pub usize);

/// An object and what it depends on.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Object {
    /// A point that can be moved. Its coordinates are rational, so every
    /// other object is exact over the algebraic numbers.
    Free { x: Q, y: Q },
    /// The line through two points.
    Line { through: [Id; 2] },
    /// The circle around a center that passes through a point.
    Circle { center: Id, through: Id },
    /// The `branch`-th point where two lines, segments or circles meet; see
    /// [`Shape::meeting`].
    Meeting {
        first: Id,
        second: Id,
        branch: usize,
    },
    /// The segment between two points.
    Segment { ends: [Id; 2] },
    /// The midpoint of two points.
    Midpoint { ends: [Id; 2] },
    /// The line through a point perpendicular to a line or segment.
    Perpendicular { through: Id, to: Id },
    /// The line through a point parallel to a line or segment.
    Parallel { through: Id, to: Id },
    /// The perpendicular bisector of two points.
    Bisector { ends: [Id; 2] },
    /// The polygon through three or more points, in order.
    Polygon { vertices: Vec<Id> },
}

impl Object {
    /// The objects this one is built from.
    pub fn dependencies(&self) -> Vec<Id> {
        match self {
            Self::Free { .. } => vec![],
            Self::Line { through } => through.to_vec(),
            Self::Circle { center, through } => vec![*center, *through],
            Self::Meeting { first, second, .. } => vec![*first, *second],
            Self::Segment { ends } | Self::Midpoint { ends } | Self::Bisector { ends } => {
                ends.to_vec()
            }
            Self::Perpendicular { through, to } | Self::Parallel { through, to } => {
                vec![*through, *to]
            }
            Self::Polygon { vertices } => vertices.clone(),
        }
    }

    /// Whether the object is a point.
    pub fn is_point(&self) -> bool {
        matches!(
            self,
            Self::Free { .. } | Self::Meeting { .. } | Self::Midpoint { .. }
        )
    }
}

/// A list of objects in which each depends only on earlier ones.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Construction {
    objects: Vec<Object>,
}

impl Construction {
    /// A construction with no objects.
    pub fn new() -> Self {
        Self::default()
    }

    /// The number of objects.
    pub fn len(&self) -> usize {
        self.objects.len()
    }

    /// Whether there are no objects.
    pub fn is_empty(&self) -> bool {
        self.objects.is_empty()
    }

    /// The objects, in the order they were added.
    pub fn objects(&self) -> &[Object] {
        &self.objects
    }

    /// The object `id`, if there is one.
    pub fn get(&self, id: Id) -> Option<&Object> {
        self.objects.get(id.0)
    }

    /// Adds `object`, or returns `None` if it depends on an object that does
    /// not exist yet.
    pub fn checked_add(&mut self, object: Object) -> Option<Id> {
        let known = object.dependencies().iter().all(|id| id.0 < self.len());
        known.then(|| {
            self.objects.push(object);
            Id(self.objects.len() - 1)
        })
    }

    /// Adds `object`.
    ///
    /// # Panics
    ///
    /// Panics if it depends on an object that does not exist yet.
    /// [`Self::checked_add`] returns `None` instead.
    pub fn add(&mut self, object: Object) -> Id {
        self.checked_add(object)
            .expect("an object depends on one that does not exist")
    }

    /// Moves the free point `id` to `(x, y)`. Returns whether `id` is a free
    /// point.
    pub fn move_free(&mut self, id: Id, x: Q, y: Q) -> bool {
        match self.objects.get_mut(id.0) {
            Some(Object::Free { x: old_x, y: old_y }) => {
                *old_x = x;
                *old_y = y;
                true
            }
            _ => false,
        }
    }

    /// Every object as a shape in the scalar `S`, in order.
    pub fn evaluate<S: Scalar>(&self) -> Vec<Shape<S>> {
        self.evaluate_until(|| false)
            .expect("an evaluation that is never cancelled finishes")
    }

    /// Like [`Self::evaluate`], in the context `context`, which the caller
    /// keeps. The numbers of a
    /// [`Constructible`](eqn_poly::constructible::Constructible) evaluation
    /// only combine with those of the same tower, so a caller that wants to
    /// describe the shapes afterwards needs the tower they were made in.
    pub fn evaluate_in<S: Scalar>(&self, context: &S::Context) -> Vec<Shape<S>> {
        self.evaluate_in_until(context, || false)
            .expect("an evaluation that is never cancelled finishes")
    }

    /// Like [`Self::evaluate`], but asks `cancelled` before each object and
    /// gives up with `None` as soon as it answers `true`.
    ///
    /// Exact evaluation can take very long: a meeting of two circles through
    /// the meeting of two circles through ... adds a nested square root at
    /// every step, and the degree of the number doubles. A single object
    /// cannot be interrupted, but the objects after it can be skipped.
    pub fn evaluate_until<S: Scalar>(&self, cancelled: impl Fn() -> bool) -> Option<Vec<Shape<S>>> {
        self.evaluate_in_until(&S::context(), cancelled)
    }

    /// [`Self::evaluate_until`] in the context `context`.
    pub fn evaluate_in_until<S: Scalar>(
        &self,
        context: &S::Context,
        cancelled: impl Fn() -> bool,
    ) -> Option<Vec<Shape<S>>> {
        let mut shapes: Vec<Shape<S>> = Vec::with_capacity(self.len());
        for object in &self.objects {
            if cancelled() {
                return None;
            }
            let shape = match object {
                Object::Free { x, y } => Shape::Point {
                    x: S::rational(x),
                    y: S::rational(y),
                },
                Object::Line { through } => {
                    Shape::line_through(&shapes[through[0].0], &shapes[through[1].0])
                }
                Object::Circle { center, through } => {
                    Shape::circle_around(&shapes[center.0], &shapes[through.0])
                }
                Object::Meeting {
                    first,
                    second,
                    branch,
                } => Shape::meeting(&shapes[first.0], &shapes[second.0], *branch, context),
                Object::Segment { ends } => {
                    Shape::segment_between(&shapes[ends[0].0], &shapes[ends[1].0])
                }
                Object::Midpoint { ends } => {
                    Shape::midpoint_of(&shapes[ends[0].0], &shapes[ends[1].0])
                }
                Object::Perpendicular { through, to } => {
                    Shape::perpendicular_through(&shapes[through.0], &shapes[to.0])
                }
                Object::Parallel { through, to } => {
                    Shape::parallel_through(&shapes[through.0], &shapes[to.0])
                }
                Object::Bisector { ends } => {
                    Shape::bisector_of(&shapes[ends[0].0], &shapes[ends[1].0])
                }
                Object::Polygon { vertices } => {
                    let corners: Vec<&Shape<S>> = vertices.iter().map(|id| &shapes[id.0]).collect();
                    Shape::polygon_through(&corners)
                }
            };
            shapes.push(shape);
        }
        Some(shapes)
    }
}

#[cfg(test)]
mod tests {
    use eqn_poly::constructible::{Constructible, SquareRootTower};
    use eqn_poly::real_algebraic::RealAlgebraic;

    use super::*;
    use crate::scalar::ratio;

    /// The exact shapes of `c` and the tower they were made in.
    fn exactly(c: &Construction) -> (Vec<Shape<Constructible>>, SquareRootTower) {
        let tower = <Constructible as Scalar>::context();
        (c.evaluate_in(&tower), tower)
    }

    /// A number within `1e-9` of `exact`, through the real algebraic numbers.
    fn approximately(exact: &Constructible) -> f64 {
        let interval = RealAlgebraic::from(exact).enclosed_within(&ratio(1, 1_000_000_000));
        (f64::rational(interval.lower()) + f64::rational(interval.upper())) / 2.0
    }

    fn free(x: i64, y: i64) -> Object {
        Object::Free {
            x: ratio(x, 1),
            y: ratio(y, 1),
        }
    }

    fn exact_point(shapes: &[Shape<Constructible>], id: Id) -> String {
        match &shapes[id.0] {
            Shape::Point { x, y } => format!("({x}, {y})"),
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn two_circles_of_radius_one_meet_at_the_corners_of_an_equilateral_triangle() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(free(1, 0));
        let first = c.add(Object::Circle {
            center: a,
            through: b,
        });
        let second = c.add(Object::Circle {
            center: b,
            through: a,
        });
        let up = c.add(Object::Meeting {
            first,
            second,
            branch: 0,
        });
        let down = c.add(Object::Meeting {
            first,
            second,
            branch: 1,
        });
        let (shapes, _tower) = exactly(&c);
        let up = exact_point(&shapes, up);
        let down = exact_point(&shapes, down);
        assert_eq!(up, "(1/2, 1/2*sqrt(3))", "{up} / {down}");
        assert_eq!(down, "(1/2, -1/2*sqrt(3))");
    }

    #[test]
    fn a_line_and_a_circle_meet_at_irrational_points_exactly() {
        let mut c = Construction::new();
        let o = c.add(free(0, 0));
        let e = c.add(free(1, 0));
        let d = c.add(free(1, 1));
        let circle = c.add(Object::Circle {
            center: o,
            through: e,
        });
        let diagonal = c.add(Object::Line { through: [o, d] });
        let p = c.add(Object::Meeting {
            first: diagonal,
            second: circle,
            branch: 0,
        });
        let q = c.add(Object::Meeting {
            first: diagonal,
            second: circle,
            branch: 1,
        });
        let (shapes, _tower) = exactly(&c);
        let points = [exact_point(&shapes, p), exact_point(&shapes, q)];
        assert_eq!(points[0], "(-1/2*sqrt(2), -1/2*sqrt(2))", "{points:?}");
        assert_eq!(points[1], "(1/2*sqrt(2), 1/2*sqrt(2))");
    }

    #[test]
    fn floating_and_exact_evaluation_agree_on_every_object() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(Object::Free {
            x: ratio(3, 1),
            y: ratio(1, 2),
        });
        let m = c.add(Object::Free {
            x: ratio(1, 1),
            y: ratio(2, 1),
        });
        let circle = c.add(Object::Circle {
            center: a,
            through: b,
        });
        let line = c.add(Object::Line { through: [m, b] });
        let p = c.add(Object::Meeting {
            first: circle,
            second: line,
            branch: 0,
        });
        let q = c.add(Object::Meeting {
            first: circle,
            second: line,
            branch: 1,
        });
        let through = c.add(Object::Line { through: [p, a] });
        let r = c.add(Object::Meeting {
            first: through,
            second: line,
            branch: 0,
        });
        let float = c.evaluate::<f64>();
        let (exact, _tower) = exactly(&c);
        for id in [p, q, r] {
            let (Shape::Point { x: fx, y: fy }, Shape::Point { x: ex, y: ey }) =
                (&float[id.0], &exact[id.0])
            else {
                panic!("object {id:?} should be a point");
            };
            assert!((fx - approximately(ex)).abs() < 1e-6, "{id:?}");
            assert!((fy - approximately(ey)).abs() < 1e-6, "{id:?}");
        }
    }

    #[test]
    fn constructible_and_real_algebraic_evaluation_give_the_same_numbers() {
        // Each step doubles the degree: the line through the previous point
        // and `o` meets the circle around it through `b`.
        let mut c = Construction::new();
        let o = c.add(free(0, 1));
        let b = c.add(free(1, 0));
        let mut current = c.add(free(2, 3));
        for _ in 0..2 {
            let circle = c.add(Object::Circle {
                center: current,
                through: b,
            });
            let line = c.add(Object::Line {
                through: [current, o],
            });
            current = c.add(Object::Meeting {
                first: line,
                second: circle,
                branch: 1,
            });
        }
        let (tower, algebraic) = (exactly(&c), c.evaluate::<RealAlgebraic>());
        let (Shape::Point { x, y }, Shape::Point { x: ax, y: ay }) =
            (&tower.0[current.0], &algebraic[current.0])
        else {
            panic!("the last object should be a point");
        };
        assert_eq!(&RealAlgebraic::from(x), ax);
        assert_eq!(&RealAlgebraic::from(y), ay);
    }

    #[test]
    fn a_tangent_meets_its_circle_once() {
        let mut c = Construction::new();
        let o = c.add(free(0, 0));
        let e = c.add(free(1, 0));
        let top = c.add(free(1, 1));
        let circle = c.add(Object::Circle {
            center: o,
            through: e,
        });
        let tangent = c.add(Object::Line { through: [e, top] });
        let first = c.add(Object::Meeting {
            first: tangent,
            second: circle,
            branch: 0,
        });
        let second = c.add(Object::Meeting {
            first: tangent,
            second: circle,
            branch: 1,
        });
        for shapes in [
            c.evaluate::<f64>()
                .iter()
                .map(|s| matches!(s, Shape::Missing))
                .collect::<Vec<_>>(),
            c.evaluate::<RealAlgebraic>()
                .iter()
                .map(|s| matches!(s, Shape::Missing))
                .collect(),
        ] {
            assert!(!shapes[first.0]);
            assert!(shapes[second.0]);
        }
    }

    #[test]
    fn parallel_lines_and_a_missed_circle_do_not_meet() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(free(1, 0));
        let a2 = c.add(free(0, 2));
        let b2 = c.add(free(1, 2));
        let far = c.add(free(5, 5));
        let l1 = c.add(Object::Line { through: [a, b] });
        let l2 = c.add(Object::Line { through: [a2, b2] });
        let circle = c.add(Object::Circle {
            center: far,
            through: far,
        });
        let small = c.add(Object::Circle {
            center: a,
            through: b,
        });
        let parallel = c.add(Object::Meeting {
            first: l1,
            second: l2,
            branch: 0,
        });
        let miss = c.add(Object::Meeting {
            first: l2,
            second: small,
            branch: 0,
        });
        let (shapes, _tower) = exactly(&c);
        assert!(matches!(shapes[parallel.0], Shape::Missing));
        assert!(matches!(shapes[miss.0], Shape::Missing));
        assert!(
            matches!(shapes[circle.0], Shape::Missing),
            "a circle through its own center"
        );
    }

    #[test]
    fn dragging_a_free_point_moves_what_depends_on_it() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(free(2, 0));
        let c1 = c.add(free(0, 2));
        let ab = c.add(Object::Line { through: [a, b] });
        let ac = c.add(Object::Line { through: [a, c1] });
        let corner = c.add(Object::Meeting {
            first: ab,
            second: ac,
            branch: 0,
        });
        assert!(c.move_free(a, ratio(1, 2), ratio(1, 4)));
        let (shapes, _tower) = exactly(&c);
        assert_eq!(exact_point(&shapes, corner), "(1/2, 1/4)");
        assert!(
            !c.move_free(ab, ratio(0, 1), ratio(0, 1)),
            "a line is not a free point"
        );
    }

    #[test]
    fn a_cancelled_evaluation_stops_before_the_next_object() {
        let mut c = Construction::new();
        c.add(free(0, 0));
        c.add(free(1, 0));
        let calls = std::cell::Cell::new(0);
        let result = c.evaluate_until::<f64>(|| {
            calls.set(calls.get() + 1);
            calls.get() > 1
        });
        assert!(result.is_none());
        assert_eq!(calls.get(), 2);
        assert!(c.evaluate_until::<f64>(|| false).is_some());
    }

    #[test]
    fn an_object_may_not_depend_on_a_later_one() {
        let mut c = Construction::new();
        assert!(
            c.checked_add(Object::Line {
                through: [Id(0), Id(1)]
            })
            .is_none()
        );
        assert!(c.is_empty());
    }

    /// Not a test of correctness: prints how long a chain of meetings takes.
    #[test]
    #[ignore = "timing probe, run with --release --nocapture"]
    fn chained_meetings_stay_fast_enough_to_recompute_after_a_drag() {
        let mut c = Construction::new();
        let mut previous = c.add(free(0, 0));
        let mut current = c.add(free(1, 0));
        for depth in 1..=6 {
            let first = c.add(Object::Circle {
                center: current,
                through: previous,
            });
            let second = c.add(Object::Circle {
                center: previous,
                through: current,
            });
            let next = c.add(Object::Meeting {
                first,
                second,
                branch: 0,
            });
            previous = current;
            current = next;
            let start = std::time::Instant::now();
            let (shapes, tower) = exactly(&c);
            println!(
                "depth {depth}: {:?}  {}",
                start.elapsed(),
                shapes[current.0].describe(&tower)
            );
        }
    }

    #[test]
    #[ignore = "timing probe, run with --release --nocapture"]
    fn chained_meetings_that_double_the_degree_each_step() {
        let mut c = Construction::new();
        let o = c.add(free(0, 1));
        let b = c.add(free(1, 0));
        let mut current = c.add(free(2, 3));
        for depth in 1..=8 {
            let circle = c.add(Object::Circle {
                center: current,
                through: b,
            });
            let line = c.add(Object::Line {
                through: [current, o],
            });
            current = c.add(Object::Meeting {
                first: line,
                second: circle,
                branch: 1,
            });
            let start = std::time::Instant::now();
            let (shapes, tower) = exactly(&c);
            let text = shapes[current.0].describe(&tower);
            println!("depth {depth}: {:?}  {} chars", start.elapsed(), text.len());
        }
    }

    fn text(shapes: &[Shape<Constructible>], tower: &SquareRootTower, id: Id) -> String {
        shapes[id.0].describe(tower)
    }

    #[test]
    fn a_midpoint_a_perpendicular_a_parallel_and_a_bisector_are_exact() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(free(4, 2));
        let p = c.add(free(1, 3));
        let ab = c.add(Object::Line { through: [a, b] });
        let mid = c.add(Object::Midpoint { ends: [a, b] });
        let perpendicular = c.add(Object::Perpendicular { through: p, to: ab });
        let parallel = c.add(Object::Parallel { through: p, to: ab });
        let bisector = c.add(Object::Bisector { ends: [a, b] });
        let (shapes, tower) = exactly(&c);
        assert_eq!(text(&shapes, &tower, mid), "(2, 1)");
        // 2x + y = 5 is perpendicular to x - 2y = 0 and passes through (1, 3).
        assert_eq!(
            text(&shapes, &tower, perpendicular),
            "x + (1/2)\u{b7}y - 5/2 = 0"
        );
        assert_eq!(text(&shapes, &tower, parallel), "x - 2\u{b7}y + 5 = 0");
        assert_eq!(
            text(&shapes, &tower, bisector),
            "x + (1/2)\u{b7}y - 5/2 = 0"
        );
    }

    #[test]
    fn a_segment_has_an_exact_length_and_meets_only_where_it_is() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(free(1, 2));
        let far = c.add(free(5, 0));
        let seg = c.add(Object::Segment { ends: [a, b] });
        let axis_point = c.add(free(1, 0));
        let ground = c.add(Object::Line {
            through: [a, axis_point],
        });
        let up = c.add(free(3, 3));
        let beyond = c.add(Object::Line { through: [up, far] });
        let on_segment = c.add(Object::Meeting {
            first: seg,
            second: ground,
            branch: 0,
        });
        let off_segment = c.add(Object::Meeting {
            first: seg,
            second: beyond,
            branch: 0,
        });
        let (shapes, tower) = exactly(&c);
        assert_eq!(text(&shapes, &tower, seg), "length sqrt(5)");
        assert_eq!(text(&shapes, &tower, on_segment), "(0, 0)");
        assert_eq!(text(&shapes, &tower, off_segment), "does not exist");
        let floats = c.evaluate::<f64>();
        assert!(matches!(floats[off_segment.0], Shape::Missing));
    }

    #[test]
    fn a_polygon_has_its_exact_area_whichever_way_it_runs() {
        let mut c = Construction::new();
        let a = c.add(free(0, 0));
        let b = c.add(free(3, 0));
        let d = c.add(free(0, 2));
        let counterclockwise = c.add(Object::Polygon {
            vertices: vec![a, b, d],
        });
        let clockwise = c.add(Object::Polygon {
            vertices: vec![a, d, b],
        });
        let two = c.add(Object::Polygon {
            vertices: vec![a, b],
        });
        let (shapes, tower) = exactly(&c);
        assert_eq!(text(&shapes, &tower, counterclockwise), "area 3");
        assert_eq!(text(&shapes, &tower, clockwise), "area 3");
        assert_eq!(text(&shapes, &tower, two), "does not exist");
    }

    #[test]
    #[ignore = "timing probe, run with --release --nocapture"]
    fn the_demo_after_a_drag_to_an_awkward_rational_point() {
        for (x, y) in [(2, 1), (11, 2), (11, 8)] {
            let mut c = Construction::new();
            let a = c.add(free(-1, 0));
            let b = c.add(Object::Free {
                x: ratio(x, 8),
                y: ratio(y, 8),
            });
            let first = c.add(Object::Circle {
                center: a,
                through: b,
            });
            let second = c.add(Object::Circle {
                center: b,
                through: a,
            });
            let up = c.add(Object::Meeting {
                first,
                second,
                branch: 0,
            });
            c.add(Object::Segment { ends: [a, b] });
            c.add(Object::Polygon {
                vertices: vec![a, b, up],
            });
            let start = std::time::Instant::now();
            let (shapes, tower) = exactly(&c);
            println!("B = ({x}/8, {y}/8): {:?}", start.elapsed());
            for shape in &shapes {
                println!("    {}", shape.describe(&tower));
            }
        }
    }
}
