//! The regular heptadecagon, drawn with straightedge and compass.
//!
//! Gauss showed in 1796 that the regular 17-gon can be constructed. The
//! reason is that `cos(2 pi / 17)` is a nest of square roots,
//! `16 cos(2 pi / 17) = -1 + sqrt(17) + sqrt(34 - 2 sqrt(17)) + 2 sqrt(17 + 3
//! sqrt(17) - sqrt(34 - 2 sqrt(17)) - 2 sqrt(34 + 2 sqrt(17)))`, and every
//! square root is one step of a straightedge and compass. eqn turns that
//! number into the steps ([`RulerAndCompass`]); this module adds the last
//! stretch: the unit circle, the vertical through `(cos(2 pi / 17), 0)` that
//! meets it in the first corner, and the other corners stepped off with the
//! compass.

use eqn_algebra::number::Q;
use eqn_poly::constructible::{Constructible, SquareRootTower};
use eqn_poly::ruler_and_compass::RulerAndCompass;

use crate::construction::{Construction, Id, Object};
use crate::shape::Shape;

/// The construction of the regular heptadecagon with a line of text for
/// every object.
#[derive(Clone, Debug)]
pub struct Heptadecagon {
    /// The objects, from the origin and the unit point to the polygon.
    pub construction: Construction,
    /// What each object is, one line per object.
    pub captions: Vec<String>,
    /// Where each part of the construction starts, as the index of its first
    /// object, with a heading.
    pub phases: Vec<(usize, String)>,
    /// The point `(cos(2 pi / 17), 0)`.
    pub cosine: Id,
    /// The corners, counterclockwise from the unit point.
    pub corners: Vec<Id>,
}

/// `cos(2 pi / 17)` as a constructible number of `tower`.
fn cosine(tower: &SquareRootTower) -> Constructible {
    let n = Constructible::from;
    let root = |x: &Constructible| tower.square_root(x).expect("the radicand is positive");
    let s17 = root(&n(17));
    let a = root(&(n(34) - n(2) * s17.clone()));
    let b = root(&(n(34) + n(2) * s17.clone()));
    let c = root(&(n(17) + n(3) * s17.clone() - a.clone() - n(2) * b));
    let sixteen_cosines = n(-1) + s17 + a + n(2) * c;
    sixteen_cosines * Constructible::from("1/16".parse::<Q>().expect("a rational literal"))
}

/// The coordinates of the point `id` in the `f64` evaluation of
/// `construction`.
fn at(construction: &Construction, id: Id) -> (f64, f64) {
    match &construction.evaluate::<f64>()[id.0] {
        Shape::Point { x, y } => (*x, *y),
        other => panic!("{id:?} should be a point, not {other:?}"),
    }
}

/// The regular heptadecagon around the origin with a corner at `(1, 0)`.
pub fn heptadecagon() -> Heptadecagon {
    let tower = SquareRootTower::new();
    let number = cosine(&tower);
    let ruler = RulerAndCompass::constructing(&tower, &number);
    let mut construction = Construction::from_steps(ruler.steps());
    let mut captions: Vec<String> = ruler.to_string().lines().map(str::to_owned).collect();
    let mut phases = vec![(0, "Draw cos(2\u{3c0}/17) from the unit length".to_owned())];
    let (origin, unit, axis) = (Id(0), Id(1), Id(2));
    let cosine = Id(ruler.result());
    captions[cosine.0].push_str(" = (cos(2\u{3c0}/17), 0): the number we wanted");

    phases.push((
        construction.len(),
        "The unit circle and the first corner".to_owned(),
    ));
    let circle = construction.add(Object::Circle {
        center: origin,
        through: unit,
    });
    captions.push(format!("C{} = circle around P0 through P1", circle.0));
    let upright = construction.add(Object::Perpendicular {
        through: cosine,
        to: axis,
    });
    captions.push(format!(
        "L{} = perpendicular to L2 through P{} (a standard construction of three circles)",
        upright.0, cosine.0
    ));
    let first = [0, 1]
        .into_iter()
        .map(|branch| Object::Meeting {
            first: upright,
            second: circle,
            branch,
        })
        .find_map(|object| {
            let mut trial = construction.clone();
            let id = trial.add(object.clone());
            (at(&trial, id).1 > 0.0).then_some(object)
        })
        .expect("the vertical meets the unit circle above the axis");
    let corner_one = construction.add(first);
    captions.push(format!(
        "P{} = the meeting of L{} and C{} above the axis: the first corner",
        corner_one.0, upright.0, circle.0
    ));

    phases.push((
        construction.len(),
        "Step the side around the circle".to_owned(),
    ));
    let mut corners = vec![unit, corner_one];
    for _ in 2..17 {
        let (previous, before) = (corners[corners.len() - 1], corners[corners.len() - 2]);
        let side = construction.add(Object::Circle {
            center: previous,
            through: before,
        });
        captions.push(format!(
            "C{} = circle around P{} through P{}",
            side.0, previous.0, before.0
        ));
        // The circle meets the unit circle in the corner before and in the
        // next one.
        let known = at(&construction, before);
        let branch = (0..2)
            .find(|branch| {
                let mut trial = construction.clone();
                let id = trial.add(Object::Meeting {
                    first: circle,
                    second: side,
                    branch: *branch,
                });
                let (x, y) = at(&trial, id);
                (x - known.0).hypot(y - known.1) > 1e-6
            })
            .expect("the circle meets the unit circle in a new corner");
        let corner = construction.add(Object::Meeting {
            first: circle,
            second: side,
            branch,
        });
        captions.push(format!(
            "P{} = the meeting of C{} and C{} that is not P{}: the next corner",
            corner.0, circle.0, side.0, before.0
        ));
        corners.push(corner);
    }

    phases.push((construction.len(), "Join the corners".to_owned()));
    let polygon = construction.add(Object::Polygon {
        vertices: corners.clone(),
    });
    captions.push(format!(
        "the polygon through the 17 corners P{}, ..., P{}",
        corners[0].0, corners[16].0
    ));
    debug_assert_eq!(captions.len(), construction.len(), "{polygon:?}");
    Heptadecagon {
        construction,
        captions,
        phases,
        cosine,
        corners,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_corners_are_the_seventeenth_roots_of_unity() {
        let drawing = heptadecagon();
        let shapes = drawing.construction.evaluate::<f64>();
        assert_eq!(drawing.corners.len(), 17);
        for (k, corner) in drawing.corners.iter().enumerate() {
            let angle = 2.0 * std::f64::consts::PI * k as f64 / 17.0;
            let Shape::Point { x, y } = &shapes[corner.0] else {
                panic!("corner {k} is not a point");
            };
            assert!((x - angle.cos()).abs() < 1e-7, "corner {k}: x = {x}");
            assert!((y - angle.sin()).abs() < 1e-7, "corner {k}: y = {y}");
        }
    }

    #[test]
    fn every_object_has_a_caption_and_every_phase_starts_inside() {
        let drawing = heptadecagon();
        assert_eq!(drawing.captions.len(), drawing.construction.len());
        assert!(
            drawing
                .phases
                .iter()
                .all(|(start, _)| *start < drawing.construction.len())
        );
        assert!(drawing.phases.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }

    #[test]
    fn the_cosine_takes_hundreds_of_steps_and_the_rest_a_few_dozen() {
        let drawing = heptadecagon();
        let cosine_steps = drawing.cosine.0 + 1;
        assert!(cosine_steps > 100 && cosine_steps < 1000, "{cosine_steps}");
        // The unit circle, the vertical and the first corner; two objects for
        // each of the other fifteen corners; the polygon.
        assert_eq!(drawing.construction.len(), cosine_steps + 3 + 15 * 2 + 1);
    }

    #[test]
    fn stepping_the_side_sixteen_times_closes_the_polygon_exactly() {
        let drawing = heptadecagon();
        let tower = <Constructible as crate::scalar::Scalar>::context();
        let shapes = drawing.construction.evaluate_in::<Constructible>(&tower);
        let corner = |k: usize| match &shapes[drawing.corners[k].0] {
            Shape::Point { x, y } => (x.clone(), y.clone()),
            other => panic!("corner {k} is {other:?}"),
        };
        // The last corner is the first one reflected in the axis, and the
        // first one is on the unit circle: both exactly, not within a
        // tolerance.
        let (x1, y1) = corner(1);
        let (x16, y16) = corner(16);
        assert_eq!(
            x1.clone() * x1.clone() + y1.clone() * y1.clone(),
            Constructible::one()
        );
        assert_eq!(x16, x1);
        assert_eq!(y16, -y1);
    }
}
