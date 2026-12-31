//! Straightedge-and-compass steps from eqn as the objects of a construction.
//!
//! [`RulerAndCompass`](eqn_poly::ruler_and_compass::RulerAndCompass) lists the
//! steps that draw a constructible number: points, the line through two
//! points, the circle around a point through another, and the point where two
//! curves meet. Each step is one object here, in the same order, so the
//! number of a step is the [`Id`] of its object. The rule that says which of
//! two meetings is branch 0 is the same on both sides, so a step means the same
//! point as its object.

use eqn_poly::ruler_and_compass::Step;

use crate::construction::{Construction, Id, Object};

impl Construction {
    /// The construction whose objects are `steps`, one object per step.
    ///
    /// # Panics
    ///
    /// Panics if a step names a step that does not come before it, which a
    /// list from `RulerAndCompass` never does.
    pub fn from_steps(steps: &[Step]) -> Self {
        let mut construction = Self::new();
        for step in steps {
            let object = match step {
                Step::Point { x, y } => Object::Free {
                    x: x.clone(),
                    y: y.clone(),
                },
                Step::Line { through } => Object::Line {
                    through: [Id(through[0]), Id(through[1])],
                },
                Step::Circle { center, through } => Object::Circle {
                    center: Id(*center),
                    through: Id(*through),
                },
                Step::Meeting {
                    first,
                    second,
                    branch,
                } => Object::Meeting {
                    first: Id(*first),
                    second: Id(*second),
                    branch: *branch,
                },
            };
            construction
                .checked_add(object)
                .expect("a step uses only steps before it");
        }
        construction
    }
}

#[cfg(test)]
mod tests {
    use eqn_poly::constructible::{Constructible, SquareRootTower};
    use eqn_poly::ruler_and_compass::RulerAndCompass;

    use super::*;
    use crate::scalar::Scalar;
    use crate::shape::Shape;

    #[test]
    fn the_objects_of_a_construction_are_the_points_the_steps_mark() {
        let tower = SquareRootTower::new();
        // 1 + sqrt(2) + sqrt(3) takes two roots and several meetings.
        let root = |n: i64| tower.square_root(&Constructible::from(n)).unwrap();
        let number = Constructible::one().sum(root(2)).sum(root(3));
        let construction = RulerAndCompass::constructing(&tower, &number);
        let objects = Construction::from_steps(construction.steps());
        assert_eq!(objects.len(), construction.steps().len());

        let context = <Constructible as Scalar>::context();
        let shapes = objects.evaluate_in::<Constructible>(&context);
        let steps = construction.points(&tower);
        for (index, expected) in steps.iter().enumerate() {
            match (&shapes[index], expected) {
                (Shape::Point { x, y }, Some((ex, ey))) => {
                    // The two evaluations use different towers, so compare as
                    // real algebraic numbers.
                    assert_eq!(
                        eqn_poly::real_algebraic::RealAlgebraic::from(x),
                        eqn_poly::real_algebraic::RealAlgebraic::from(ex),
                        "step {index}"
                    );
                    assert_eq!(
                        eqn_poly::real_algebraic::RealAlgebraic::from(y),
                        eqn_poly::real_algebraic::RealAlgebraic::from(ey),
                        "step {index}"
                    );
                }
                (Shape::Line { .. } | Shape::Circle { .. }, None) => {}
                (other, expected) => panic!("step {index}: {other:?} against {expected:?}"),
            }
        }
    }
}
