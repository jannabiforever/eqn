//! Exact shapes as mathematics: `(1/2, 1/2*sqrt(3))`, `x - y = 0`.
//!
//! A shape is described as [`Math`] trees, the neutral expression tree of
//! eqn, so that it can be written by any eqn printer (Unicode, LaTeX) or laid
//! out in two dimensions by a front end.

use std::cmp::Ordering;

use eqn_core::print::unicode::UnicodePrinter;
use eqn_core::print::{Math, ToMath};
use eqn_poly::real_algebraic::RealAlgebraic;

use crate::scalar::Scalar;
use crate::shape::Shape;

/// What a shape is, as mathematics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Description {
    /// The coordinates of a point.
    Point(Math, Math),
    /// The equation of a line or a circle.
    Equation(Math),
    /// The length of a segment.
    Length(Math),
    /// The area of a polygon.
    Area(Math),
    /// The object does not exist at the moment.
    Missing,
}

impl Description {
    /// One line of Unicode text.
    pub fn text(&self) -> String {
        let write = |math: &Math| math.printed(&UnicodePrinter::DEFAULT);
        match self {
            Self::Point(x, y) => format!("({}, {})", write(x), write(y)),
            Self::Equation(equation) => write(equation),
            Self::Length(length) => format!("length {}", write(length)),
            Self::Area(area) => format!("area {}", write(area)),
            Self::Missing => "does not exist".to_owned(),
        }
    }
}

impl Shape<RealAlgebraic> {
    /// The shape as mathematics.
    ///
    /// A line is divided by its first nonzero coefficient, so it reads
    /// `x + 2y - 3 = 0` or `y - 2 = 0`.
    pub fn description(&self) -> Description {
        match self {
            Self::Point { x, y } => Description::Point(x.to_math(), y.to_math()),
            Self::Line { a, b, c } => {
                let lead = if a.is_zero() { b } else { a };
                let (Some(a), Some(b), Some(c)) =
                    (a.quotient(lead), b.quotient(lead), c.quotient(lead))
                else {
                    return Description::Missing;
                };
                let terms = [(&a, Some("x")), (&b, Some("y")), (&c, None)]
                    .into_iter()
                    .filter(|(coefficient, _)| !coefficient.is_zero())
                    .map(|(coefficient, variable)| Self::term(coefficient, variable))
                    .collect();
                Description::Equation(Math::Equation(
                    Box::new(Self::sum(terms)),
                    Box::new(Math::Number("0".to_owned())),
                ))
            }
            Self::Circle { cx, cy, r2 } => Description::Equation(Math::Equation(
                Box::new(Math::Sum(vec![
                    Self::square_of_difference("x", cx),
                    Self::square_of_difference("y", cy),
                ])),
                Box::new(r2.to_math()),
            )),
            Self::Segment { .. } => match self.squared_length() {
                Some(length2) => match length2.square_root() {
                    Some(length) => Description::Length(length.to_math()),
                    None => Description::Missing,
                },
                None => Description::Missing,
            },
            Self::Polygon { .. } => match self.signed_area() {
                Some(area) if area.sign() == Ordering::Less => {
                    Description::Area(area.negative().to_math())
                }
                Some(area) => Description::Area(area.to_math()),
                None => Description::Missing,
            },
            Self::Missing => Description::Missing,
        }
    }

    /// One line of Unicode text, `(1/2, √3/2)`, `x − y = 0`.
    pub fn describe(&self) -> String {
        self.description().text()
    }

    /// `coefficient variable`, or `coefficient` without a variable, with the
    /// sign of the coefficient moved out as a negation.
    fn term(coefficient: &RealAlgebraic, variable: Option<&str>) -> Math {
        let negative = coefficient.sign() == Ordering::Less;
        let magnitude = if negative {
            coefficient.clone().negative()
        } else {
            coefficient.clone()
        };
        let term = match variable {
            None => magnitude.to_math(),
            Some(name) if magnitude == RealAlgebraic::one() => Math::Symbol(name.to_owned()),
            Some(name) => Math::Product {
                factors: vec![magnitude.to_math(), Math::Symbol(name.to_owned())],
                commutative: true,
            },
        };
        if negative {
            Math::Neg(Box::new(term))
        } else {
            term
        }
    }

    fn sum(mut terms: Vec<Math>) -> Math {
        if terms.len() == 1 {
            terms.remove(0)
        } else {
            Math::Sum(terms)
        }
    }

    /// `(x - c)^2`, or `x^2` when `c` is zero.
    fn square_of_difference(variable: &str, center: &RealAlgebraic) -> Math {
        let symbol = Math::Symbol(variable.to_owned());
        let base = if center.is_zero() {
            symbol
        } else {
            let shift = Self::term(&zero_minus(center), None);
            Math::Sum(vec![symbol, shift])
        };
        Math::Power(Box::new(base), Box::new(Math::Number("2".to_owned())))
    }
}

fn zero_minus(value: &RealAlgebraic) -> RealAlgebraic {
    value.clone().negative()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::construction::{Construction, Object};
    use crate::scalar::ratio;

    fn described(objects: &[Object]) -> Vec<String> {
        let mut construction = Construction::new();
        for object in objects {
            construction.add(object.clone());
        }
        construction
            .evaluate::<RealAlgebraic>()
            .iter()
            .map(Shape::describe)
            .collect()
    }

    fn free(x: i64, y: i64) -> Object {
        Object::Free {
            x: ratio(x, 1),
            y: ratio(y, 1),
        }
    }

    fn line(a: usize, b: usize) -> Object {
        use crate::construction::Id;
        Object::Line {
            through: [Id(a), Id(b)],
        }
    }

    #[test]
    fn a_diagonal_reads_x_minus_y() {
        let texts = described(&[free(0, 0), free(1, 1), line(0, 1)]);
        assert_eq!(texts[2], "x - y = 0");
    }

    #[test]
    fn a_horizontal_line_has_no_x_term() {
        let texts = described(&[free(0, 2), free(5, 2), line(0, 1)]);
        assert_eq!(texts[2], "y - 2 = 0");
    }

    #[test]
    fn a_slanted_line_is_divided_by_its_leading_coefficient() {
        let texts = described(&[free(0, 3), free(2, 0), line(0, 1)]);
        assert_eq!(texts[2], "x + (2/3)\u{b7}y - 2 = 0");
    }

    #[test]
    fn a_circle_around_the_origin_and_one_around_a_shifted_center() {
        use crate::construction::Id;
        let texts = described(&[
            free(0, 0),
            free(1, 0),
            Object::Circle {
                center: Id(0),
                through: Id(1),
            },
            free(-1, 2),
            Object::Circle {
                center: Id(3),
                through: Id(0),
            },
        ]);
        assert_eq!(texts[2], "x\u{b2} + y\u{b2} = 1");
        assert_eq!(texts[4], "(x + 1)\u{b2} + (y - 2)\u{b2} = 5");
    }

    #[test]
    fn an_irrational_coefficient_keeps_its_sign() {
        use crate::construction::Id;
        let texts = described(&[
            free(0, 0),
            free(1, 0),
            Object::Circle {
                center: Id(0),
                through: Id(1),
            },
            free(1, 1),
            line(0, 3),
            Object::Meeting {
                first: Id(4),
                second: Id(2),
                branch: 0,
            },
            free(0, 3),
            line(5, 6),
        ]);
        assert_eq!(texts[5], "(-1/2\u{b7}sqrt(2), -1/2\u{b7}sqrt(2))");
        assert_eq!(
            texts[7],
            "x - (-1/17 + (3/17)\u{b7}sqrt(2))\u{b7}y + (-3/17 + (9/17)\u{b7}sqrt(2)) = 0"
        );
    }
}
