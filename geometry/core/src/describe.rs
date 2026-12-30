//! Exact shapes as text: `(1/2, 1/2*sqrt(3))`, `x - y = 0`.

use std::cmp::Ordering;

use eqn_poly::real_algebraic::RealAlgebraic;

use crate::scalar::Scalar;
use crate::shape::Shape;

impl Shape<RealAlgebraic> {
    /// The coordinates of a point, the equation of a line or a circle, or
    /// `"does not exist"`.
    ///
    /// A line is divided by its first nonzero coefficient, so it reads
    /// `x + 2*y - 3 = 0` or `y - 2 = 0`.
    pub fn describe(&self) -> String {
        match self {
            Self::Point { x, y } => format!("({x}, {y})"),
            Self::Line { a, b, c } => {
                let lead = if a.is_zero() { b } else { a };
                let (Some(a), Some(b), Some(c)) =
                    (a.quotient(lead), b.quotient(lead), c.quotient(lead))
                else {
                    return "does not exist".to_owned();
                };
                let mut text = String::new();
                for (coefficient, variable) in [(&a, "x"), (&b, "y")] {
                    if !coefficient.is_zero() {
                        Self::append_term(&mut text, coefficient, variable);
                    }
                }
                if !c.is_zero() {
                    Self::append_term(&mut text, &c, "");
                }
                format!("{text} = 0")
            }
            Self::Circle { cx, cy, r2 } => format!(
                "{} + {} = {r2}",
                Self::square_of_difference("x", cx),
                Self::square_of_difference("y", cy),
            ),
            Self::Missing => "does not exist".to_owned(),
        }
    }

    fn rational_text(value: &RealAlgebraic) -> Option<String> {
        value.as_rational().map(|_| value.to_string())
    }

    /// Appends `+ coefficient*variable` or `- ...`, with the sign of a
    /// rational coefficient moved out in front.
    fn append_term(text: &mut String, coefficient: &RealAlgebraic, variable: &str) {
        let negative = coefficient.sign() == Ordering::Less;
        let magnitude = if negative {
            coefficient.clone().negative()
        } else {
            coefficient.clone()
        };
        let rational = coefficient.as_rational().is_some();
        let unit = magnitude == RealAlgebraic::one();
        let body = match (rational, variable.is_empty()) {
            (true, false) if unit => variable.to_owned(),
            (true, true) => magnitude.to_string(),
            (true, false) => format!("{magnitude}*{variable}"),
            (false, true) => format!("({coefficient})"),
            (false, false) => format!("({coefficient})*{variable}"),
        };
        match (text.is_empty(), negative && rational) {
            (true, true) => text.push_str(&format!("-{body}")),
            (true, false) => text.push_str(&body),
            (false, true) => text.push_str(&format!(" - {body}")),
            (false, false) => text.push_str(&format!(" + {body}")),
        }
    }

    /// `(x - c)^2`, or `x^2` when `c` is zero.
    fn square_of_difference(variable: &str, center: &RealAlgebraic) -> String {
        if center.is_zero() {
            return format!("{variable}^2");
        }
        let negative = center.sign() == Ordering::Less;
        match (Self::rational_text(center), negative) {
            (Some(_), true) => format!("({variable} + {})^2", center.clone().negative()),
            (Some(_), false) => format!("({variable} - {center})^2"),
            (None, _) => format!("({variable} - ({center}))^2"),
        }
    }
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
        assert_eq!(texts[2], "x + 2/3*y - 2 = 0");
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
        assert_eq!(texts[2], "x^2 + y^2 = 1");
        assert_eq!(texts[4], "(x + 1)^2 + (y - 2)^2 = 5");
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
        assert_eq!(texts[5], "(-1/2*sqrt(2), -1/2*sqrt(2))");
        assert!(texts[7].contains("(-"), "{}", texts[7]);
    }
}
