use std::fmt;

use eqn_core::print::plain::Plain;
use eqn_core::print::{Math, ToMath};

use crate::{DifferentialForm, Manifold, ZeroForm};

/// 0-forms as their ring writes them, sums, wedge products and exterior
/// derivatives.
impl<M: Manifold> ToMath for DifferentialForm<M>
where
    ZeroForm<M>: ToMath,
{
    fn to_math(&self) -> Math {
        match self {
            Self::Scalar(function) => function.to_math(),
            Self::Neg(inner) => Math::Neg(Box::new(inner.to_math())),
            Self::Add(terms) => Math::Sum(terms.iter().map(ToMath::to_math).collect()),
            Self::Wedged(factors) => Math::Wedge(factors.iter().map(ToMath::to_math).collect()),
            Self::Differential(inner) => Math::Differential(Box::new(inner.to_math())),
        }
    }
}

/// The [`Plain`] text of the form, which [`FromStr`](std::str::FromStr)
/// reads back.
impl<M: Manifold> fmt::Display for DifferentialForm<M>
where
    ZeroForm<M>: ToMath,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_math().write(&Plain, f)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::print::ToMath;

    use super::*;
    use crate::tests::Plane;

    type Form = DifferentialForm<Plane>;

    #[test]
    fn printed_forms_parse_back_to_the_same_tree() {
        for text in [
            "dx",
            "(x*y) \u{2227} dx",
            "dx \u{2227} dy - dy \u{2227} dx",
            "-(dx \u{2227} dy)",
            "d(x^2 + y)",
            "d(sin(x)) + (x + 1) \u{2227} dy",
            "d(dx)",
        ] {
            let form: Form = text.parse().unwrap();
            assert_eq!(form.to_string(), text);
            assert_eq!(form.to_string().parse::<Form>().unwrap(), form);
        }
    }

    #[test]
    fn forms_render_with_wedges_and_differentials() {
        let latex = |text: &str| text.parse::<Form>().unwrap().latex().to_string();
        assert_eq!(latex("x*y \u{2227} dx"), "x y \\wedge dx");
        assert_eq!(
            latex("dx \u{2227} dy - dy \u{2227} dx"),
            "dx \\wedge dy - dy \\wedge dx"
        );
        assert_eq!(latex("d(x^2 + y)"), "d\\left(x^{2} + y\\right)");
        assert_eq!(
            latex("(x + 1) \u{2227} d theta"),
            "\\left(x + 1\\right) \\wedge d\\theta"
        );
    }
}
