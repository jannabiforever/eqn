//! The notebook output of the library's own expression types.

#![cfg(feature = "jupyter")]

use eqn::algebra::group::GroupExpr;
use eqn::algebra::number::{Q, ZAdd};
use eqn::core::print::jupyter::{EvcxrDisplay, MimeBundle};

#[test]
fn a_rational_is_shown_as_a_typeset_fraction() {
    let bundle = MimeBundle::of(&"3/2".parse::<Q>().unwrap());
    assert_eq!(bundle.plain(), "3/2");
    assert_eq!(bundle.latex(), "$$\\frac{3}{2}$$");
}

#[test]
fn a_group_expression_is_shown_with_its_own_notation() {
    let expr = "x + y - x".parse::<GroupExpr<(ZAdd,)>>().unwrap();
    let bundle = MimeBundle::of(&expr);
    assert_eq!(bundle.plain(), expr.to_string());
    assert_eq!(bundle.latex(), "$$x + y - x$$");
    // NOTE: this is the call evcxr generates for the last expression of a
    // cell.
    expr.evcxr_display();
}
