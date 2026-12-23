use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_analysis::ElementaryExpr;
use eqn_analysis::rewriter::ElementaryRewriter;
use eqn_core::evaluate::{Assignment, Evaluate};
use eqn_core::rewriter::Expression;
use eqn_core::symbol::Symbol;

type Expr = ElementaryExpr<(QAdd, QMul)>;

fn expr(source: &str) -> Expr {
    source.parse().unwrap()
}

fn q(source: &str) -> Q {
    expr(source).evaluate(&Assignment::new()).unwrap()
}

#[test]
fn evaluating_an_elementary_expression_agrees_with_substituting_constants_and_rewriting() {
    let rewriter = ElementaryRewriter::new();

    for source in [
        "x^2 + 2*x*y - 1/x",
        "(x + y)^-2",
        "x*y^3 - x/y",
        "exp(x - x) + y",
    ] {
        let expr = expr(source);
        for (x, y) in [("2", "1/3"), ("-1", "5"), ("1/2", "-7")] {
            let assignment = Assignment::from([("x", q(x)), ("y", q(y))]);
            let substituted = expr
                .clone()
                .substituted(Symbol::new("x"), &Expr::Const(q(x)))
                .substituted(Symbol::new("y"), &Expr::Const(q(y)));
            let value = expr.evaluate(&assignment).unwrap();

            assert_eq!(
                substituted.rewrite(&rewriter),
                Expr::Const(value),
                "{source} at x = {x}, y = {y}"
            );
        }
    }
}

#[test]
fn an_elementary_function_at_its_trivial_point_has_its_value() {
    for (source, value) in [
        ("exp(x)", "1"),
        ("cos(x)", "1"),
        ("sin(x)", "0"),
        ("log(x + 1)", "0"),
        ("exp(sin(x)) + cos(sin(x * 3))", "2"),
    ] {
        assert_eq!(
            expr(source).evaluate(&Assignment::from([("x", q("0"))])),
            Ok(q(value)),
            "{source}"
        );
    }
}

#[test]
fn an_elementary_function_at_another_point_stays_symbolic() {
    let exp_of_one = expr("exp(x) + 1").evaluate_partially(&Assignment::from([("x", q("1"))]));

    assert_eq!(
        exp_of_one,
        Expr::Add(vec![
            Expr::elementary(eqn_analysis::Elementary::Exp, Expr::Const(q("1"))),
            Expr::Const(q("1")),
        ])
    );
    let error = expr("exp(x)")
        .evaluate(&Assignment::from([("x", q("1"))]))
        .unwrap_err();
    assert!(error.unassigned().is_empty());
    assert_eq!(error.to_string(), "the expression has no value in its set");
}

#[test]
fn the_inverse_of_zero_is_not_evaluated() {
    let pending = expr("1/x").evaluate_partially(&Assignment::from([("x", q("0"))]));

    assert_eq!(
        pending,
        Expr::Mul(vec![
            Expr::Const(q("1")),
            Expr::Pow {
                base: Box::new(Expr::Const(q("0"))),
                exponent: -1
            }
        ])
    );
}

#[test]
fn the_variable_of_a_derivative_is_not_replaced_by_its_value() {
    let derivative = expr("D(x^2, x) + y");
    let assignment = Assignment::from([("x", q("3")), ("y", q("5"))]);

    assert_eq!(
        derivative.evaluate_partially(&assignment),
        Expr::Add(vec![expr("D(x^2, x)"), Expr::Const(q("5"))])
    );
}

#[test]
fn a_symbol_other_than_the_variable_of_a_derivative_is_replaced_inside_it() {
    let derivative = expr("D(a*x^2, x)");

    assert_eq!(
        derivative.evaluate_partially(&Assignment::from([("a", q("3")), ("x", q("2"))])),
        expr("D(3*x^2, x)")
    );
}
