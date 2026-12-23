use eqn_algebra::group::GroupExpr;
use eqn_algebra::group::rewriter::AbelianGroupRewriter;
use eqn_algebra::lattice::{And, LatticeExpr, Or, Truth};
use eqn_algebra::monoid::MonoidExpr;
use eqn_algebra::number::{NAdd, NMul, ZAdd, ZMul};
use eqn_algebra::ring::rewriter::CommutativeRingRewriter;
use eqn_algebra::ring::{RingExpr, SemiRingExpr};
use eqn_core::evaluate::{Assignment, Evaluate};
use eqn_core::rewriter::Expression;
use eqn_core::set::{N, Z};
use eqn_core::symbol::Symbol;

type Ring = RingExpr<(ZAdd, ZMul)>;

fn z(n: i64) -> Z {
    Z::from(n)
}

fn ring(source: &str) -> Ring {
    source.parse().unwrap()
}

#[test]
fn evaluating_a_ring_expression_agrees_with_substituting_constants_and_rewriting() {
    let sources = [
        "x^2 + 3*x*y - y",
        "(x - y)^3",
        "x*y*x - y*x*x",
        "-(x + 1)*(y - 2) + x^4",
        "x^10 - y^10",
        "7",
    ];
    let assignments = [(0, 0), (1, -1), (3, 5), (-4, 2), (2, 7)];
    let rewriter = CommutativeRingRewriter::new();

    for source in sources {
        let expr = ring(source);
        for (x, y) in assignments {
            let assignment = Assignment::from([("x", z(x)), ("y", z(y))]);
            let substituted = expr
                .clone()
                .substituted(Symbol::new("x"), &Ring::Const(z(x)))
                .substituted(Symbol::new("y"), &Ring::Const(z(y)));
            let value = expr.evaluate(&assignment).unwrap();

            assert_eq!(
                substituted.rewrite(&rewriter),
                Ring::Const(value),
                "{source} at x = {x}, y = {y}"
            );
        }
    }
}

#[test]
fn a_ring_expression_evaluates_to_its_value_at_the_assignment() {
    let expr = ring("x^2 + 3*x*y - y");

    assert_eq!(
        expr.evaluate(&Assignment::from([("x", z(2)), ("y", z(-5))])),
        Ok(z(4 - 30 + 5))
    );
}

#[test]
fn a_large_power_of_a_constant_is_its_exact_power() {
    let expr = ring("x^1000");

    assert_eq!(
        expr.evaluate(&Assignment::from([("x", z(3))])),
        Ok(Z::from(3).pow(1000))
    );
}

#[test]
fn evaluating_in_two_steps_is_evaluating_in_one() {
    let expr = ring("x^2 + 3*x*y - y*z");
    let first = Assignment::from([("x", z(2))]);
    let rest = Assignment::from([("y", z(-5)), ("z", z(3))]);
    let all = Assignment::from([("x", z(2)), ("y", z(-5)), ("z", z(3))]);

    assert_eq!(
        expr.evaluate_partially(&first).evaluate(&rest),
        expr.evaluate(&all)
    );
}

#[test]
fn a_partial_assignment_leaves_the_unassigned_symbols_in_the_expression() {
    let expr = ring("x + y * 2");
    let assignment = Assignment::from([("y", z(5))]);

    let error = expr.evaluate(&assignment).unwrap_err();

    assert_eq!(
        error.unassigned(),
        [Symbol::new("x")].iter().collect(),
        "the symbols the assignment left out"
    );
    assert_eq!(error.remaining(), &ring("x + 10"));
    assert_eq!(
        error.to_string(),
        "the expression has unassigned symbols: x"
    );
}

#[test]
fn an_assignment_to_a_symbol_the_expression_lacks_changes_nothing() {
    let expr = ring("x + 1");

    assert_eq!(
        expr.evaluate_partially(&Assignment::from([("w", z(9))])),
        expr
    );
}

#[test]
fn the_empty_sum_and_the_empty_product_evaluate_to_the_identities() {
    let empty = Assignment::new();

    assert_eq!(Ring::Add(vec![]).evaluate(&empty), Ok(z(0)));
    assert_eq!(Ring::Mul(vec![]).evaluate(&empty), Ok(z(1)));
}

#[test]
fn a_semiring_expression_evaluates_without_subtraction() {
    type Naturals = SemiRingExpr<(NAdd, NMul)>;
    let expr: Naturals = "x^3 + 2*x*y".parse().unwrap();

    assert_eq!(
        expr.evaluate(&Assignment::from([
            ("x", N::from(2u8)),
            ("y", N::from(5u8))
        ])),
        Ok(N::from(28u8))
    );
}

#[test]
fn evaluating_a_group_expression_agrees_with_substituting_constants_and_rewriting() {
    type Expr = GroupExpr<(ZAdd,)>;
    let rewriter = AbelianGroupRewriter::new();

    for source in ["x - y + x", "-(x + y) + x + x", "x + x + x - y - y"] {
        let expr: Expr = source.parse().unwrap();
        for (x, y) in [(0, 0), (2, 5), (-3, 4)] {
            let assignment = Assignment::from([("x", z(x)), ("y", z(y))]);
            let substituted = expr
                .clone()
                .substituted(Symbol::new("x"), &Expr::Const(z(x)))
                .substituted(Symbol::new("y"), &Expr::Const(z(y)));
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
fn a_negative_power_in_a_group_is_a_power_of_the_inverse() {
    type Expr = GroupExpr<(ZAdd,)>;
    let expr = Expr::Pow {
        base: Box::new(Expr::Symbol(Symbol::new("x"))),
        exponent: -3,
    };

    assert_eq!(expr.evaluate(&Assignment::from([("x", z(4))])), Ok(z(-12)));
}

#[test]
fn a_monoid_product_evaluates_in_order() {
    type Expr = MonoidExpr<(ZMul,)>;
    let expr: Expr = "x * y * 2".parse().unwrap();

    assert_eq!(
        expr.evaluate(&Assignment::from([("x", z(3)), ("y", z(-4))])),
        Ok(z(-24))
    );
}

#[test]
fn a_lattice_expression_evaluates_by_join_and_meet() {
    type Formula = LatticeExpr<(Or, And)>;
    let expr: Formula = "x & (y | z)".parse().unwrap();

    for (x, y, z) in [
        (true, false, true),
        (true, false, false),
        (false, true, true),
    ] {
        let assignment = Assignment::from([("x", Truth(x)), ("y", Truth(y)), ("z", Truth(z))]);
        assert_eq!(expr.evaluate(&assignment), Ok(Truth(x && (y || z))));
    }
}
