use eqn_algebra::group::GroupExpr;
use eqn_algebra::number::ZAdd;
use eqn_core::solver::{Equation, System};
use eqn_core::symbol::Symbol;

type Expr = GroupExpr<(ZAdd,)>;

#[test]
fn a_system_reads_equations_separated_by_semicolons_or_line_breaks() {
    let first: Equation<Expr> = "x + y = 3".parse().unwrap();
    let second: Equation<Expr> = "x - y = a".parse().unwrap();
    let expected = System::new(vec![first, second]);

    assert_eq!(
        "x + y = 3; x - y = a".parse::<System<Expr>>().unwrap(),
        expected
    );
    assert_eq!(
        "x + y = 3\nx - y = a\n".parse::<System<Expr>>().unwrap(),
        expected
    );
}

#[test]
fn a_printed_system_reads_back_as_the_same_system() {
    for source in ["x + y = 3; x - y = a", "x = 1", ""] {
        let system: System<Expr> = source.parse().unwrap();
        assert_eq!(system.to_string().parse::<System<Expr>>().unwrap(), system);
    }
}

#[test]
fn an_entry_without_an_equals_sign_is_not_a_system() {
    assert!("x + y = 3; x - y".parse::<System<Expr>>().is_err());
}

#[test]
fn fresh_parameters_avoid_the_symbols_of_the_system_and_the_unknowns() {
    let system: System<Expr> = "x + t1 = 3; y = t3".parse().unwrap();
    let unknowns = [Symbol::new("x"), Symbol::new("t2")];

    assert_eq!(
        system.fresh_parameters(&unknowns, 2),
        vec![Symbol::new("t4"), Symbol::new("t5")]
    );
}

#[test]
fn substituting_into_a_system_substitutes_into_every_equation() {
    let system: System<Expr> = "x + y = 3; x - y = a".parse().unwrap();
    let value: Expr = "b + 1".parse().unwrap();

    assert_eq!(
        system.substituted(Symbol::new("x"), &value),
        "(b + 1) + y = 3; (b + 1) - y = a".parse().unwrap()
    );
}
