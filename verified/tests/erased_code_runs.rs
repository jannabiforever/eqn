//! The verified code with its proofs erased, compiled by an ordinary
//! toolchain and run.

use eqn_verified::monoid::{MonoidExpr, Symbol};
use eqn_verified::prime_field::{Fp, FpAdd, FpMul};

type Sum = MonoidExpr<(FpAdd<7>,)>;
type Product = MonoidExpr<(FpMul<7>,)>;

fn x() -> Symbol {
    Symbol { name: 0 }
}

#[test]
fn trial_division_accepts_primes_and_rejects_their_squares() {
    let accepted = [
        (2, Fp::<2>::is_valid()),
        (3, Fp::<3>::is_valid()),
        (4, Fp::<4>::is_valid()),
        (9, Fp::<9>::is_valid()),
        (25, Fp::<25>::is_valid()),
        (47, Fp::<47>::is_valid()),
        (49, Fp::<49>::is_valid()),
    ];
    assert_eq!(
        accepted.map(|(_, prime)| prime),
        [true, true, false, false, false, true, false]
    );
    assert!(!Fp::<0>::is_valid() && !Fp::<1>::is_valid());
}

#[test]
fn a_nested_sum_is_spliced_and_its_adjacent_constants_folded() {
    // (3 + 5) + (x + 0) + 6 + 4  over F_7
    let expr = Sum::Op(vec![
        Sum::Op(vec![Sum::Const(Fp::new(3)), Sum::Const(Fp::new(5))]),
        Sum::Op(vec![Sum::Symbol(x()), Sum::Const(Fp::new(0))]),
        Sum::Const(Fp::new(6)),
        Sum::Const(Fp::new(4)),
    ]);

    let Sum::Op(terms) = expr.normalized() else {
        panic!("a sum with a symbol stays a sum");
    };
    let [Sum::Const(before), Sum::Symbol(symbol), Sum::Const(after)] = terms.as_slice() else {
        panic!("the sum is not `constant + x + constant`");
    };
    assert_eq!((before.value, symbol.name, after.value), (1, 0, 3));
}

#[test]
fn a_product_of_constants_folds_to_one_constant() {
    // 3 * 1 * 5 over F_7
    let expr = Product::Op(vec![
        Product::Const(Fp::new(3)),
        Product::Const(Fp::new(1)),
        Product::Const(Fp::new(5)),
    ]);

    let Product::Const(product) = expr.normalized() else {
        panic!("a product of constants is a constant");
    };
    assert_eq!(product.value, 1);
}

#[test]
fn an_empty_sum_is_the_identity() {
    let Sum::Const(zero) = Sum::Op(Vec::new()).normalized() else {
        panic!("an empty sum is a constant");
    };
    assert_eq!(zero.value, 0);
}
