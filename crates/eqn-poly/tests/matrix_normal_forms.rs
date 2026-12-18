use eqn_algebra::field::{Fp, PrimeField};
use eqn_algebra::matrix::Matrix;
use eqn_algebra::ring::domain::EuclideanDomain;
use eqn_poly::univariate::{Univariate, UnivariateRing};

type F7 = PrimeField<7>;
type P = Univariate<F7>;
type M = Matrix<UnivariateRing<F7>>;

fn poly<const N: usize>(coefficients: [u64; N]) -> P {
    P::new(coefficients.map(Fp::new).to_vec())
}

/// The characteristic matrix `x I - A` of a square matrix `A` over
/// `\mathbb{F}_7`.
fn characteristic_matrix<const N: usize>(a: [[u64; N]; N]) -> M {
    let rows = a.iter().enumerate().map(|(i, row)| {
        let entry = |(j, &entry): (usize, &u64)| {
            let opposite = Fp::new(7 - entry % 7);
            P::new(if i == j {
                vec![opposite, Fp::new(1)]
            } else {
                vec![opposite]
            })
        };
        row.iter().enumerate().map(entry).collect()
    });
    M::from_rows(rows.collect())
}

#[test]
fn the_last_invariant_factor_of_a_characteristic_matrix_is_the_minimal_polynomial() {
    let x_minus_2 = poly([5, 1]);
    let x_minus_3 = poly([4, 1]);

    let diagonal = characteristic_matrix([[2, 0, 0], [0, 2, 0], [0, 0, 3]]);
    assert_eq!(
        diagonal.smith_decomposition().invariant_factors(),
        [P::one(), x_minus_2.clone(), &x_minus_2 * &x_minus_3]
    );

    let jordan_block = characteristic_matrix([[2, 1, 0], [0, 2, 0], [0, 0, 3]]);
    assert_eq!(
        jordan_block.smith_decomposition().invariant_factors(),
        [P::one(), P::one(), &(&x_minus_2 * &x_minus_2) * &x_minus_3]
    );
}

#[test]
fn a_smith_decomposition_over_polynomials_multiplies_back_to_its_diagonal() {
    let a = M::from_rows(vec![
        vec![poly([1, 1]), poly([0, 0, 1]), poly([3])],
        vec![poly([2, 0, 1]), poly([6, 1]), poly([0, 5])],
    ]);
    let decomposition = a.smith_decomposition();

    assert_eq!(
        &(&(decomposition.left() * &a) * decomposition.right()),
        decomposition.form()
    );
    let factors = decomposition.invariant_factors();
    assert!(factors.iter().all(|d| d.leading() == Some(&Fp::new(1))));
    assert!(
        factors
            .windows(2)
            .all(|pair| pair[1].clone().div_rem(&pair[0]).1.is_zero())
    );
}

#[test]
fn a_hermite_normal_form_over_polynomials_has_monic_pivots_above_lower_degrees() {
    let a = M::from_rows(vec![
        vec![poly([1, 1]), poly([0, 0, 1]), poly([3])],
        vec![poly([2, 0, 1]), poly([6, 1]), poly([0, 5])],
        vec![poly([0, 1]), poly([1]), poly([4, 4, 4])],
    ]);
    let decomposition = a.hermite_decomposition();
    let form = decomposition.form();

    assert_eq!(&(decomposition.transform() * &a), form);
    for (rank, &pivot) in decomposition.pivots().iter().enumerate() {
        let entry = form.entry(rank, pivot);
        assert_eq!(entry.leading(), Some(&Fp::new(1)));
        for above in 0..rank {
            let residue = form.entry(above, pivot);
            assert!(
                residue.is_zero()
                    || UnivariateRing::<F7>::norm(residue) < UnivariateRing::<F7>::norm(entry)
            );
        }
    }
}
