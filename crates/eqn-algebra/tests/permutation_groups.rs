use std::collections::BTreeSet;

use eqn_algebra::group::permutation::Permutation;
use eqn_algebra::group::permutation_group::PermutationGroup;
use eqn_core::set::N as Naturals;

/// The product of disjoint cycles written on the points `1, ..., N`,
/// as the literature writes them.
fn one_based<const N: usize>(cycles: &[&[usize]]) -> Permutation<N> {
    let cycles: Vec<Vec<usize>> = cycles
        .iter()
        .map(|cycle| cycle.iter().map(|point| point - 1).collect())
        .collect();
    let cycles: Vec<&[usize]> = cycles.iter().map(Vec::as_slice).collect();
    Permutation::from_cycles(&cycles)
}

/// The six face turns of Rubik's cube on its 48 movable facelets.
fn face_turns() -> [Permutation<48>; 6] {
    [
        &[
            &[1, 3, 8, 6][..],
            &[2, 5, 7, 4],
            &[9, 33, 25, 17],
            &[10, 34, 26, 18],
            &[11, 35, 27, 19],
        ][..],
        &[
            &[9, 11, 16, 14],
            &[10, 13, 15, 12],
            &[1, 17, 41, 40],
            &[4, 20, 44, 37],
            &[6, 22, 46, 35],
        ],
        &[
            &[17, 19, 24, 22],
            &[18, 21, 23, 20],
            &[6, 25, 43, 16],
            &[7, 28, 42, 13],
            &[8, 30, 41, 11],
        ],
        &[
            &[25, 27, 32, 30],
            &[26, 29, 31, 28],
            &[3, 38, 43, 19],
            &[5, 36, 45, 21],
            &[8, 33, 48, 24],
        ],
        &[
            &[33, 35, 40, 38],
            &[34, 37, 39, 36],
            &[3, 9, 46, 32],
            &[2, 12, 47, 29],
            &[1, 14, 48, 27],
        ],
        &[
            &[41, 43, 48, 46],
            &[42, 45, 47, 44],
            &[14, 22, 30, 38],
            &[15, 23, 31, 39],
            &[16, 24, 32, 40],
        ],
    ]
    .map(one_based)
}

#[test]
fn the_symmetric_alternating_and_dihedral_groups_have_their_orders() {
    let transposition = Permutation::<10>::from_cycles(&[&[0, 1]]);
    let rotation = Permutation::<10>::from_cycles(&[&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]);
    let reflection = Permutation::<10>::from_cycles(&[&[1, 9], &[2, 8], &[3, 7], &[4, 6]]);
    let three_cycles = (2..10).map(|point| Permutation::<10>::from_cycles(&[&[0, 1, point]]));

    let symmetric = PermutationGroup::generated_by([transposition, rotation]);
    let alternating = PermutationGroup::generated_by(three_cycles);
    let dihedral = PermutationGroup::generated_by([rotation, reflection]);

    assert_eq!(symmetric.order(), Naturals::from(3_628_800u32));
    assert_eq!(alternating.order(), Naturals::from(1_814_400u32));
    assert_eq!(dihedral.order(), Naturals::from(20u32));
    assert!(alternating.is_normal_in(&symmetric));
    assert!(!alternating.contains(&transposition));
    assert!(dihedral.is_subgroup_of(&symmetric));
    assert!(!dihedral.is_normal_in(&symmetric));
}

#[test]
fn the_mathieu_groups_have_their_orders() {
    let m11 = [
        one_based::<12>(&[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]),
        one_based(&[&[3, 7, 11, 8], &[4, 10, 5, 6]]),
    ];
    let m12 = [
        m11[0],
        m11[1],
        one_based(&[&[1, 12], &[2, 11], &[3, 6], &[4, 8], &[5, 9], &[7, 10]]),
    ];
    let rotation: Vec<usize> = (1..=23).collect();
    let m24 = [
        one_based::<24>(&[&rotation]),
        one_based(&[
            &[3, 17, 10, 7, 9],
            &[4, 13, 14, 19, 5],
            &[8, 18, 11, 12, 23],
            &[15, 20, 22, 21, 16],
        ]),
        one_based(&[
            &[1, 24],
            &[2, 23],
            &[3, 12],
            &[4, 16],
            &[5, 18],
            &[6, 10],
            &[7, 20],
            &[8, 14],
            &[9, 21],
            &[11, 17],
            &[13, 22],
            &[15, 19],
        ]),
    ];

    let m11 = PermutationGroup::generated_by(m11);
    let m12 = PermutationGroup::generated_by(m12);
    let m24 = PermutationGroup::generated_by(m24);

    assert_eq!(m11.order(), Naturals::from(7_920u32));
    assert_eq!(m12.order(), Naturals::from(95_040u32));
    assert_eq!(m24.order(), Naturals::from(244_823_040u32));
    assert!(m11.is_subgroup_of(&m12));
    assert!(m12.is_transitive());
    assert_eq!(m24.stabilizer(23).order(), Naturals::from(10_200_960u32));
}

#[test]
fn the_group_of_rubik_s_cube_has_its_order() {
    let cube = PermutationGroup::generated_by(face_turns());

    assert_eq!(
        cube.order(),
        "43252003274489856000".parse::<Naturals>().unwrap()
    );
    // NOTE: the corner facelets and the edge facelets are the two
    // orbits, and a turn of one face is not a turn of another.
    assert_eq!(
        cube.orbits().iter().map(BTreeSet::len).collect::<Vec<_>>(),
        [24, 24]
    );
    let [up, left, ..] = face_turns();
    assert!(cube.contains(&up.compose(left).compose(up.inverse())));
    assert!(!cube.contains(&Permutation::from_cycles(&[&[0, 2]])));
    assert!(!PermutationGroup::generated_by([up]).contains(&left));
}

#[test]
fn a_conjugate_of_a_face_turn_is_conjugated_back_inside_the_group_of_the_cube() {
    let [up, left, front, ..] = face_turns();
    let cube = PermutationGroup::generated_by(face_turns());
    let x = left.compose(front).compose(left);
    let target = x.conjugate(up);

    let conjugators = cube.conjugators(&up, &target).unwrap();

    assert!(cube.contains(&conjugators.particular));
    assert_eq!(conjugators.particular.conjugate(up), target);
    assert!(conjugators.contains(&x));
    assert!(conjugators.contains(&x.compose(up)));
    // NOTE: the solutions are a coset of a subgroup, so by Lagrange's
    // theorem their number divides the order of the group.
    assert_eq!(cube.order() % conjugators.count(), Naturals::from(0u32));
    assert!(!conjugators.contains(&x.compose(left)));
    for z in conjugators.centralizer.generators() {
        assert_eq!(z.compose(up), up.compose(*z));
    }
}

#[test]
fn a_single_flipped_edge_or_twisted_corner_is_not_a_position_of_the_cube() {
    let cube = PermutationGroup::generated_by(face_turns());
    // NOTE: the facelets 7 and 18 are one edge and 4 and 10 another; the
    // facelets 6, 17, 11 are one corner and 8, 19, 25 another.
    let flip = one_based::<48>(&[&[7, 18]]);
    let other_flip = one_based::<48>(&[&[4, 10]]);
    let twist = one_based::<48>(&[&[6, 17, 11]]);
    let other_twist = one_based::<48>(&[&[8, 19, 25]]);

    assert!(!cube.contains(&flip));
    assert!(cube.contains(&flip.compose(other_flip)));
    assert!(!cube.contains(&twist));
    assert!(!cube.contains(&twist.compose(twist)));
    assert_ne!(
        cube.contains(&twist.compose(other_twist)),
        cube.contains(&twist.compose(other_twist.inverse()))
    );
}
