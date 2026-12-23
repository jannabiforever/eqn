//! The symmetric groups `S_n` and the conjugacy equation
//! `x a x^{-1} = b` in them.

use std::fmt;

use eqn_core::op::BinaryOperator;
use eqn_core::set::{N as Naturals, Set};

/// The permutations of `\{0, ..., N - 1\}`: the set `S_N`.
///
/// # Mental model
///
/// A reshuffling of `N` labelled positions. Two shuffles in a row are one
/// shuffle, `a.compose(b)` doing `b` first, and every shuffle can be
/// undone, which makes `S_N` the model of a group: composition is not
/// commutative, and everything about the order of factors is visible in
/// it. The cycle notation `(0 1 2)(3 4)` is how a shuffle is read, and the
/// lengths of its cycles, its cycle type, are what conjugation preserves
/// and all that it preserves: two permutations are conjugate exactly when
/// they have the same cycle type.
///
/// # Why this shape
///
/// The number of points is part of the type, so a permutation of three
/// points cannot be composed with one of four, and the identity and the
/// inverse are defined with no further data. The conjugacy equation
/// `x a x^{-1} = b` is answered from the cycle structure alone, without
/// searching: the solutions are one conjugator times the centralizer of
/// `a`, and the type of the answer says so ([`Conjugators`]).
///
/// # Examples
///
/// ```
/// use eqn_algebra::group::permutation::Permutation;
///
/// type P = Permutation<5>;
///
/// let rotate = P::from_cycles(&[&[0, 1, 2]]);
/// let swap = P::from_cycles(&[&[3, 4]]);
///
/// // First `swap`, then `rotate`; the two commute because they are
/// // disjoint.
/// assert_eq!(rotate.compose(swap), swap.compose(rotate));
/// assert_eq!(rotate.compose(swap).to_string(), "(0 1 2)(3 4)");
/// assert_eq!(rotate.compose(rotate.inverse()), P::identity());
/// assert_eq!(rotate.compose(swap).cycle_type(), [2, 3]);
/// ```
///
/// Conjugacy is cycle type. All the `x` that carry `(0 1 2)` to `(1 2 3)`
/// are one of them times the centralizer, which here has six elements; and
/// a 3-cycle is not conjugate to a 2-cycle at all:
///
/// ```
/// use eqn_algebra::group::permutation::Permutation;
///
/// type P = Permutation<5>;
///
/// let a = P::from_cycles(&[&[0, 1, 2]]);
/// let b = P::from_cycles(&[&[1, 2, 3]]);
///
/// let conjugators = a.conjugators_to(&b).unwrap();
/// assert_eq!(conjugators.count(), 6u8.into());
/// assert!(conjugators.contains(&conjugators.particular));
/// assert_eq!(conjugators.particular.conjugate(a), b);
///
/// assert!(a.conjugators_to(&P::from_cycles(&[&[0, 1]])).is_none());
/// ```
///
/// Permutations of different sets are different types:
///
/// ```compile_fail,E0308
/// use eqn_algebra::group::permutation::Permutation;
///
/// let a = Permutation::<3>::identity();
/// let _ = a.compose(Permutation::<4>::identity());
/// ```
///
/// # See also
///
/// [`SymmetricGroup`] for `S_N` as a [`Group`](super::Group), and
/// [`PermutationGroup`](super::permutation_group::PermutationGroup) for
/// the subgroups of it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Permutation<const N: usize> {
    images: [usize; N],
}

impl<const N: usize> Set for Permutation<N> {}

impl<const N: usize> Permutation<N> {
    /// The permutation `i \mapsto images[i]`.
    ///
    /// # Panics
    ///
    /// If `images` is not a bijection of `\{0, ..., N - 1\}`.
    /// [`Self::checked_new`] returns `None` instead.
    pub fn new(images: [usize; N]) -> Self {
        Self::checked_new(images).expect("the images of a permutation are 0, ..., N - 1, each once")
    }

    /// The permutation `i \mapsto images[i]`, or `None` if `images` is not a
    /// bijection of `\{0, ..., N - 1\}`.
    pub fn checked_new(images: [usize; N]) -> Option<Self> {
        let mut seen = [false; N];
        for image in images {
            if image >= N || std::mem::replace(&mut seen[image], true) {
                return None;
            }
        }
        Some(Self { images })
    }

    /// The identity permutation.
    pub fn identity() -> Self {
        Self {
            images: std::array::from_fn(|i| i),
        }
    }

    /// The product of the disjoint cycles `(c_0 c_1 ... c_{k-1})`, each
    /// mapping `c_i` to `c_{i+1}` and `c_{k-1}` to `c_0`.
    ///
    /// # Panics
    ///
    /// If a point is at least `N` or occurs twice.
    /// [`Self::checked_from_cycles`] returns `None` instead.
    pub fn from_cycles(cycles: &[&[usize]]) -> Self {
        Self::checked_from_cycles(cycles)
            .expect("disjoint cycles hold points below N, each at most once")
    }

    /// The product of the disjoint cycles `(c_0 c_1 ... c_{k-1})`, or `None`
    /// if a point is at least `N` or occurs twice.
    pub fn checked_from_cycles(cycles: &[&[usize]]) -> Option<Self> {
        let mut images: [usize; N] = std::array::from_fn(|i| i);
        let mut seen = [false; N];
        for cycle in cycles {
            for (index, point) in cycle.iter().enumerate() {
                if *point >= N || std::mem::replace(&mut seen[*point], true) {
                    return None;
                }
                images[*point] = cycle[(index + 1) % cycle.len()];
            }
        }
        Some(Self { images })
    }

    /// The image of the point `i`.
    ///
    /// # Panics
    ///
    /// If `i` is at least `N`.
    pub fn apply(&self, i: usize) -> usize {
        self.images[i]
    }

    /// The composition `self \circ other`: first `other`, then `self`.
    pub fn compose(self, other: Self) -> Self {
        Self {
            images: std::array::from_fn(|i| self.images[other.images[i]]),
        }
    }

    /// The inverse permutation.
    pub fn inverse(self) -> Self {
        let mut images = [0; N];
        for (i, image) in self.images.into_iter().enumerate() {
            images[image] = i;
        }
        Self { images }
    }

    /// The conjugate `self \circ a \circ self^{-1}`.
    pub fn conjugate(self, a: Self) -> Self {
        self.compose(a).compose(self.inverse())
    }

    /// The cycles of the permutation, fixed points included, each from
    /// its least point, in the order of their least points.
    pub fn cycles(&self) -> Vec<Vec<usize>> {
        let mut seen = [false; N];
        let mut cycles = Vec::new();
        for start in 0..N {
            if seen[start] {
                continue;
            }
            let mut cycle = Vec::new();
            let mut point = start;
            while !std::mem::replace(&mut seen[point], true) {
                cycle.push(point);
                point = self.images[point];
            }
            cycles.push(cycle);
        }
        cycles
    }

    /// The lengths of the cycles, fixed points included, in increasing
    /// order: the conjugacy class of the permutation.
    pub fn cycle_type(&self) -> Vec<usize> {
        let mut lengths: Vec<usize> = self.cycles().iter().map(Vec::len).collect();
        lengths.sort_unstable();
        lengths
    }

    /// The cycles in the order of their lengths, cycles of one length in
    /// the order of their least points.
    fn cycles_by_length(&self) -> Vec<Vec<usize>> {
        let mut cycles = self.cycles();
        cycles.sort_by_key(Vec::len);
        cycles
    }

    /// The solutions `x` of `x \circ self \circ x^{-1} = target`; `None`
    /// when the two permutations have different cycle types, which is
    /// when there are none.
    pub fn conjugators_to(&self, target: &Self) -> Option<Conjugators<N>> {
        let (from, to) = (self.cycles_by_length(), target.cycles_by_length());
        if !from.iter().map(Vec::len).eq(to.iter().map(Vec::len)) {
            return None;
        }
        // NOTE: `x` carries the cycle `(c_0 ... c_{k-1})` of `self` to
        // the cycle `(x(c_0) ... x(c_{k-1}))` of the conjugate.
        let mut images = [0; N];
        for (source, image) in from.iter().flatten().zip(to.iter().flatten()) {
            images[*source] = *image;
        }
        Some(Conjugators {
            particular: Self { images },
            of: *self,
        })
    }

    /// Generators of the centralizer `\{z : z \circ self = self \circ z\}`:
    /// every cycle of the permutation, and for every two cycles of one
    /// length next to each other, the involution that exchanges them
    /// point by point.
    pub fn centralizer_generators(&self) -> Vec<Self> {
        let cycles = self.cycles_by_length();
        let rotations = cycles.iter().map(|cycle| Self::from_cycles(&[cycle]));
        let exchanges = cycles
            .windows(2)
            .filter(|pair| pair[0].len() == pair[1].len())
            .map(|pair| {
                let mut images: [usize; N] = std::array::from_fn(|i| i);
                for (a, b) in pair[0].iter().zip(&pair[1]) {
                    images[*a] = *b;
                    images[*b] = *a;
                }
                Self { images }
            });
        rotations.chain(exchanges).collect()
    }

    /// The order of the centralizer: the product over the cycle lengths
    /// `l` with multiplicity `m` of `l^m \cdot m!`.
    pub fn centralizer_order(&self) -> Naturals {
        let lengths = self.cycle_type();
        lengths
            .chunk_by(|a, b| a == b)
            .flat_map(|run| {
                (1..=run.len()).map(|multiplicity| Naturals::from(run[0] * multiplicity))
            })
            .product()
    }
}

/// The product of the cycles of length above one, each from its least
/// point: `(0 1 2)(3 4)`, and `()` for the identity.
impl<const N: usize> fmt::Display for Permutation<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let cycles: Vec<_> = self.cycles().into_iter().filter(|c| c.len() > 1).collect();
        if cycles.is_empty() {
            return f.write_str("()");
        }
        for cycle in cycles {
            let points: Vec<_> = cycle.iter().map(usize::to_string).collect();
            write!(f, "({})", points.join(" "))?;
        }
        Ok(())
    }
}

/// The left coset `x_0 \cdot C(a)` of the centralizer of `a`: the set of
/// all `x` with `x a x^{-1} = b`, for one such `x_0`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Conjugators<const N: usize> {
    /// One solution `x_0`.
    pub particular: Permutation<N>,
    /// The permutation `a` that is conjugated.
    pub of: Permutation<N>,
}

/// The coset as a product: `(0 1) C((0 1 2))` for the particular
/// solution `(0 1)` and the centralizer of `(0 1 2)`.
impl<const N: usize> fmt::Display for Conjugators<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} C({})", self.particular, self.of)
    }
}

impl<const N: usize> Conjugators<N> {
    /// Whether `x` is in the coset.
    pub fn contains(&self, x: &Permutation<N>) -> bool {
        let z = self.particular.inverse().compose(*x);
        z.compose(self.of) == self.of.compose(z)
    }

    /// Generators of the centralizer `C(a)`; the coset is the particular
    /// solution times the group they generate.
    pub fn centralizer_generators(&self) -> Vec<Permutation<N>> {
        self.of.centralizer_generators()
    }

    /// The number of solutions, the order of the centralizer.
    pub fn count(&self) -> Naturals {
        self.of.centralizer_order()
    }
}

/// Composition of permutations, `a * b` being first `b`, then `a`.
#[derive(BinaryOperator)]
#[operator(domain = Permutation<N>, symbol = "*", apply = Permutation::compose, identity = Permutation::identity(), inverse = Permutation::inverse, inverse_symbol = "/", associative)]
pub struct PermutationCompose<const N: usize>;

/// The symmetric group `S_N`.
pub type SymmetricGroup<const N: usize> = (PermutationCompose<N>,);

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::group::Group;
    use crate::monoid::Monoid;

    #[test]
    fn a_permutation_prints_its_cycles_of_length_above_one() {
        type P = Permutation<5>;

        assert_eq!(P::identity().to_string(), "()");
        assert_eq!(P::new([1, 2, 0, 4, 3]).to_string(), "(0 1 2)(3 4)");
        assert_eq!(P::new([0, 3, 2, 1, 4]).to_string(), "(1 3)");
        for p in all() {
            let cycles = p.cycles();
            let slices: Vec<&[usize]> = cycles.iter().map(Vec::as_slice).collect();
            let written = p.to_string();
            let read: Vec<Vec<usize>> = written
                .split(['(', ')'])
                .filter(|cycle| !cycle.is_empty())
                .map(|cycle| {
                    cycle
                        .split(' ')
                        .map(|point| point.parse().unwrap())
                        .collect()
                })
                .collect();
            let read: Vec<&[usize]> = read.iter().map(Vec::as_slice).collect();
            assert_eq!(P::from_cycles(&read), P::from_cycles(&slices), "{written}");
        }
    }

    #[test]
    fn a_coset_of_conjugators_prints_its_particular_solution_and_its_centralizer() {
        let a = Permutation::<5>::from_cycles(&[&[0, 1, 2]]);
        let b = Permutation::<5>::from_cycles(&[&[1, 2, 3]]);
        let coset = a.conjugators_to(&b).unwrap();

        assert_eq!(
            coset.to_string(),
            format!("{} C((0 1 2))", coset.particular)
        );
    }

    /// Every permutation of five points.
    fn all() -> Vec<Permutation<5>> {
        let mut found = Vec::new();
        let mut images = [0, 1, 2, 3, 4];
        // NOTE: Heap's algorithm, iteratively.
        let mut counters = [0; 5];
        found.push(Permutation::new(images));
        let mut i = 0;
        while i < 5 {
            if counters[i] < i {
                images.swap(if i % 2 == 0 { 0 } else { counters[i] }, i);
                found.push(Permutation::new(images));
                counters[i] += 1;
                i = 0;
            } else {
                counters[i] = 0;
                i += 1;
            }
        }
        found
    }

    fn samples() -> Vec<Permutation<5>> {
        [
            &[][..],
            &[&[0, 1][..]],
            &[&[0, 1], &[2, 3]],
            &[&[0, 1, 2]],
            &[&[0, 1, 2], &[3, 4]],
            &[&[1, 3, 2, 4]],
            &[&[0, 4, 2, 1, 3]],
        ]
        .into_iter()
        .map(Permutation::from_cycles)
        .collect()
    }

    #[test]
    fn there_are_one_hundred_and_twenty_permutations_of_five_points() {
        assert_eq!(all().into_iter().collect::<BTreeSet<_>>().len(), 120);
    }

    #[test]
    fn composition_is_associative_with_identity_and_inverses() {
        type S5 = SymmetricGroup<5>;
        for a in samples() {
            assert_eq!(S5::apply(a, S5::identity()), a);
            assert_eq!(S5::apply(a, S5::inverse(a)), S5::identity());
            assert_eq!(S5::apply(S5::inverse(a), a), S5::identity());
            for b in samples() {
                for c in samples() {
                    assert_eq!(S5::apply(S5::apply(a, b), c), S5::apply(a, S5::apply(b, c)));
                }
            }
        }
    }

    #[test]
    fn the_cycles_of_a_permutation_rebuild_it() {
        for a in all() {
            let cycles = a.cycles();
            let cycles: Vec<&[usize]> = cycles.iter().map(Vec::as_slice).collect();
            assert_eq!(Permutation::from_cycles(&cycles), a);
        }
    }

    #[test]
    fn the_conjugators_are_exactly_the_solutions_of_the_conjugacy_equation() {
        for a in samples() {
            for b in samples() {
                let solutions: Vec<_> = all().into_iter().filter(|x| x.conjugate(a) == b).collect();
                match a.conjugators_to(&b) {
                    None => assert!(solutions.is_empty(), "{a:?} to {b:?}"),
                    Some(conjugators) => {
                        assert_eq!(conjugators.particular.conjugate(a), b);
                        assert_eq!(conjugators.count(), Naturals::from(solutions.len()));
                        for x in all() {
                            assert_eq!(conjugators.contains(&x), solutions.contains(&x));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn permutations_are_conjugate_exactly_when_their_cycle_types_agree() {
        for a in all().into_iter().step_by(7) {
            for b in all().into_iter().step_by(11) {
                assert_eq!(
                    a.conjugators_to(&b).is_some(),
                    a.cycle_type() == b.cycle_type()
                );
            }
        }
    }

    #[test]
    fn the_centralizer_generators_generate_the_centralizer() {
        for a in samples() {
            let mut generated = BTreeSet::from([Permutation::identity()]);
            let mut frontier = vec![Permutation::identity()];
            while let Some(z) = frontier.pop() {
                for generator in a.centralizer_generators() {
                    let next = z.compose(generator);
                    if generated.insert(next) {
                        frontier.push(next);
                    }
                }
            }
            let centralizer: BTreeSet<_> = all()
                .into_iter()
                .filter(|z| z.compose(a) == a.compose(*z))
                .collect();
            assert_eq!(generated, centralizer, "{a:?}");
            assert_eq!(a.centralizer_order(), Naturals::from(centralizer.len()));
        }
    }

    #[test]
    #[should_panic(expected = "each once")]
    fn a_repeated_image_is_not_a_permutation() {
        Permutation::new([0, 0, 1]);
    }

    #[test]
    fn checked_constructors_reject_what_the_panicking_ones_reject() {
        type P = Permutation<4>;

        assert_eq!(P::checked_new([0, 1, 1, 3]), None);
        assert_eq!(P::checked_new([0, 1, 2, 4]), None);
        assert_eq!(P::checked_new([1, 0, 3, 2]), Some(P::new([1, 0, 3, 2])));
        assert_eq!(P::checked_from_cycles(&[&[0, 1], &[1, 2]]), None);
        assert_eq!(P::checked_from_cycles(&[&[0, 4]]), None);
        assert_eq!(
            P::checked_from_cycles(&[&[0, 1], &[2, 3]]),
            Some(P::from_cycles(&[&[0, 1], &[2, 3]]))
        );
    }
}
