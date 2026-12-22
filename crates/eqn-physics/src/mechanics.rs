//! Classical mechanics over a differential ring of functions.
//!
//! The functions are the elements of any differential ring `F`, and the
//! coordinates are names of its derivations: polynomials in symbols, with
//! `\partial / \partial s`, are one such ring.
//!
//! # Mental model
//!
//! Two views of one motion. The Hamiltonian view lives on a phase space of
//! positions and momenta, where the dynamics is a bracket: a quantity `f`
//! changes at the rate `\{f, h\}`. The Lagrangian view lives on positions
//! and velocities, where the dynamics is a differential expression that
//! must vanish, the Euler-Lagrange expression. The Legendre transform
//! passes from the second to the first.
//!
//! # Why this shape
//!
//! Neither view refers to a particular kind of function. A coordinate, a
//! velocity and an acceleration are independent variables of the ring, each
//! named by the derivation it carries, and the time derivative is defined
//! by the chain rule over them, so a statement such as "this quantity is
//! conserved" is an equality in the ring and is decided there. The price is
//! that it is only as decisive as equality in the ring: where elements are
//! not canonical, a conserved quantity can go unrecognized.
//!
//! # See also
//!
//! [`PhaseSpace`] for the Hamiltonian view, [`ConfigurationSpace`] for the
//! Lagrangian one, and [`LegendreTransform`] for passing between them.

use std::fmt;

use eqn_algebra::differential::{Composition, DerivationIndex, DifferentialRing};
use eqn_algebra::field::Field;
use eqn_algebra::matrix::Matrix;
use eqn_algebra::ring::RingElem;

// ================================================================================
// Hamiltonian mechanics
// ================================================================================

/// A phase space with canonical coordinates: pairs `(q_i, p_i)` of a
/// position and its conjugate momentum, each a name of a derivation of the
/// ring of functions `F`.
///
/// # Mental model
///
/// The arena of Hamiltonian mechanics: a point is a position and a momentum
/// for each degree of freedom, and a function on it is an observable. The
/// Poisson bracket `\{f, g\}` says how far two observables fail to be
/// independent, and the Hamiltonian is the observable whose bracket gives
/// the motion of every other.
///
/// # Why this shape
///
/// The coordinates are pairs of names, and the functions are elements of
/// the ring, so the space is the structure on the ring and not a set of
/// points. The bracket then comes out as a bilinear skew operation with the
/// Leibniz and Jacobi laws, and a theorem such as "angular momenta close
/// under the bracket" is an equality of ring elements that the program
/// checks, not a numerical coincidence.
///
/// # Examples
///
/// Hamilton's equations of a harmonic oscillator, and its flow as a series
/// in time, with `\dot{q} = 2 p` and `\dot{p} = -2 q` for `h = p^2 + q^2`:
///
/// ```
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_core::symbol::Symbol;
/// use eqn_physics::mechanics::PhaseSpace;
/// use eqn_poly::{Polynomial, PolynomialRing};
///
/// type Functions = PolynomialRing<(QAdd, QMul)>;
/// type Function = Polynomial<(QAdd, QMul)>;
///
/// let f = |source: &str| -> Function { source.parse().unwrap() };
/// let space = PhaseSpace::<Functions>::new([(Symbol::<Q>::new("q"), Symbol::<Q>::new("p"))]);
/// let h = f("p^2 + q^2");
///
/// assert_eq!(
///     space.hamilton_equations(&h),
///     vec![(f("2 * p"), f("-2 * q"))]
/// );
/// assert_eq!(
///     space.flow_series(&f("q"), &h, 3),
///     vec![f("q"), f("2 * p"), f("-4 * q"), f("-8 * p")]
/// );
/// ```
///
/// Angular momenta close under the bracket, `\{L_x, L_y\} = L_z`, and a
/// central potential conserves them:
///
/// ```
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_core::symbol::Symbol;
/// use eqn_physics::mechanics::PhaseSpace;
/// use eqn_poly::{Polynomial, PolynomialRing};
///
/// type Functions = PolynomialRing<(QAdd, QMul)>;
/// type Function = Polynomial<(QAdd, QMul)>;
///
/// let f = |source: &str| -> Function { source.parse().unwrap() };
/// let s = |name: &str| Symbol::<Q>::new(name);
/// let space =
///     PhaseSpace::<Functions>::new([(s("x"), s("px")), (s("y"), s("py")), (s("z"), s("pz"))]);
///
/// let lx = f("y * pz - z * py");
/// let ly = f("z * px - x * pz");
/// let lz = f("x * py - y * px");
/// assert_eq!(space.poisson_bracket(&lx, &ly), lz);
///
/// let h = f("px^2 + py^2 + pz^2 + (x^2 + y^2 + z^2)^2");
/// assert!(space.is_conserved(&lz, &h));
/// assert!(!space.is_conserved(&f("px"), &h));
/// ```
///
/// A change of coordinates is canonical when it keeps the brackets of the
/// coordinates:
///
/// ```
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_core::symbol::Symbol;
/// use eqn_physics::mechanics::PhaseSpace;
/// use eqn_poly::{Polynomial, PolynomialRing};
///
/// type Functions = PolynomialRing<(QAdd, QMul)>;
/// type Function = Polynomial<(QAdd, QMul)>;
///
/// let f = |source: &str| -> Function { source.parse().unwrap() };
/// let space = PhaseSpace::<Functions>::new([(Symbol::<Q>::new("q"), Symbol::<Q>::new("p"))]);
///
/// // exchanging position and momentum, with a sign
/// assert!(space.is_canonical(&[(f("p"), f("-1 * q"))]));
/// // stretching the position alone
/// assert!(!space.is_canonical(&[(f("2 * q"), f("p"))]));
/// ```
///
/// # See also
///
/// [`ConfigurationSpace::legendre_transform`] reaches a Hamiltonian from a
/// Lagrangian.
pub struct PhaseSpace<F: DifferentialRing> {
    pairs: Vec<(DerivationIndex<F>, DerivationIndex<F>)>,
}

impl<F: DifferentialRing> PhaseSpace<F> {
    /// The phase space with the given pairs `(q_i, p_i)`.
    pub fn new(pairs: impl Into<Vec<(DerivationIndex<F>, DerivationIndex<F>)>>) -> Self {
        Self {
            pairs: pairs.into(),
        }
    }

    /// The pairs `(q_i, p_i)`.
    pub fn pairs(&self) -> &[(DerivationIndex<F>, DerivationIndex<F>)] {
        &self.pairs
    }

    /// The number of pairs, half the dimension of the phase space.
    pub fn degrees_of_freedom(&self) -> usize {
        self.pairs.len()
    }

    /// The Poisson bracket
    /// `\{f, g\} = \sum_i (\partial f / \partial q_i)(\partial g / \partial
    /// p_i) -
    /// (\partial f / \partial p_i)(\partial g / \partial q_i)`.
    ///
    /// It is bilinear and skew, satisfies the Leibniz rule in each argument
    /// and the Jacobi identity, and `\{q_i, p_j\} = \delta_{ij}`.
    pub fn poisson_bracket(&self, f: &RingElem<F>, g: &RingElem<F>) -> RingElem<F> {
        self.pairs
            .iter()
            .map(|(q, p)| {
                let forward = F::multiply(F::derive(f.clone(), q), F::derive(g.clone(), p));
                let backward = F::multiply(F::derive(f.clone(), p), F::derive(g.clone(), q));
                F::add(forward, F::negate(backward))
            })
            .fold(F::zero(), F::add)
    }

    /// Hamilton's equations for the Hamiltonian `h`: the pairs
    /// `(\dot{q}_i, \dot{p}_i) =
    /// (\partial h / \partial p_i, -\partial h / \partial q_i)`.
    pub fn hamilton_equations(&self, h: &RingElem<F>) -> Vec<(RingElem<F>, RingElem<F>)> {
        self.pairs
            .iter()
            .map(|(q, p)| (F::derive(h.clone(), p), F::negate(F::derive(h.clone(), q))))
            .collect()
    }

    /// The rate of change `\dot{f} = \{f, h\}` of a function without
    /// explicit time dependence along the flow of the Hamiltonian `h`.
    pub fn time_derivative(&self, f: &RingElem<F>, h: &RingElem<F>) -> RingElem<F> {
        self.poisson_bracket(f, h)
    }

    /// The iterated brackets `f, \{f, h\}, \{\{f, h\}, h\}, \dots` up to
    /// `order` brackets: the time derivatives of `f` along the flow of `h`
    /// at time zero, so that
    /// `f(t) = \sum_n \frac{t^n}{n!} \cdot` the `n`-th entry.
    pub fn flow_series(&self, f: &RingElem<F>, h: &RingElem<F>, order: usize) -> Vec<RingElem<F>> {
        let mut series = vec![f.clone()];
        for n in 0..order {
            series.push(self.poisson_bracket(&series[n], h));
        }
        series
    }

    /// Whether `\{f, h\}` is the zero of `F`, so that `f` is conserved
    /// along the flow of `h`.
    ///
    /// The comparison is equality in `F`: where the elements of `F` are
    /// expressions that are not canonical, a conserved quantity can go
    /// unrecognized.
    pub fn is_conserved(&self, f: &RingElem<F>, h: &RingElem<F>) -> bool {
        self.poisson_bracket(f, h) == F::zero()
    }

    /// Whether the functions `(Q_i, P_i)`, one pair per degree of freedom,
    /// are canonical coordinates again:
    /// `\{Q_i, Q_j\} = \{P_i, P_j\} = 0` and `\{Q_i, P_j\} = \delta_{ij}`.
    ///
    /// The comparisons are equalities in `F`, as in
    /// [`is_conserved`](Self::is_conserved).
    pub fn is_canonical(&self, coordinates: &[(RingElem<F>, RingElem<F>)]) -> bool {
        coordinates.len() == self.pairs.len()
            && coordinates.iter().enumerate().all(|(i, (qi, pi))| {
                coordinates.iter().enumerate().all(|(j, (qj, pj))| {
                    let delta = if i == j { F::one() } else { F::zero() };
                    self.poisson_bracket(qi, qj) == F::zero()
                        && self.poisson_bracket(pi, pj) == F::zero()
                        && self.poisson_bracket(qi, pj) == delta
                })
            })
    }
}

// ================================================================================
// Lagrangian mechanics
// ================================================================================

/// A variable of the ring of functions `F`: the function itself together
/// with the name of the derivation by it.
#[derive_where::derive_where(Clone; DerivationIndex<F>)]
pub struct Variable<F: DifferentialRing> {
    index: DerivationIndex<F>,
    function: RingElem<F>,
}

impl<F: DifferentialRing> Variable<F> {
    /// The variable `function` with `\partial / \partial function` named
    /// by `index`.
    pub fn new(index: DerivationIndex<F>, function: RingElem<F>) -> Self {
        Self { index, function }
    }

    /// The variable that a name of a derivation stands for, in rings where
    /// each name is also a function.
    pub fn of(index: DerivationIndex<F>) -> Self
    where
        DerivationIndex<F>: Clone + Into<RingElem<F>>,
    {
        Self {
            function: index.clone().into(),
            index,
        }
    }

    /// The name of the derivation by this variable.
    pub fn index(&self) -> &DerivationIndex<F> {
        &self.index
    }

    /// The variable as a function.
    pub fn function(&self) -> &RingElem<F> {
        &self.function
    }
}

/// The motion of one generalized coordinate: the coordinate `q`, its
/// velocity `\dot{q}` and its acceleration `\ddot{q}`, three independent
/// variables of the ring of functions.
#[derive_where::derive_where(Clone; DerivationIndex<F>)]
pub struct Motion<F: DifferentialRing> {
    /// The coordinate `q`.
    pub position: Variable<F>,
    /// The velocity `\dot{q}`.
    pub velocity: Variable<F>,
    /// The acceleration `\ddot{q}`.
    pub acceleration: Variable<F>,
}

/// The Legendre transform of a Lagrangian that is quadratic in the
/// velocities.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct LegendreTransform<F: DifferentialRing> {
    /// The Hamiltonian, a function of the coordinates and the momenta.
    pub hamiltonian: RingElem<F>,
    /// The velocities `\dot{q}_i` as functions of the coordinates and the
    /// momenta.
    pub velocities: Vec<RingElem<F>>,
}

/// Written `H = h; dq/dt = (v_1, ..., v_n)`.
impl<F: DifferentialRing> fmt::Display for LegendreTransform<F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "H = {}; dq/dt = (", self.hamiltonian)?;
        for (i, velocity) in self.velocities.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{velocity}")?;
        }
        f.write_str(")")
    }
}

/// A configuration space with generalized coordinates `q_i`, together with
/// their velocities and accelerations as further independent variables of
/// the ring of functions `F`.
///
/// # Mental model
///
/// The arena of Lagrangian mechanics: positions and velocities, with the
/// accelerations kept as variables too so that a derivative in time of
/// anything stays inside the ring. A Lagrangian is one function of them, and
/// the motion is the solution of the equations it dictates.
///
/// # Why this shape
///
/// The total derivative in time is built from the three variables of each
/// coordinate by the chain rule, so the Euler-Lagrange expression is an
/// element of the ring, and a symmetry is a function that makes
/// [`variation`](Self::variation) zero. Noether's theorem is an identity
/// between ring elements that holds whatever the Lagrangian is, and the
/// program can check it for a given one.
///
/// # Examples
///
/// The Euler-Lagrange expression of an oscillator is its equation of
/// motion, `2 \ddot{x} + 2 x = 0` for `l = \dot{x}^2 - x^2`:
///
/// ```
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_core::symbol::Symbol;
/// use eqn_physics::mechanics::{ConfigurationSpace, Motion, Variable};
/// use eqn_poly::{Polynomial, PolynomialRing};
///
/// type Functions = PolynomialRing<(QAdd, QMul)>;
/// type Function = Polynomial<(QAdd, QMul)>;
///
/// let f = |source: &str| -> Function { source.parse().unwrap() };
/// let s = |name: &str| Symbol::<Q>::new(name);
/// let line = ConfigurationSpace::<Functions>::new([Motion {
///     position: Variable::of(s("x")),
///     velocity: Variable::of(s("vx")),
///     acceleration: Variable::of(s("ax")),
/// }]);
///
/// assert_eq!(
///     line.euler_lagrange(&f("vx^2 - x^2")),
///     vec![f("2 * ax + 2 * x")]
/// );
/// ```
///
/// A symmetry gives a conserved charge: rotating the plane leaves the free
/// Lagrangian unchanged, and its charge is the angular momentum.
///
/// ```
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_algebra::ring::SemiRing;
/// use eqn_core::symbol::Symbol;
/// use eqn_physics::mechanics::{ConfigurationSpace, Motion, Variable};
/// use eqn_poly::{Polynomial, PolynomialRing};
///
/// type Functions = PolynomialRing<(QAdd, QMul)>;
/// type Function = Polynomial<(QAdd, QMul)>;
///
/// let f = |source: &str| -> Function { source.parse().unwrap() };
/// let s = |name: &str| Symbol::<Q>::new(name);
/// let motion = |name: &str| Motion {
///     position: Variable::of(s(name)),
///     velocity: Variable::of(s(&format!("v{name}"))),
///     acceleration: Variable::of(s(&format!("a{name}"))),
/// };
/// let plane = ConfigurationSpace::<Functions>::new([motion("x"), motion("y")]);
///
/// let free = f("vx^2 + vy^2");
/// let rotation = [f("-1 * y"), f("x")];
/// assert_eq!(plane.variation(&free, &rotation), Functions::zero());
/// assert_eq!(
///     plane.noether_charge(&free, &rotation),
///     f("-2 * y * vx + 2 * x * vy")
/// );
/// ```
///
/// # See also
///
/// [`PhaseSpace`] is the Hamiltonian counterpart, and
/// [`legendre_transform`](Self::legendre_transform) passes to it.
pub struct ConfigurationSpace<F: DifferentialRing> {
    motions: Vec<Motion<F>>,
}

impl<F: DifferentialRing> ConfigurationSpace<F> {
    /// The configuration space with the given coordinates.
    pub fn new(motions: impl Into<Vec<Motion<F>>>) -> Self {
        Self {
            motions: motions.into(),
        }
    }

    /// The coordinates with their velocities and accelerations.
    pub fn motions(&self) -> &[Motion<F>] {
        &self.motions
    }

    /// The number of generalized coordinates.
    pub fn degrees_of_freedom(&self) -> usize {
        self.motions.len()
    }

    /// The generalized momenta
    /// `p_i = \partial l / \partial \dot{q}_i` of the Lagrangian `l`.
    pub fn momenta(&self, l: &RingElem<F>) -> Vec<RingElem<F>> {
        self.motions
            .iter()
            .map(|motion| F::derive(l.clone(), motion.velocity.index()))
            .collect()
    }

    /// The energy function `\sum_i \dot{q}_i p_i - l` of the Lagrangian
    /// `l`, the Hamiltonian written in coordinates and velocities.
    pub fn energy(&self, l: &RingElem<F>) -> RingElem<F> {
        let kinetic = self
            .motions
            .iter()
            .zip(self.momenta(l))
            .map(|(motion, momentum)| F::multiply(motion.velocity.function().clone(), momentum))
            .fold(F::zero(), F::add);
        F::add(kinetic, F::negate(l.clone()))
    }

    /// The total time derivative
    /// `\sum_i (\partial f / \partial q_i) \dot{q}_i +
    /// (\partial f / \partial \dot{q}_i) \ddot{q}_i`
    /// of a function of coordinates and velocities without explicit time
    /// dependence.
    pub fn total_time_derivative(&self, f: &RingElem<F>) -> RingElem<F> {
        self.motions
            .iter()
            .map(|motion| {
                F::add(
                    F::multiply(
                        F::derive(f.clone(), motion.position.index()),
                        motion.velocity.function().clone(),
                    ),
                    F::multiply(
                        F::derive(f.clone(), motion.velocity.index()),
                        motion.acceleration.function().clone(),
                    ),
                )
            })
            .fold(F::zero(), F::add)
    }

    /// The Euler-Lagrange expressions
    /// `\frac{d}{dt} (\partial l / \partial \dot{q}_i) -
    /// \partial l / \partial q_i` of the Lagrangian `l`, one per
    /// coordinate. The equations of motion say that each is zero.
    pub fn euler_lagrange(&self, l: &RingElem<F>) -> Vec<RingElem<F>> {
        self.motions
            .iter()
            .zip(self.momenta(l))
            .map(|(motion, momentum)| {
                F::add(
                    self.total_time_derivative(&momentum),
                    F::negate(F::derive(l.clone(), motion.position.index())),
                )
            })
            .collect()
    }

    /// The matrix
    /// `\partial^2 l / \partial \dot{q}_i \partial \dot{q}_j`, the
    /// coefficients of the accelerations in the Euler-Lagrange expressions.
    /// The Lagrangian is regular where it is invertible.
    pub fn mass_matrix(&self, l: &RingElem<F>) -> Matrix<F> {
        Matrix::from_rows(
            self.momenta(l)
                .into_iter()
                .map(|momentum| {
                    self.motions
                        .iter()
                        .map(|motion| F::derive(momentum.clone(), motion.velocity.index()))
                        .collect()
                })
                .collect(),
        )
    }

    /// The variation `\delta l = \sum_i (\partial l / \partial q_i) \xi_i +
    /// (\partial l / \partial \dot{q}_i) \dot{\xi}_i` of the Lagrangian
    /// under the infinitesimal transformation `q_i \to q_i + \epsilon \xi_i`,
    /// with one function `\xi_i` of coordinates and velocities per
    /// coordinate. The transformation is a symmetry when it is zero.
    ///
    /// # Panics
    ///
    /// If the number of functions is not the number of coordinates.
    pub fn variation(&self, l: &RingElem<F>, generator: &[RingElem<F>]) -> RingElem<F> {
        assert_eq!(
            generator.len(),
            self.motions.len(),
            "a transformation has one function per coordinate"
        );
        self.motions
            .iter()
            .zip(generator)
            .map(|(motion, xi)| {
                F::add(
                    F::multiply(F::derive(l.clone(), motion.position.index()), xi.clone()),
                    F::multiply(
                        F::derive(l.clone(), motion.velocity.index()),
                        self.total_time_derivative(xi),
                    ),
                )
            })
            .fold(F::zero(), F::add)
    }

    /// The Noether charge `\sum_i p_i \xi_i` of the infinitesimal
    /// transformation `q_i \to q_i + \epsilon \xi_i`.
    ///
    /// Its total time derivative is the variation of the Lagrangian plus
    /// `\sum_i \xi_i E_i` with the Euler-Lagrange expressions `E_i`, so the
    /// charge of a symmetry is conserved on solutions.
    ///
    /// # Panics
    ///
    /// If the number of functions is not the number of coordinates.
    pub fn noether_charge(&self, l: &RingElem<F>, generator: &[RingElem<F>]) -> RingElem<F> {
        assert_eq!(
            generator.len(),
            self.motions.len(),
            "a transformation has one function per coordinate"
        );
        self.momenta(l)
            .into_iter()
            .zip(generator)
            .map(|(momentum, xi)| F::multiply(momentum, xi.clone()))
            .fold(F::zero(), F::add)
    }
}

impl<F: Composition> ConfigurationSpace<F>
where
    DerivationIndex<F>: Clone,
{
    /// The Lagrangian `l` of this space in the generalized coordinates of
    /// `new`, for the point transformation that gives each coordinate
    /// `q_i` of this space as the function `positions[i]` of the
    /// coordinates `Q_j` of `new`:
    ///
    /// `q_i = positions_i(Q)`, `\dot{q}_i = \frac{d}{dt} positions_i` and
    /// `\ddot{q}_i = \frac{d^2}{dt^2} positions_i`, with the time
    /// derivatives taken in `new`.
    ///
    /// The Euler-Lagrange expressions are covariant under it:
    /// `E'_j = \sum_i E_i (\partial q_i / \partial Q_j)`. `None` where a
    /// substitution is undefined.
    ///
    /// # Panics
    ///
    /// If the number of positions is not the number of coordinates.
    pub fn in_coordinates(
        &self,
        l: &RingElem<F>,
        new: &Self,
        positions: &[RingElem<F>],
    ) -> Option<RingElem<F>> {
        F::compose(l, &self.point_transformation(new, positions))
    }

    /// The substitution of a point transformation: each coordinate,
    /// velocity and acceleration of this space as a function on `new`.
    ///
    /// # Panics
    ///
    /// If the number of positions is not the number of coordinates.
    pub fn point_transformation(
        &self,
        new: &Self,
        positions: &[RingElem<F>],
    ) -> Vec<(DerivationIndex<F>, RingElem<F>)> {
        assert_eq!(
            positions.len(),
            self.motions.len(),
            "there is one position per coordinate"
        );
        self.motions
            .iter()
            .zip(positions)
            .flat_map(|(motion, position)| {
                let velocity = new.total_time_derivative(position);
                let acceleration = new.total_time_derivative(&velocity);
                [
                    (motion.position.index().clone(), position.clone()),
                    (motion.velocity.index().clone(), velocity),
                    (motion.acceleration.index().clone(), acceleration),
                ]
            })
            .collect()
    }
}

impl<F: DifferentialRing + Field> ConfigurationSpace<F> {
    /// The Legendre transform of the Lagrangian
    /// `l = \frac{1}{2} \dot{q}^T M \dot{q} + b^T \dot{q} - V`, quadratic in
    /// the velocities with `M`, `b` and `V` functions of the coordinates,
    /// to the momenta `p_i` given as functions:
    ///
    /// `\dot{q} = M^{-1} (p - b)` and
    /// `H = \frac{1}{2} (p - b)^T M^{-1} (p - b) + V`.
    ///
    /// `None` when the mass matrix depends on a velocity, so that `l` is
    /// not quadratic, or when it is not invertible. Both are judged by
    /// equality in `F`.
    ///
    /// # Panics
    ///
    /// If the number of momenta is not the number of coordinates, or if
    /// `2` is zero in `F`.
    pub fn legendre_transform(
        &self,
        l: &RingElem<F>,
        momenta: &[RingElem<F>],
    ) -> Option<LegendreTransform<F>> {
        let n = self.motions.len();
        assert_eq!(momenta.len(), n, "there is one momentum per coordinate");
        let mass = self.mass_matrix(l);
        let quadratic = mass.rows().iter().flatten().all(|entry| {
            self.motions
                .iter()
                .all(|motion| F::is_constant(entry, motion.velocity.index()))
        });
        if !quadratic {
            return None;
        }

        let velocity = |j: usize| self.motions[j].velocity.function().clone();
        // M v, for the velocities as variables.
        let mass_times_velocity: Vec<RingElem<F>> = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| F::multiply(mass.entry(i, j).clone(), velocity(j)))
                    .fold(F::zero(), F::add)
            })
            .collect();
        let half = F::invert(F::from_usize(2));
        let linear: Vec<RingElem<F>> = self
            .momenta(l)
            .into_iter()
            .zip(&mass_times_velocity)
            .map(|(momentum, mv)| F::add(momentum, F::negate(mv.clone())))
            .collect();
        // l = v^T M v / 2 + b^T v - V
        let kinetic = (0..n)
            .map(|i| F::multiply(velocity(i), mass_times_velocity[i].clone()))
            .fold(F::zero(), F::add);
        let coupling = (0..n)
            .map(|i| F::multiply(velocity(i), linear[i].clone()))
            .fold(F::zero(), F::add);
        let potential = F::add(
            F::add(F::multiply(half.clone(), kinetic), coupling),
            F::negate(l.clone()),
        );

        let mut augmented = mass.augment(Matrix::identity(n));
        if augmented.reduce_rows() != (0..n).collect::<Vec<_>>() {
            return None;
        }
        let shifted: Vec<RingElem<F>> = momenta
            .iter()
            .zip(&linear)
            .map(|(p, b)| F::add(p.clone(), F::negate(b.clone())))
            .collect();
        let velocities: Vec<RingElem<F>> = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| F::multiply(augmented.entry(i, n + j).clone(), shifted[j].clone()))
                    .fold(F::zero(), F::add)
            })
            .collect();
        let quadratic_form = shifted
            .iter()
            .zip(&velocities)
            .map(|(p, v)| F::multiply(p.clone(), v.clone()))
            .fold(F::zero(), F::add);
        Some(LegendreTransform {
            hamiltonian: F::add(F::multiply(half, quadratic_form), potential),
            velocities,
        })
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_algebra::ring::{Ring, SemiRing};
    use eqn_core::quotient::Quotient;
    use eqn_core::symbol::Symbol;
    use eqn_poly::{Polynomial, PolynomialRing};

    use super::*;

    type Rationals = (QAdd, QMul);
    type Functions = PolynomialRing<Rationals>;
    type Function = Polynomial<Rationals>;

    fn f(source: &str) -> Function {
        source.parse().expect("a polynomial")
    }

    fn s(name: &str) -> Symbol<Q> {
        Symbol::new(name)
    }

    fn space() -> PhaseSpace<Functions> {
        PhaseSpace::new([(s("x"), s("px")), (s("y"), s("py")), (s("z"), s("pz"))])
    }

    fn functions() -> Vec<Function> {
        vec![
            f("x"),
            f("py"),
            f("x * px + y^2 * pz"),
            f("px^2 + py^2 + pz^2 + x * y * z"),
            f("3 * z * px - x^3 * py"),
        ]
    }

    fn angular_momentum() -> [Function; 3] {
        [
            f("y * pz - z * py"),
            f("z * px - x * pz"),
            f("x * py - y * px"),
        ]
    }

    #[test]
    fn coordinates_and_momenta_have_the_canonical_brackets() {
        let space = space();
        for (i, (qi, pi)) in space.pairs().iter().enumerate() {
            for (j, (qj, pj)) in space.pairs().iter().enumerate() {
                let (qi, pi): (Function, Function) = (qi.clone().into(), pi.clone().into());
                let (qj, pj): (Function, Function) = (qj.clone().into(), pj.clone().into());
                let delta = if i == j {
                    Functions::one()
                } else {
                    Functions::zero()
                };
                assert_eq!(space.poisson_bracket(&qi, &qj), Functions::zero());
                assert_eq!(space.poisson_bracket(&pi, &pj), Functions::zero());
                assert_eq!(space.poisson_bracket(&qi, &pj), delta);
            }
        }
    }

    #[test]
    fn the_poisson_bracket_is_skew_and_additive() {
        let space = space();
        for a in functions() {
            assert_eq!(space.poisson_bracket(&a, &a), Functions::zero());
            for b in functions() {
                assert_eq!(
                    space.poisson_bracket(&a, &b),
                    Functions::negate(space.poisson_bracket(&b, &a))
                );
                for c in functions() {
                    assert_eq!(
                        space.poisson_bracket(&a, &Functions::add(b.clone(), c.clone())),
                        Functions::add(
                            space.poisson_bracket(&a, &b),
                            space.poisson_bracket(&a, &c)
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn the_poisson_bracket_satisfies_the_leibniz_rule() {
        let space = space();
        for a in functions() {
            for b in functions() {
                for c in functions() {
                    assert_eq!(
                        space.poisson_bracket(&a, &Functions::multiply(b.clone(), c.clone())),
                        Functions::add(
                            Functions::multiply(space.poisson_bracket(&a, &b), c.clone()),
                            Functions::multiply(b.clone(), space.poisson_bracket(&a, &c))
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn the_poisson_bracket_satisfies_the_jacobi_identity() {
        let space = space();
        let cyclic = |a: &Function, b: &Function, c: &Function| {
            space.poisson_bracket(a, &space.poisson_bracket(b, c))
        };
        for a in functions() {
            for b in functions() {
                for c in functions() {
                    let sum = [cyclic(&a, &b, &c), cyclic(&b, &c, &a), cyclic(&c, &a, &b)]
                        .into_iter()
                        .fold(Functions::zero(), Functions::add);
                    assert_eq!(sum, Functions::zero());
                }
            }
        }
    }

    #[test]
    fn angular_momenta_close_under_the_bracket() {
        let space = space();
        let [lx, ly, lz] = angular_momentum();
        assert_eq!(space.poisson_bracket(&lx, &ly), lz);
        assert_eq!(space.poisson_bracket(&ly, &lz), lx);
        assert_eq!(space.poisson_bracket(&lz, &lx), ly);
    }

    #[test]
    fn a_central_potential_conserves_angular_momentum_and_energy() {
        let space = space();
        let h = f("px^2 + py^2 + pz^2 + (x^2 + y^2 + z^2)^2");
        assert!(space.is_conserved(&h, &h));
        for l in angular_momentum() {
            assert!(space.is_conserved(&l, &h));
        }
        assert!(!space.is_conserved(&f("px"), &h));
    }

    #[test]
    fn hamilton_equations_of_the_oscillator_exchange_position_and_momentum() {
        let space = PhaseSpace::<Functions>::new([(s("q"), s("p"))]);
        let h = f("p^2 + 9 * q^2");
        assert_eq!(
            space.hamilton_equations(&h),
            vec![(f("2 * p"), f("-18 * q"))]
        );
        assert_eq!(space.time_derivative(&f("q"), &h), f("2 * p"));
        assert_eq!(space.time_derivative(&f("p"), &h), f("-18 * q"));
    }

    #[test]
    fn canonical_transformations_are_recognized_by_their_brackets() {
        let space = PhaseSpace::<Functions>::new([(s("q"), s("p"))]);
        assert!(space.is_canonical(&[(f("q"), f("p"))]));
        assert!(space.is_canonical(&[(f("p"), f("-1 * q"))]));
        assert!(space.is_canonical(&[(f("q"), f("p + q^2"))]));
        assert!(!space.is_canonical(&[(f("2 * q"), f("p"))]));
        assert!(!space.is_canonical(&[(f("p"), f("q"))]));
        assert!(!space.is_canonical(&[]));

        let plane = PhaseSpace::<Functions>::new([(s("x"), s("px")), (s("y"), s("py"))]);
        assert!(plane.is_canonical(&[(f("y"), f("py")), (f("x"), f("px"))]));
        assert!(plane.is_canonical(&[(f("x + y"), f("px")), (f("y"), f("py - px"))]));
        assert!(!plane.is_canonical(&[(f("x + y"), f("px")), (f("y"), f("py"))]));
    }

    fn motion(name: &str) -> Motion<Functions> {
        Motion {
            position: Variable::of(s(name)),
            velocity: Variable::of(s(&format!("v{name}"))),
            acceleration: Variable::of(s(&format!("a{name}"))),
        }
    }

    fn plane() -> ConfigurationSpace<Functions> {
        ConfigurationSpace::new([motion("x"), motion("y")])
    }

    fn lagrangians() -> Vec<Function> {
        vec![
            f("vx^2 + vy^2"),
            f("m * vx^2 + m * vy^2 - k * x^2 - k * y^2"),
            f("vx^2 + vy^2 - (x^2 + y^2)^2"),
            f("x^2 * vx^2 + vx * vy + y * vx - x^3 * y"),
        ]
    }

    #[test]
    fn the_oscillator_has_the_equation_of_motion_of_a_spring() {
        let line = ConfigurationSpace::<Functions>::new([motion("q")]);
        let l = f("m * vq^2 - k * q^2");
        assert_eq!(line.momenta(&l), vec![f("2 * m * vq")]);
        assert_eq!(line.energy(&l), f("m * vq^2 + k * q^2"));
        assert_eq!(line.euler_lagrange(&l), vec![f("2 * m * aq + 2 * k * q")]);
    }

    #[test]
    fn a_free_particle_does_not_accelerate() {
        assert_eq!(
            plane().euler_lagrange(&f("vx^2 + vy^2")),
            vec![f("2 * ax"), f("2 * ay")]
        );
    }

    #[test]
    fn the_energy_changes_at_the_rate_the_equations_of_motion_fail() {
        // dE/dt = \sum_i \dot{q}_i E_i, so the energy is conserved on
        // solutions.
        let plane = plane();
        for l in lagrangians() {
            let rate = plane
                .motions()
                .iter()
                .zip(plane.euler_lagrange(&l))
                .map(|(motion, e)| Functions::multiply(motion.velocity.function().clone(), e))
                .fold(Functions::zero(), Functions::add);
            assert_eq!(plane.total_time_derivative(&plane.energy(&l)), rate);
        }
    }

    #[test]
    fn adding_a_total_time_derivative_leaves_the_equations_of_motion_alone() {
        let plane = plane();
        let gauge = plane.total_time_derivative(&f("x^2 * y + 3 * y^3"));
        for l in lagrangians() {
            assert_eq!(
                plane.euler_lagrange(&Functions::add(l.clone(), gauge.clone())),
                plane.euler_lagrange(&l)
            );
        }
    }

    #[test]
    fn rotation_symmetry_gives_the_angular_momentum_its_rate_of_change() {
        // For a rotation-invariant Lagrangian,
        // d/dt (x p_y - y p_x) = x E_y - y E_x: Noether's theorem.
        let plane = plane();
        for l in [f("vx^2 + vy^2"), f("vx^2 + vy^2 - (x^2 + y^2)^2")] {
            let momenta = plane.momenta(&l);
            let equations = plane.euler_lagrange(&l);
            let angular = Functions::add(
                Functions::multiply(f("x"), momenta[1].clone()),
                Functions::negate(Functions::multiply(f("y"), momenta[0].clone())),
            );
            let torque = Functions::add(
                Functions::multiply(f("x"), equations[1].clone()),
                Functions::negate(Functions::multiply(f("y"), equations[0].clone())),
            );
            assert_eq!(plane.total_time_derivative(&angular), torque);
        }
    }

    #[test]
    fn the_mass_matrix_holds_the_coefficients_of_the_accelerations() {
        let plane = plane();
        for l in lagrangians() {
            let mass = plane.mass_matrix(&l);
            for (i, e) in plane.euler_lagrange(&l).into_iter().enumerate() {
                for (j, motion) in plane.motions().iter().enumerate() {
                    assert_eq!(
                        Functions::derive(e.clone(), motion.acceleration.index()),
                        *mass.entry(i, j)
                    );
                }
            }
        }
        assert_eq!(
            plane.mass_matrix(&f("x^2 * vx^2 + vx * vy")),
            Matrix::from_rows(vec![vec![f("2 * x^2"), f("1")], vec![f("1"), f("0")]])
        );
    }

    #[test]
    fn the_flow_series_of_the_oscillator_alternates_position_and_momentum() {
        let space = PhaseSpace::<Functions>::new([(s("q"), s("p"))]);
        // H = (p^2 + q^2) / 2 scaled by two: \dot{q} = 2 p, \dot{p} = -2 q.
        assert_eq!(
            space.flow_series(&f("q"), &f("p^2 + q^2"), 4),
            vec![f("q"), f("2 * p"), f("-4 * q"), f("-8 * p"), f("16 * q")]
        );
        assert_eq!(space.flow_series(&f("q"), &f("p^2"), 0), vec![f("q")]);
    }

    #[test]
    fn the_noether_charge_changes_by_the_variation_and_the_equations_of_motion() {
        let plane = plane();
        let generators = [
            [f("1"), f("0")],
            [f("-1 * y"), f("x")],
            [f("x"), f("y")],
            [f("vx"), f("vy")],
        ];
        for l in lagrangians() {
            let equations = plane.euler_lagrange(&l);
            for generator in &generators {
                let on_shell = generator
                    .iter()
                    .zip(&equations)
                    .map(|(xi, e)| Functions::multiply(xi.clone(), e.clone()))
                    .fold(Functions::zero(), Functions::add);
                assert_eq!(
                    plane.total_time_derivative(&plane.noether_charge(&l, generator)),
                    Functions::add(plane.variation(&l, generator), on_shell)
                );
            }
        }
    }

    #[test]
    fn rotations_are_a_symmetry_of_a_central_potential_and_translations_are_not() {
        let plane = plane();
        let l = f("vx^2 + vy^2 - (x^2 + y^2)^2");
        let rotation = [f("-1 * y"), f("x")];
        assert_eq!(plane.variation(&l, &rotation), Functions::zero());
        assert_eq!(
            plane.noether_charge(&l, &rotation),
            f("2 * x * vy - 2 * y * vx")
        );
        assert_ne!(plane.variation(&l, &[f("1"), f("0")]), Functions::zero());
    }

    type Fractions = FractionField<Functions>;

    fn fraction(source: &str) -> Frac<Functions> {
        Quotient::new(Fraction::integral(f(source)))
    }

    fn ratio(numerator: &str, denominator: &str) -> Frac<Functions> {
        Quotient::new(Fraction::new(f(numerator), f(denominator)))
    }

    fn rational_motion(name: &str) -> Motion<Fractions> {
        let variable = |name: String| Variable::new(s(&name), fraction(&name));
        Motion {
            position: variable(name.to_string()),
            velocity: variable(format!("v{name}")),
            acceleration: variable(format!("a{name}")),
        }
    }

    #[test]
    fn the_legendre_transform_of_the_oscillator_divides_by_the_mass() {
        let line = ConfigurationSpace::<Fractions>::new([rational_motion("q")]);
        let transform = line
            .legendre_transform(&fraction("m * vq^2 - k * q^2"), &[fraction("p")])
            .expect("a regular quadratic Lagrangian");
        assert_eq!(transform.velocities, vec![ratio("p", "2 * m")]);
        assert_eq!(
            transform.hamiltonian,
            Fractions::add(ratio("p^2", "4 * m"), fraction("k * q^2"))
        );
    }

    #[test]
    fn a_term_linear_in_the_velocities_shifts_the_momentum() {
        // l = (vx^2 + vy^2) / 2 scaled by two, plus the coupling y vx.
        let plane =
            ConfigurationSpace::<Fractions>::new([rational_motion("x"), rational_motion("y")]);
        let transform = plane
            .legendre_transform(
                &fraction("vx^2 + vy^2 + y * vx - x^2"),
                &[fraction("px"), fraction("py")],
            )
            .expect("a regular quadratic Lagrangian");
        assert_eq!(
            transform.velocities,
            vec![ratio("px - y", "2"), ratio("py", "2")]
        );
        assert_eq!(
            transform.hamiltonian,
            Fractions::add(ratio("(px - y)^2 + py^2", "4"), fraction("x^2"))
        );
    }

    #[test]
    fn a_position_dependent_mass_matrix_is_inverted() {
        // Polar coordinates: l = vr^2 + r^2 vt^2 - r^2.
        let polar =
            ConfigurationSpace::<Fractions>::new([rational_motion("r"), rational_motion("t")]);
        let transform = polar
            .legendre_transform(
                &fraction("vr^2 + r^2 * vt^2 - r^2"),
                &[fraction("pr"), fraction("pt")],
            )
            .expect("a regular quadratic Lagrangian");
        assert_eq!(
            transform.velocities,
            vec![ratio("pr", "2"), ratio("pt", "2 * r^2")]
        );
        assert_eq!(
            transform.hamiltonian,
            Fractions::add(
                Fractions::add(ratio("pr^2", "4"), ratio("pt^2", "4 * r^2")),
                fraction("r^2")
            )
        );
    }

    #[test]
    fn the_hamiltonian_is_the_energy_at_the_velocities_of_the_momenta() {
        // With p_i replaced by the momenta of l, the velocities come back
        // and the Hamiltonian is the energy function.
        let plane =
            ConfigurationSpace::<Fractions>::new([rational_motion("x"), rational_motion("y")]);
        for source in [
            "vx^2 + vy^2 + y * vx - x^2",
            "m * vx^2 + vx * vy + 3 * vy^2 - k * x^2 * y",
            "x^2 * vx^2 + vx * vy + y * vx - x^3 * y",
        ] {
            let l = fraction(source);
            let transform = plane
                .legendre_transform(&l, &plane.momenta(&l))
                .expect("a regular quadratic Lagrangian");
            assert_eq!(transform.velocities, vec![fraction("vx"), fraction("vy")]);
            assert_eq!(transform.hamiltonian, plane.energy(&l));
        }
    }

    #[test]
    fn lagrangians_that_are_singular_or_not_quadratic_have_no_legendre_transform() {
        let plane =
            ConfigurationSpace::<Fractions>::new([rational_motion("x"), rational_motion("y")]);
        let momenta = [fraction("px"), fraction("py")];
        assert_eq!(
            plane.legendre_transform(&fraction("vx^2 - y^2"), &momenta),
            None
        );
        assert_eq!(
            plane.legendre_transform(&fraction("vx^2 + 2 * vx * vy + vy^2"), &momenta),
            None
        );
        assert_eq!(
            plane.legendre_transform(&fraction("vx^3 + vy^2"), &momenta),
            None
        );
    }

    #[test]
    fn a_linear_change_of_coordinates_rewrites_the_lagrangian() {
        let new = ConfigurationSpace::new([motion("u"), motion("v")]);
        let l = f("vx^2 + vy^2 - 2 * x * y");
        assert_eq!(
            plane().in_coordinates(&l, &new, &[f("u + v"), f("u - v")]),
            Some(f("2 * vu^2 + 2 * vv^2 - 2 * u^2 + 2 * v^2"))
        );
    }

    #[test]
    fn euler_lagrange_expressions_are_covariant_under_point_transformations() {
        let old = plane();
        let new = ConfigurationSpace::new([motion("u"), motion("v")]);
        let positions = [f("u^2 - v^2"), f("2 * u * v + u")];
        let substitution = old.point_transformation(&new, &positions);
        for l in [
            f("vx^2 + vy^2 - x^2 * y"),
            f("x * vx * vy + y^3"),
            f("vx^3 + x * y * vy^2"),
        ] {
            let transformed = old.in_coordinates(&l, &new, &positions).expect("defined");
            let pulled_back: Vec<Function> = old
                .euler_lagrange(&l)
                .iter()
                .map(|e| Functions::compose(e, &substitution).expect("defined"))
                .collect();
            for (j, expression) in new.euler_lagrange(&transformed).into_iter().enumerate() {
                let index = new.motions()[j].position.index();
                let expected = pulled_back
                    .iter()
                    .zip(&positions)
                    .map(|(e, q)| e.clone() * Functions::derive(q.clone(), index))
                    .fold(Function::zero(), |sum, term| sum + term);
                assert_eq!(expression, expected);
            }
        }
    }

    #[test]
    fn a_free_particle_in_rationally_parametrized_polar_coordinates() {
        // x = r (1 - t^2) / (1 + t^2), y = 2 r t / (1 + t^2), so that t is
        // the tangent of half the polar angle.
        let old =
            ConfigurationSpace::<Fractions>::new([rational_motion("x"), rational_motion("y")]);
        let new =
            ConfigurationSpace::<Fractions>::new([rational_motion("r"), rational_motion("t")]);
        let l = fraction("vx^2 + vy^2");
        assert_eq!(
            old.in_coordinates(
                &l,
                &new,
                &[
                    ratio("r * (1 - t^2)", "1 + t^2"),
                    ratio("2 * r * t", "1 + t^2")
                ],
            ),
            Some(Fractions::add(
                fraction("vr^2"),
                ratio("4 * r^2 * vt^2", "(1 + t^2)^2")
            ))
        );
    }

    #[test]
    fn a_substitution_with_a_vanishing_denominator_is_undefined() {
        let line = ConfigurationSpace::<Fractions>::new([rational_motion("x")]);
        let new = ConfigurationSpace::<Fractions>::new([rational_motion("u")]);
        assert_eq!(
            line.in_coordinates(&ratio("1", "x - 1"), &new, &[fraction("1")]),
            None
        );
    }

    #[test]
    fn a_legendre_transform_prints_its_hamiltonian_and_velocities() {
        let line = ConfigurationSpace::<Fractions>::new([rational_motion("q")]);
        let transform = line
            .legendre_transform(&fraction("vq^2 - q^2"), &[fraction("p")])
            .expect("quadratic");
        assert_eq!(transform.to_string(), "H = 1/4*p^2 + q^2; dq/dt = (1/2*p)");
    }
}
