//! Classical thermodynamics of systems with two independent state
//! variables, by Jacobians.
//!
//! A partial derivative at a fixed third quantity is a quotient of
//! Jacobians, `(\partial x / \partial y)_z =
//! \partial(x, z) / \partial(y, z)`, so every relation between partial
//! derivatives of state functions is an identity between Jacobians.

use eqn_algebra::differential::{DerivationIndex, DifferentialRing};
use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;

/// The states of a system with two independent state variables: the state
/// functions are the elements of the differential ring `F`, and the two
/// variables are names of its derivations.
pub struct StateSpace<F: DifferentialRing> {
    variables: [DerivationIndex<F>; 2],
}

impl<F: DifferentialRing> StateSpace<F> {
    /// The state space with the two given independent variables.
    pub fn new(first: DerivationIndex<F>, second: DerivationIndex<F>) -> Self {
        Self {
            variables: [first, second],
        }
    }

    /// The two independent variables.
    pub fn variables(&self) -> &[DerivationIndex<F>; 2] {
        &self.variables
    }

    /// The Jacobian `\partial(f, g) / \partial(a, b) = f_a g_b - f_b g_a`
    /// in the independent variables `a`, `b`.
    ///
    /// It is bilinear and skew, and satisfies the Leibniz rule in each
    /// argument. Under a change of independent variables every Jacobian is
    /// multiplied by the same factor, so quotients of Jacobians do not
    /// depend on the choice.
    pub fn jacobian(&self, f: &RingElem<F>, g: &RingElem<F>) -> RingElem<F> {
        let [a, b] = &self.variables;
        F::add(
            F::multiply(F::derive(f.clone(), a), F::derive(g.clone(), b)),
            F::negate(F::multiply(
                F::derive(f.clone(), b),
                F::derive(g.clone(), a),
            )),
        )
    }
}

impl<F: DifferentialRing + Field> StateSpace<F> {
    /// The partial derivative `(\partial x / \partial y)_z` of `x` by `y`
    /// at fixed `z`, the quotient
    /// `\partial(x, z) / \partial(y, z)` of Jacobians.
    ///
    /// `None` when `\partial(y, z)` is the zero of `F`, so that `y` and `z`
    /// are not independent.
    pub fn partial(
        &self,
        x: &RingElem<F>,
        y: &RingElem<F>,
        z: &RingElem<F>,
    ) -> Option<RingElem<F>> {
        let denominator = self.jacobian(y, z);
        (denominator != F::zero()).then(|| F::multiply(self.jacobian(x, z), F::invert(denominator)))
    }
}

/// A simple thermodynamic system, given by its fundamental relation: the
/// internal energy `U` as a function of the entropy `S` and the volume `V`,
/// with `dU = T dS - P dV`.
pub struct SimpleSystem<F: DifferentialRing> {
    states: StateSpace<F>,
    entropy: RingElem<F>,
    volume: RingElem<F>,
    internal_energy: RingElem<F>,
}

impl<F: DifferentialRing> SimpleSystem<F>
where
    DerivationIndex<F>: Clone + Into<RingElem<F>>,
{
    /// The system with the internal energy `internal_energy` as a function
    /// of the variables `entropy` and `volume`.
    pub fn new(
        entropy: DerivationIndex<F>,
        volume: DerivationIndex<F>,
        internal_energy: RingElem<F>,
    ) -> Self {
        Self {
            entropy: entropy.clone().into(),
            volume: volume.clone().into(),
            states: StateSpace::new(entropy, volume),
            internal_energy,
        }
    }
}

impl<F: DifferentialRing> SimpleSystem<F> {
    /// The system with the internal energy `internal_energy`, where the
    /// names of the derivations by entropy and volume are not themselves
    /// functions and the two functions are given beside them.
    pub fn with_functions(
        entropy: (DerivationIndex<F>, RingElem<F>),
        volume: (DerivationIndex<F>, RingElem<F>),
        internal_energy: RingElem<F>,
    ) -> Self {
        Self {
            states: StateSpace::new(entropy.0, volume.0),
            entropy: entropy.1,
            volume: volume.1,
            internal_energy,
        }
    }

    /// The state space, with entropy and volume as independent variables.
    pub fn states(&self) -> &StateSpace<F> {
        &self.states
    }

    /// The entropy `S`.
    pub fn entropy(&self) -> RingElem<F> {
        self.entropy.clone()
    }

    /// The volume `V`.
    pub fn volume(&self) -> RingElem<F> {
        self.volume.clone()
    }

    /// The internal energy `U`.
    pub fn internal_energy(&self) -> RingElem<F> {
        self.internal_energy.clone()
    }

    /// The temperature `T = (\partial U / \partial S)_V`.
    pub fn temperature(&self) -> RingElem<F> {
        F::derive(self.internal_energy.clone(), &self.states.variables[0])
    }

    /// The pressure `P = -(\partial U / \partial V)_S`.
    pub fn pressure(&self) -> RingElem<F> {
        F::negate(F::derive(
            self.internal_energy.clone(),
            &self.states.variables[1],
        ))
    }

    /// The Helmholtz free energy `F = U - T S`, with `dF = -S dT - P dV`.
    pub fn helmholtz_energy(&self) -> RingElem<F> {
        F::add(
            self.internal_energy(),
            F::negate(F::multiply(self.temperature(), self.entropy())),
        )
    }

    /// The enthalpy `H = U + P V`, with `dH = T dS + V dP`.
    pub fn enthalpy(&self) -> RingElem<F> {
        F::add(
            self.internal_energy(),
            F::multiply(self.pressure(), self.volume()),
        )
    }

    /// The Gibbs free energy `G = U - T S + P V`, with
    /// `dG = -S dT + V dP`.
    pub fn gibbs_energy(&self) -> RingElem<F> {
        F::add(
            self.helmholtz_energy(),
            F::multiply(self.pressure(), self.volume()),
        )
    }
}

impl<F: DifferentialRing + Field> SimpleSystem<F> {
    /// The partial derivative `(\partial x / \partial y)_z` of state
    /// functions, as in [`StateSpace::partial`].
    pub fn partial(
        &self,
        x: &RingElem<F>,
        y: &RingElem<F>,
        z: &RingElem<F>,
    ) -> Option<RingElem<F>> {
        self.states.partial(x, y, z)
    }

    /// The heat capacity at constant volume,
    /// `C_V = T (\partial S / \partial T)_V`.
    pub fn heat_capacity_at_constant_volume(&self) -> Option<RingElem<F>> {
        let slope = self.partial(&self.entropy, &self.temperature(), &self.volume)?;
        Some(F::multiply(self.temperature(), slope))
    }

    /// The heat capacity at constant pressure,
    /// `C_P = T (\partial S / \partial T)_P`.
    pub fn heat_capacity_at_constant_pressure(&self) -> Option<RingElem<F>> {
        let slope = self.partial(&self.entropy, &self.temperature(), &self.pressure())?;
        Some(F::multiply(self.temperature(), slope))
    }

    /// The thermal expansion coefficient,
    /// `\alpha = \frac{1}{V} (\partial V / \partial T)_P`.
    pub fn thermal_expansion(&self) -> Option<RingElem<F>> {
        let slope = self.partial(&self.volume, &self.temperature(), &self.pressure())?;
        Some(F::multiply(F::invert(self.volume()), slope))
    }

    /// The isothermal compressibility,
    /// `\kappa_T = -\frac{1}{V} (\partial V / \partial P)_T`.
    pub fn isothermal_compressibility(&self) -> Option<RingElem<F>> {
        let slope = self.partial(&self.volume, &self.pressure(), &self.temperature())?;
        Some(F::negate(F::multiply(F::invert(self.volume()), slope)))
    }

    /// The adiabatic compressibility,
    /// `\kappa_S = -\frac{1}{V} (\partial V / \partial P)_S`.
    pub fn adiabatic_compressibility(&self) -> Option<RingElem<F>> {
        let slope = self.partial(&self.volume, &self.pressure(), &self.entropy)?;
        Some(F::negate(F::multiply(F::invert(self.volume()), slope)))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_algebra::ring::{Ring, SemiRing};
    use eqn_core::quotient::Quotient;
    use eqn_core::symbol::Symbol;
    use eqn_poly::PolynomialRing;

    use super::*;

    type Polynomials = PolynomialRing<(QAdd, QMul)>;
    type Functions = FractionField<Polynomials>;
    type Function = Frac<Polynomials>;

    fn ratio(numerator: &str, denominator: &str) -> Function {
        Quotient::new(Fraction::new(
            numerator.parse().expect("a polynomial"),
            denominator.parse().expect("a polynomial"),
        ))
    }

    fn f(source: &str) -> Function {
        ratio(source, "1")
    }

    fn s(name: &str) -> Symbol<Q> {
        Symbol::new(name)
    }

    /// Fundamental relations `U(S, V)`, with a parameter `a`.
    fn systems() -> Vec<SimpleSystem<Functions>> {
        [
            ratio("S^3", "V"),
            ratio("S^4", "V^2"),
            ratio("a * S^3 + S^4", "V^2"),
        ]
        .into_iter()
        .map(|u| SimpleSystem::with_functions((s("S"), f("S")), (s("V"), f("V")), u))
        .collect()
    }

    fn product(factors: &[Function]) -> Function {
        factors
            .iter()
            .cloned()
            .fold(Functions::one(), Functions::multiply)
    }

    #[test]
    fn temperature_and_pressure_are_the_slopes_of_the_internal_energy() {
        let system = &systems()[0];
        assert_eq!(system.temperature(), ratio("3 * S^2", "V"));
        assert_eq!(system.pressure(), ratio("S^3", "V^2"));
        assert_eq!(system.helmholtz_energy(), ratio("-2 * S^3", "V"));
        assert_eq!(system.enthalpy(), ratio("2 * S^3", "V"));
        assert_eq!(system.gibbs_energy(), ratio("-1 * S^3", "V"));
    }

    #[test]
    fn temperature_entropy_and_pressure_volume_span_the_same_area() {
        // \partial(T, S) = \partial(P, V): all four Maxwell relations at
        // once.
        for system in systems() {
            let states = system.states();
            assert_eq!(
                states.jacobian(&system.temperature(), &system.entropy()),
                states.jacobian(&system.pressure(), &system.volume())
            );
        }
    }

    #[test]
    fn the_four_maxwell_relations_hold() {
        for system in systems() {
            let (t, p, s, v) = (
                system.temperature(),
                system.pressure(),
                system.entropy(),
                system.volume(),
            );
            let d = |x: &Function, y: &Function, z: &Function| {
                system.partial(x, y, z).expect("independent variables")
            };
            // dU: (dT/dV)_S = -(dP/dS)_V
            assert_eq!(d(&t, &v, &s), Functions::negate(d(&p, &s, &v)));
            // dH: (dT/dP)_S = (dV/dS)_P
            assert_eq!(d(&t, &p, &s), d(&v, &s, &p));
            // dF: (dS/dV)_T = (dP/dT)_V
            assert_eq!(d(&s, &v, &t), d(&p, &t, &v));
            // dG: (dS/dP)_T = -(dV/dT)_P
            assert_eq!(d(&s, &p, &t), Functions::negate(d(&v, &t, &p)));
        }
    }

    #[test]
    fn the_potentials_have_their_natural_slopes() {
        for system in systems() {
            let (t, p, s, v) = (
                system.temperature(),
                system.pressure(),
                system.entropy(),
                system.volume(),
            );
            let d = |x: &Function, y: &Function, z: &Function| {
                system.partial(x, y, z).expect("independent variables")
            };
            let minus = Functions::negate;
            assert_eq!(d(&system.internal_energy(), &s, &v), t);
            assert_eq!(d(&system.internal_energy(), &v, &s), minus(p.clone()));
            assert_eq!(d(&system.helmholtz_energy(), &t, &v), minus(s.clone()));
            assert_eq!(d(&system.helmholtz_energy(), &v, &t), minus(p.clone()));
            assert_eq!(d(&system.enthalpy(), &s, &p), t);
            assert_eq!(d(&system.enthalpy(), &p, &s), v);
            assert_eq!(d(&system.gibbs_energy(), &t, &p), minus(s.clone()));
            assert_eq!(d(&system.gibbs_energy(), &p, &t), v);
        }
    }

    #[test]
    fn partial_derivatives_satisfy_the_reciprocal_cyclic_and_chain_rules() {
        for system in systems() {
            let (x, y, z, w) = (
                system.temperature(),
                system.pressure(),
                system.volume(),
                system.enthalpy(),
            );
            let d = |x: &Function, y: &Function, z: &Function| {
                system.partial(x, y, z).expect("independent variables")
            };
            // (dx/dy)_z (dy/dx)_z = 1
            assert_eq!(product(&[d(&x, &y, &z), d(&y, &x, &z)]), Functions::one());
            // (dx/dy)_z (dy/dz)_x (dz/dx)_y = -1
            assert_eq!(
                product(&[d(&x, &y, &z), d(&y, &z, &x), d(&z, &x, &y)]),
                Functions::negate(Functions::one())
            );
            // (dx/dy)_z = (dx/dw)_z (dw/dy)_z
            assert_eq!(d(&x, &y, &z), product(&[d(&x, &w, &z), d(&w, &y, &z)]));
            // (dx/dy)_z = (dx/dy)_w + (dx/dw)_y (dw/dy)_z
            assert_eq!(
                d(&x, &y, &z),
                Functions::add(d(&x, &y, &w), product(&[d(&x, &w, &y), d(&w, &y, &z)]))
            );
            // A quantity does not change at fixed itself.
            assert_eq!(d(&z, &y, &z), Functions::zero());
            assert_eq!(system.partial(&x, &z, &z), None);
        }
    }

    #[test]
    fn the_heat_capacities_differ_by_the_expansion_work() {
        // C_P - C_V = T V \alpha^2 / \kappa_T
        for system in systems() {
            let c_v = system.heat_capacity_at_constant_volume().unwrap();
            let c_p = system.heat_capacity_at_constant_pressure().unwrap();
            let alpha = system.thermal_expansion().unwrap();
            let kappa_t = system.isothermal_compressibility().unwrap();
            assert_eq!(
                Functions::add(c_p, Functions::negate(c_v)),
                product(&[
                    system.temperature(),
                    system.volume(),
                    alpha.clone(),
                    alpha,
                    Functions::invert(kappa_t)
                ])
            );
        }
    }

    #[test]
    fn the_compressibilities_are_in_the_ratio_of_the_heat_capacities() {
        // \kappa_T / \kappa_S = C_P / C_V
        for system in systems() {
            let c_v = system.heat_capacity_at_constant_volume().unwrap();
            let c_p = system.heat_capacity_at_constant_pressure().unwrap();
            let kappa_t = system.isothermal_compressibility().unwrap();
            let kappa_s = system.adiabatic_compressibility().unwrap();
            assert_eq!(
                Functions::multiply(kappa_t, c_v),
                Functions::multiply(kappa_s, c_p)
            );
        }
    }

    #[test]
    fn the_response_functions_of_a_sample_system_have_closed_forms() {
        // U = S^3 / V: T = 3 S^2 / V, P = S^3 / V^2.
        let system = &systems()[0];
        assert_eq!(
            system.heat_capacity_at_constant_volume(),
            Some(ratio("S", "2"))
        );
        assert_eq!(
            system.adiabatic_compressibility(),
            Some(ratio("V^2", "2 * S^3"))
        );
        // P V^2 = S^3 and T V = 3 S^2 give P = (T / 3)^{3/2} V^{-1/2}: at
        // fixed T, d ln P = -d ln V / 2, so \kappa_T = 2 / P.
        assert_eq!(
            system.isothermal_compressibility(),
            Some(ratio("2 * V^2", "S^3"))
        );
    }

    #[test]
    fn the_jacobian_is_skew_and_satisfies_the_leibniz_rule() {
        let states = StateSpace::<Functions>::new(s("S"), s("V"));
        let samples = [
            f("S"),
            ratio("S^2", "V"),
            f("S * V + V^3"),
            ratio("1", "S + V"),
        ];
        for a in &samples {
            assert_eq!(states.jacobian(a, a), Functions::zero());
            for b in &samples {
                assert_eq!(
                    states.jacobian(a, b),
                    Functions::negate(states.jacobian(b, a))
                );
                for c in &samples {
                    assert_eq!(
                        states.jacobian(a, &Functions::multiply(b.clone(), c.clone())),
                        Functions::add(
                            Functions::multiply(states.jacobian(a, b), c.clone()),
                            Functions::multiply(b.clone(), states.jacobian(a, c))
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn an_extensive_energy_leaves_temperature_and_pressure_dependent() {
        // U homogeneous of degree one in (S, V): T and P depend on S / V
        // alone, so nothing can be differentiated at fixed T by P.
        let system = SimpleSystem::<Functions>::with_functions(
            (s("S"), f("S")),
            (s("V"), f("V")),
            ratio("a * S^3 + S^2 * V", "V^2"),
        );
        let (t, p) = (system.temperature(), system.pressure());
        assert_eq!(system.states().jacobian(&t, &p), Functions::zero());
        assert_eq!(system.partial(&system.volume(), &p, &t), None);
        assert_eq!(system.isothermal_compressibility(), None);
        assert_eq!(system.gibbs_energy(), Functions::zero());
    }
}
