use eqn_algebra::algebra::Algebra;
use eqn_algebra::module::{Module, ModuleElem, ModuleScalar};
use eqn_algebra::ring::RingElem;

pub mod exterior;

/// Represents a clifford algebra `Cl<V, Q>`;
pub trait Clifford: Algebra {
    type Vectors: Module<Scalars = <Self as Module>::Scalars>;

    /// The embedding V -> A.
    fn vector(v: ModuleElem<Self::Vectors>) -> RingElem<Self>;
    /// The quadratic form Q: V -> scalars
    fn form(v: ModuleElem<Self::Vectors>) -> ModuleScalar<Self>;
}
