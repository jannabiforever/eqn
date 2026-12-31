//! Dynamic geometry on eqn.
//!
//! A [`Construction`] is a list of objects that each depend on earlier ones:
//! free points, lines through two points, circles, and the points where two
//! objects meet. It is evaluated twice from the same description:
//!
//! - in `f64` while a point is dragged, which keeps up with the mouse, and
//! - in [`RealAlgebraic`](eqn_poly::real_algebraic::RealAlgebraic) at rest,
//!   where the meeting of a line and a circle is `1/2 + 1/2*sqrt(5)` and not
//!   `1.618033988749895`.

pub mod construction;
pub mod describe;
pub mod heptadecagon;
pub mod scalar;
pub mod shape;
pub mod steps;
pub mod view;

pub use construction::{Construction, Id, Object};
pub use shape::Shape;
