use crate::set::Set;

/// A map from the set `D` to the set `R`.
pub trait Map<D, R>
where
    D: Set,
    R: Set,
{
    /// The image of `d`.
    fn map(&self, d: D) -> R;
}
