use crate::set::Set;

/// Represents a symbol in expressions.
///
/// # See also
///
/// [`crate::rewriter::Expression`]
#[derive_where::derive_where(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Symbol<D: Set> {
    _domain_marker: std::marker::PhantomData<D>,
    name: String,
}

impl<D: Set> Symbol<D> {
    /// The symbol written `name`.
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            _domain_marker: std::marker::PhantomData,
            name: name.into(),
        }
    }

    /// The symbol's name, as written in source.
    pub fn name(&self) -> &str {
        &self.name
    }
}

impl<D: Set> AsRef<str> for Symbol<D> {
    fn as_ref(&self) -> &str {
        &self.name
    }
}

impl<D: Set> std::fmt::Display for Symbol<D> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.name.fmt(f)
    }
}

/// A symbol is written by its name.
impl<D: Set> crate::print::ToMath for Symbol<D> {
    fn to_math(&self) -> crate::print::Math {
        crate::print::Math::Symbol(self.name.clone())
    }
}
