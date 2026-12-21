use crate::set::Set;

/// A symbol: a name standing for an unknown or a parameter element of the
/// set `D`.
///
/// # Mental model
///
/// `x` in `x + 1 = 3`. A symbol is a name tagged with the set it ranges
/// over, and two symbols are the same variable exactly when their names
/// agree. It is not a value: no operation applies to a symbol itself, only
/// to an expression that contains it.
///
/// # Why the domain is in the type
///
/// An equation `x = y` between a symbol of the integers and a symbol of a
/// group is meaningless. Putting the set in the symbol's type makes an
/// expression over one set unable to contain a variable of another, so a
/// mix-up is a type error where a CAS with untyped variables finds it, if
/// at all, as a wrong answer.
///
/// # Examples
///
/// ```
/// use eqn_core::set::Z;
/// use eqn_core::symbol::Symbol;
///
/// let x = Symbol::<Z>::new("x");
/// assert_eq!(x.name(), "x");
/// assert_eq!(x, Symbol::<Z>::new("x"));
/// assert_ne!(x, Symbol::<Z>::new("y"));
/// ```
///
/// # See also
///
/// [`Expression`](crate::rewriter::Expression), whose leaves they are, and
/// [`Equation::solve_for`](crate::solver::Equation::solve_for), which names
/// the unknown by one.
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

/// A symbol is written as its name.
impl<D: Set> eqn_parser::ToAst for Symbol<D> {
    fn notation() -> anyhow::Result<eqn_parser::Grammar> {
        Ok(eqn_parser::Grammar::new())
    }

    fn to_ast(&self) -> eqn_parser::Ast {
        eqn_parser::Ast::Ident(self.name.clone())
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
