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

impl<D: Set> Symbol<D> {
    /// The Greek letters LaTeX has commands for, lowercase and the
    /// capitals that differ from Latin ones.
    const GREEK: [&'static str; 35] = [
        "alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa",
        "lambda", "mu", "nu", "xi", "pi", "rho", "sigma", "tau", "upsilon", "phi", "chi", "psi",
        "omega", "Gamma", "Delta", "Theta", "Lambda", "Xi", "Pi", "Sigma", "Upsilon", "Phi", "Psi",
        "Omega", "varphi",
    ];

    /// The name split into its body and subscript: at the first `_`, or
    /// else before trailing digits (`x1` is `x_{1}`).
    fn subscripted(&self) -> (&str, Option<&str>) {
        if let Some((body, subscript)) = self.name.split_once('_') {
            return (body, Some(subscript).filter(|s| !s.is_empty()));
        }
        let body = self.name.trim_end_matches(|c: char| c.is_ascii_digit());
        match &self.name[body.len()..] {
            digits if !digits.is_empty() && !body.is_empty() => (body, Some(digits)),
            _ => (&self.name, None),
        }
    }
}

/// The name, with a Greek letter's name as its command (`theta` is
/// `\theta`) and a suffix after `_`, or trailing digits, as a subscript
/// (`x_1` and `x1` are `x_{1}`).
impl<D: Set> crate::print::Latex for Symbol<D> {
    fn fmt_latex(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (body, subscript) = self.subscripted();
        if Self::GREEK.contains(&body) {
            write!(f, "\\{body}")?;
        } else {
            f.write_str(body)?;
        }
        match subscript {
            Some(subscript) => write!(f, "_{{{subscript}}}"),
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::print::Latex;

    fn latex(name: &str) -> String {
        Symbol::<i64>::new(name).latex().to_string()
    }

    #[test]
    fn greek_names_become_commands_and_suffixes_become_subscripts() {
        assert_eq!(latex("x"), "x");
        assert_eq!(latex("theta"), "\\theta");
        assert_eq!(latex("Omega_0"), "\\Omega_{0}");
        assert_eq!(latex("x1"), "x_{1}");
        assert_eq!(latex("x_max"), "x_{max}");
        assert_eq!(latex("beta12"), "\\beta_{12}");
        assert_eq!(latex("42"), "42");
        assert_eq!(latex("thetas"), "thetas");
    }
}
