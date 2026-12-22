use std::collections::HashMap;

use crate::Token;

/// The side a chain of one infix operator groups toward.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Assoc {
    /// `a op b op c` reads as `(a op b) op c`.
    Left,
    /// `a op b op c` reads as `a op (b op c)`.
    Right,
}

impl Assoc {
    /// The left and right binding powers of an infix operator at
    /// `precedence`: the power on the side away from the associativity is
    /// raised by one, so a chain of the operator groups toward that side.
    fn powers(self, precedence: u8) -> (u16, u16) {
        let base = Grammar::base(precedence);
        match self {
            Self::Left => (base, base + 1),
            Self::Right => (base + 1, base),
        }
    }
}

/// What an operator symbol or a function name means, for anything that
/// writes a parsed tree in a notation other than its source text, such as
/// LaTeX. The parser itself never looks at roles: they only describe the
/// tree it builds. A symbol without a role is an operation with no
/// standard notation.
///
/// # Mental model
///
/// A label on a symbol that says which mathematical operation it spells,
/// independent of how it is spelled. `+`, `\oplus` and `\cup` may all be
/// the join of a structure; the role is what a printer reads to decide that
/// two of them are written alike.
///
/// # Why this shape
///
/// Meaning is attached to the grammar, not to the tree or to the printer. The
/// tree stays untyped, so one [`Ast`](crate::Ast) can be written in several
/// notations, and a printer works for every type that declares roles, with no
/// knowledge of any of them. A role is deliberately coarse: it names an
/// operation, not a representation, so a new type reuses an existing role
/// rather than asking printers to learn about it.
///
/// # Examples
///
/// A printer reads roles and never the spelling. This one writes the same
/// tree for two grammars that spell the operators differently:
///
/// ```
/// use eqn_parser::{Assoc, Ast, Grammar, Role};
///
/// fn words(grammar: &Grammar, ast: &Ast) -> String {
///     match ast {
///         Ast::Ident(name) => name.clone(),
///         Ast::Infix(op, a, b) => {
///             let name = match grammar.role_of(op) {
///                 Some(Role::Sum) => "sum",
///                 Some(Role::Product { .. }) => "product",
///                 _ => "operation",
///             };
///             format!("{name}({}, {})", words(grammar, a), words(grammar, b))
///         }
///         other => other.to_string(),
///     }
/// }
///
/// let ascii = Grammar::new()
///     .infix("+", 1, Assoc::Left)?
///     .infix("*", 2, Assoc::Left)?
///     .role("+", Role::Sum)?
///     .role("*", Role::Product { commutative: true })?;
/// let latex = Grammar::new()
///     .infix(r"\oplus", 1, Assoc::Left)?
///     .infix(r"\otimes", 2, Assoc::Left)?
///     .role(r"\oplus", Role::Sum)?
///     .role(r"\otimes", Role::Product { commutative: true })?;
///
/// assert_eq!(
///     words(&ascii, &ascii.parse("a + b * c")?),
///     "sum(a, product(b, c))"
/// );
/// assert_eq!(
///     words(&latex, &latex.parse(r"a \oplus b \otimes c")?),
///     "sum(a, product(b, c))"
/// );
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// # See also
///
/// [`Grammar::role`] declares one, [`Grammar::role_of`] and
/// [`Grammar::roles`] read them, and
/// [`ToAst::notation`](crate::ToAst::notation) is where a type hands its roles
/// to printers.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Role {
    /// Infix `a + b`.
    Sum,
    /// Infix `a - b`, a sum with the right operand negated, and prefix
    /// `-a`, the negation.
    Difference,
    /// Infix `a * b`.
    Product {
        /// Whether the factors commute, so that a printer may regroup them.
        commutative: bool,
    },
    /// Infix `a / b`, a product with the right operand inverted, and the
    /// inverse `/a` or `inv(a)` as a prefix or a function.
    Quotient,
    /// Infix `a^n`.
    Power,
    /// Infix `a^n` read as the multiple `n a`, the power in additive
    /// notation.
    Multiple,
    /// Infix `a \wedge b`.
    Wedge,
    /// Infix `a = b`.
    Equation,
    /// The function `D(f, x)`: the derivative of `f` with respect to `x`.
    Derivative,
    /// The function `Int(f, x)`: an antiderivative of `f` with respect to
    /// `x`.
    Integral,
    /// The function `d(a)`: the exterior derivative of `a`.
    Differential,
    /// Infix `a \vee b`, the join of a lattice.
    Join,
    /// Infix `a \wedge b`, the meet of a lattice.
    Meet,
    /// Prefix `\neg a`, the complement in a lattice.
    Complement,
}

/// What a symbol does after a complete operand: continues it as an infix
/// operator, or closes it as a postfix one. The two are exclusive, since
/// the parser could not tell them apart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Trailing {
    Infix { left: u16, right: u16 },
    Postfix { left: u16 },
}

impl Trailing {
    /// The binding power toward the operand on the left.
    pub(crate) fn left(self) -> u16 {
        match self {
            Self::Infix { left, .. } | Self::Postfix { left } => left,
        }
    }
}

/// One symbol's roles at the two places the parser meets it. A symbol may
/// fill both (`-` is commonly prefix and infix), since the two positions
/// never compete for the same token.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Operator {
    /// The right binding power when the symbol opens an operand: `op a`.
    prefix: Option<u16>,
    trailing: Option<Trailing>,
}

/// The operator table a parse runs against: which symbols are operators, and
/// with what fixity, precedence and associativity. Numeric literals,
/// identifiers, calls `f(a, b)` and parentheses are always available; every
/// operator is declared by the expression type that understands it, so this
/// crate names none.
///
/// A symbol may be declared in several roles (`-` is commonly both prefix
/// and infix) but not as both infix and postfix, which would be ambiguous.
/// Higher precedence binds tighter. A declaration that breaks these rules is
/// an error, not a table the parser could misread.
///
/// # Mental model
///
/// A table with one row per operator symbol, holding the fixity it plays at
/// each position, its binding power, and which way a chain of it leans. The
/// parser is the same program for every table; swapping the table changes the
/// language it reads. A grammar is built by chaining declarations, each of
/// which can fail, so a table that exists is a table that is unambiguous.
///
/// # Why this shape
///
/// The table is a value, not a type, so a notation can be derived at run time
/// from the type that owns it: a group written additively declares `+`, the
/// same group written multiplicatively declares `*`, and one grammar can be
/// built on another with [`alias`](Self::alias). Declarations are checked as
/// they are made, so the parser never has to decide between two readings.
///
/// The roles a grammar carries are kept apart from the binding rules. The
/// parser works only from fixity and power; [`Role`]s are annotations for
/// whoever prints the tree, so changing how an operator is displayed cannot
/// change how it is read.
///
/// # Examples
///
/// Prefix, infix and postfix, with juxtaposition standing for the product:
///
/// ```
/// use eqn_parser::{Assoc, Ast, Grammar};
///
/// let grammar = Grammar::new()
///     .infix("*", 2, Assoc::Left)?
///     .juxtaposition("*")?
///     .prefix("-", 3)?
///     .infix("^", 4, Assoc::Right)?
///     .postfix("!", 5)?;
///
/// let x = || Ast::Ident("x".into());
/// let two = || Ast::Number("2".into());
///
/// // `2 x ^ 2` is `2 * (x ^ 2)`, and `-x ^ 2` is `-(x ^ 2)`.
/// assert_eq!(
///     grammar.parse("2 x ^ 2")?,
///     Ast::infix("*", two(), Ast::infix("^", x(), two())),
/// );
/// assert_eq!(
///     grammar.parse("-x ^ 2")?,
///     Ast::Prefix("-".into(), Box::new(Ast::infix("^", x(), two()))),
/// );
/// // A postfix operator binds tighter than anything here.
/// assert_eq!(
///     grammar.parse("x!")?,
///     Ast::Postfix("!".into(), Box::new(x())),
/// );
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// A grammar built on another one, with a second spelling of subtraction at
/// the same level and the same meaning:
///
/// ```
/// use eqn_parser::{Assoc, Ast, Grammar, Role};
///
/// let grammar = Grammar::new()
///     .infix("-", 1, Assoc::Left)?
///     .role("-", Role::Difference)?
///     .alias(r"\setminus", "-")?;
///
/// assert_eq!(grammar.role_of(r"\setminus"), Some(Role::Difference));
/// assert_eq!(
///     grammar.parse(r"a \setminus b - c")?,
///     Ast::infix(
///         "-",
///         Ast::infix(r"\setminus", Ast::Ident("a".into()), Ast::Ident("b".into())),
///         Ast::Ident("c".into()),
///     ),
/// );
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// # See also
///
/// [`FromAst::grammar`](crate::FromAst::grammar) and
/// [`ToAst::notation`](crate::ToAst::notation) supply a type's grammar,
/// [`parse`](Self::parse) and [`unparse`](Self::unparse) run it in the two
/// directions, and [`Role`] says what its operators mean.
#[derive(Clone, Debug, Default)]
pub struct Grammar {
    operators: HashMap<String, Operator>,
    juxtaposition: Option<String>,
    roles: HashMap<String, Role>,
}

impl Grammar {
    /// A grammar with no operators.
    pub fn new() -> Self {
        Self::default()
    }

    /// The binding power of a precedence level, leaving room between levels
    /// for associativity.
    fn base(precedence: u8) -> u16 {
        (u16::from(precedence) + 1) * 2
    }

    /// Operator symbols must be lexically distinguishable from the atoms: they
    /// cannot start like an identifier or a number, and cannot contain the
    /// punctuation that is reserved for calls and grouping.
    fn check_symbol(symbol: &str) -> anyhow::Result<()> {
        let Some(first) = symbol.chars().next() else {
            anyhow::bail!("an operator symbol cannot be empty");
        };
        anyhow::ensure!(
            !(Token::opens_ident(first) || first.is_ascii_digit()),
            "operator `{symbol}` would lex as an identifier or a number"
        );
        anyhow::ensure!(
            !symbol
                .chars()
                .any(|c| c.is_whitespace() || "(),".contains(c)),
            "operator `{symbol}` contains whitespace or reserved punctuation"
        );
        Ok(())
    }

    /// The record for `symbol`, empty until a declaration fills a role.
    fn operator(&mut self, symbol: &str) -> &mut Operator {
        self.operators.entry(symbol.to_owned()).or_default()
    }

    /// Declares `symbol` as a prefix operator: `symbol a`.
    pub fn prefix(mut self, symbol: &str, precedence: u8) -> anyhow::Result<Self> {
        Self::check_symbol(symbol)?;
        self.operator(symbol).prefix = Some(Self::base(precedence));
        Ok(self)
    }

    /// Declares `symbol` as an infix operator: `a symbol b`.
    pub fn infix(mut self, symbol: &str, precedence: u8, assoc: Assoc) -> anyhow::Result<Self> {
        Self::check_symbol(symbol)?;
        let operator = self.operator(symbol);
        anyhow::ensure!(
            !matches!(operator.trailing, Some(Trailing::Postfix { .. })),
            "operator `{symbol}` is already postfix; it cannot also be infix"
        );
        let (left, right) = assoc.powers(precedence);
        operator.trailing = Some(Trailing::Infix { left, right });
        Ok(self)
    }

    /// Declares `symbol` as a postfix operator: `a symbol`.
    pub fn postfix(mut self, symbol: &str, precedence: u8) -> anyhow::Result<Self> {
        Self::check_symbol(symbol)?;
        let operator = self.operator(symbol);
        anyhow::ensure!(
            !matches!(operator.trailing, Some(Trailing::Infix { .. })),
            "operator `{symbol}` is already infix; it cannot also be postfix"
        );
        operator.trailing = Some(Trailing::Postfix {
            left: Self::base(precedence),
        });
        Ok(self)
    }

    /// Reads adjacent operands (`2 x`, `2(x + 1)`, `f(x) y`) as the infix
    /// operator `symbol`, which must already be declared.
    pub fn juxtaposition(mut self, symbol: &str) -> anyhow::Result<Self> {
        anyhow::ensure!(
            matches!(self.trailing(symbol), Some(Trailing::Infix { .. })),
            "juxtaposition must name a declared infix operator, not `{symbol}`"
        );
        self.juxtaposition = Some(symbol.to_owned());
        Ok(self)
    }

    /// Declares `symbol` to parse exactly like `existing` in every role the
    /// latter has, while keeping its own spelling in the tree. This is how a
    /// grammar built on another one slots a new operator in at the same
    /// level as one it already has.
    pub fn alias(mut self, symbol: &str, existing: &str) -> anyhow::Result<Self> {
        Self::check_symbol(symbol)?;
        let operator = *self
            .operators
            .get(existing)
            .ok_or_else(|| anyhow::anyhow!("cannot alias `{symbol}` to undeclared `{existing}`"))?;
        self.operators.insert(symbol.to_owned(), operator);
        if let Some(role) = self.roles.get(existing).copied() {
            self.roles.insert(symbol.to_owned(), role);
        }
        Ok(self)
    }

    /// Declares what the operator `symbol`, or the function called `name`,
    /// means (see [`Role`]). An operator must already be declared; a
    /// function name must read as an identifier.
    pub fn role(mut self, name: &str, role: Role) -> anyhow::Result<Self> {
        let is_function = name.chars().next().is_some_and(Token::opens_ident);
        anyhow::ensure!(
            is_function || self.operators.contains_key(name),
            "cannot give a role to undeclared operator `{name}`"
        );
        self.roles.insert(name.to_owned(), role);
        Ok(self)
    }

    /// What the operator or function `name` means, if declared.
    pub fn role_of(&self, name: &str) -> Option<Role> {
        self.roles.get(name).copied()
    }

    /// Every declared role, by symbol or function name.
    pub fn roles(&self) -> impl Iterator<Item = (&str, Role)> {
        self.roles.iter().map(|(name, role)| (name.as_str(), *role))
    }

    /// Every declared symbol, longest first, for longest-match lexing.
    pub(crate) fn symbols(&self) -> Vec<&str> {
        let mut symbols: Vec<&str> = self.operators.keys().map(String::as_str).collect();
        symbols.sort_unstable_by(|a, b| b.len().cmp(&a.len()).then(a.cmp(b)));
        symbols
    }

    pub(crate) fn prefix_power(&self, symbol: &str) -> Option<u16> {
        self.operators.get(symbol)?.prefix
    }

    pub(crate) fn trailing(&self, symbol: &str) -> Option<Trailing> {
        self.operators.get(symbol)?.trailing
    }

    /// The infix operator juxtaposition stands for, with its spelling.
    pub(crate) fn juxtaposition_operator(&self) -> Option<(&str, Trailing)> {
        let symbol = self.juxtaposition.as_deref()?;
        Some((symbol, self.trailing(symbol)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbols_are_longest_first() -> anyhow::Result<()> {
        let grammar = Grammar::new()
            .infix("+", 1, Assoc::Left)?
            .infix("++", 1, Assoc::Left)?
            .prefix("+", 2)?
            .infix("\\oplus", 1, Assoc::Left)?;
        assert_eq!(grammar.symbols(), ["\\oplus", "++", "+"]);
        Ok(())
    }

    #[test]
    fn alias_copies_every_fixity() -> anyhow::Result<()> {
        let grammar = Grammar::new()
            .infix("-", 1, Assoc::Left)?
            .prefix("-", 3)?
            .alias("\u{2212}", "-")?;
        assert_eq!(grammar.operators["\u{2212}"], grammar.operators["-"]);
        Ok(())
    }

    #[test]
    fn rejects_word_like_symbols() {
        let error = Grammar::new().infix("mod", 1, Assoc::Left).unwrap_err();
        assert_eq!(
            error.to_string(),
            "operator `mod` would lex as an identifier or a number"
        );
    }

    #[test]
    fn rejects_infix_postfix_ambiguity() -> anyhow::Result<()> {
        let error = Grammar::new()
            .infix("!", 1, Assoc::Left)?
            .postfix("!", 2)
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "operator `!` is already infix; it cannot also be postfix"
        );
        Ok(())
    }

    #[test]
    fn juxtaposition_needs_a_declared_operator() {
        let error = Grammar::new().juxtaposition("*").unwrap_err();
        assert_eq!(
            error.to_string(),
            "juxtaposition must name a declared infix operator, not `*`"
        );
    }

    #[test]
    fn alias_copies_the_role() -> anyhow::Result<()> {
        let grammar = Grammar::new()
            .infix("-", 1, Assoc::Left)?
            .role("-", Role::Difference)?
            .alias("\u{2212}", "-")?;
        assert_eq!(grammar.role_of("\u{2212}"), Some(Role::Difference));
        Ok(())
    }

    #[test]
    fn roles_need_a_declared_operator_or_a_function_name() -> anyhow::Result<()> {
        let grammar = Grammar::new().role("D", Role::Derivative)?;
        assert_eq!(grammar.role_of("D"), Some(Role::Derivative));
        let error = grammar.role("+", Role::Sum).unwrap_err();
        assert_eq!(
            error.to_string(),
            "cannot give a role to undeclared operator `+`"
        );
        Ok(())
    }

    #[test]
    fn alias_needs_a_declared_operator() {
        let error = Grammar::new().alias("\u{2212}", "-").unwrap_err();
        assert_eq!(
            error.to_string(),
            "cannot alias `\u{2212}` to undeclared `-`"
        );
    }
}
