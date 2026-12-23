use std::fmt;

use eqn_parser::{Ast, Grammar, Role, ToAst};

/// LaTeX, in a configurable style.
pub mod latex;

/// Rich output in the Jupyter kernel evcxr.
#[cfg(feature = "jupyter")]
pub mod jupyter;

/// Unicode text, in a configurable style.
pub mod unicode;

use latex::LatexPrinter;
use unicode::UnicodePrinter;

// ================================================================================
// Precedence
// ================================================================================

/// How tightly a printed expression binds, from loosest to tightest: sums,
/// products, prefix operators, powers, and atoms. An operand is grouped
/// when it binds looser than its position requires.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Precedence {
    /// `a + b`, and anything not known to bind tighter.
    Sum,
    /// `a * b`
    Product,
    /// `-a`
    Prefix,
    /// `a^n`
    Power,
    /// A name, a numeral, a call or a grouped expression.
    Atom,
}

impl Precedence {
    /// The precedence of a leaf printed as `text`. A name, a numeral or
    /// text in braces is an atom and a negated one is a prefix application;
    /// any other text is grouped wherever it is an operand.
    pub fn of_leaf(text: &str) -> Self {
        let is_atom = |s: &str| {
            let is_word = !s.is_empty()
                && s.chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '.');
            is_word || Math::braced(s).is_some()
        };
        if is_atom(text) {
            Self::Atom
        } else if text.strip_prefix('-').is_some_and(is_atom) {
            Self::Prefix
        } else {
            Self::Sum
        }
    }
}

// ================================================================================
// The neutral tree
// ================================================================================

/// A mathematical expression as it is to be written, independent of any
/// notation: the tree every expression type lowers to ([`ToMath`]) and every
/// [`Printer`] writes. A node says what is written, not what it means, so
/// two expressions that print alike lower alike.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Math {
    /// A numeral, or any other leaf given as text.
    Number(String),
    /// A named variable.
    Symbol(String),
    /// `-a`
    Neg(Box<Math>),
    /// `a_1 + ... + a_n`; a negated term reads as subtracted.
    Sum(Vec<Math>),
    /// `a_1 a_2 ... a_n`, in order.
    Product {
        /// The factors. A [`Math::Reciprocal`] or [`Math::Inverse`] after
        /// the first reads as a division.
        factors: Vec<Math>,
        /// Whether the factors commute, so that a printer may regroup them,
        /// for instance under one fraction bar.
        commutative: bool,
    },
    /// `1 / a` in a field.
    Reciprocal(Box<Math>),
    /// `a^{-1}` in a group.
    Inverse(Box<Math>),
    /// The constant `n / d`.
    Ratio(Box<Math>, Box<Math>),
    /// `a^{n}`
    Power(Box<Math>, Box<Math>),
    /// The multiple `n a` of an element of an additive group.
    Multiple(Box<Math>, Box<Math>),
    /// The operands joined by an operation symbol with no standard
    /// notation, `a_1 SYMBOL ... SYMBOL a_n`.
    Operation(String, Vec<Math>),
    /// The named function applied to its arguments, `f(a_1, ..., a_n)`.
    Apply(String, Vec<Math>),
    /// The derivative of the first expression with respect to the second.
    Derivative(Box<Math>, Box<Math>),
    /// An antiderivative of the first expression with respect to the
    /// second.
    Integral(Box<Math>, Box<Math>),
    /// The exterior derivative `d a`.
    Differential(Box<Math>),
    /// The wedge product `a_1 \wedge ... \wedge a_n`.
    Wedge(Vec<Math>),
    /// The equation `a = b`.
    Equation(Box<Math>, Box<Math>),
    /// The join `a_1 \vee ... \vee a_n` of a lattice.
    Join(Vec<Math>),
    /// The meet `a_1 \wedge ... \wedge a_n` of a lattice.
    Meet(Vec<Math>),
    /// The complement `\neg a` in a lattice.
    Complement(Box<Math>),
    /// A matrix, by its rows.
    Matrix(Vec<Vec<Math>>),
}

impl Math {
    /// What the braces of `text` enclose, when it is text in one pair of
    /// braces, as a set is written by its elements.
    pub(crate) fn braced(text: &str) -> Option<&str> {
        let inner = text.strip_prefix('{')?.strip_suffix('}')?;
        let depth = inner.chars().try_fold(0usize, |depth, c| match c {
            '{' => Some(depth + 1),
            '}' => depth.checked_sub(1),
            _ => Some(depth),
        });
        (depth == Some(0)).then_some(inner)
    }

    /// Writes the tree with `printer`, dispatching each node to the
    /// printer method of its kind.
    pub fn write(&self, printer: &dyn Printer, out: &mut dyn fmt::Write) -> fmt::Result {
        let p = printer;
        match self {
            Self::Number(text) => p.number(p, text, out),
            Self::Symbol(name) => p.symbol(p, name, out),
            Self::Neg(inner) => p.neg(p, inner, out),
            Self::Sum(terms) => p.sum(p, terms, out),
            Self::Product {
                factors,
                commutative,
            } => p.product(p, factors, *commutative, out),
            Self::Reciprocal(inner) => p.reciprocal(p, inner, out),
            Self::Inverse(inner) => p.inverse(p, inner, out),
            Self::Ratio(numerator, denominator) => p.ratio(p, numerator, denominator, out),
            Self::Power(base, exponent) => p.power(p, base, exponent, out),
            Self::Multiple(base, multiplier) => p.multiple(p, base, multiplier, out),
            Self::Operation(symbol, operands) => p.operation(p, symbol, operands, out),
            Self::Apply(name, arguments) => p.apply(p, name, arguments, out),
            Self::Derivative(of, with_respect_to) => p.derivative(p, of, with_respect_to, out),
            Self::Integral(of, with_respect_to) => p.integral(p, of, with_respect_to, out),
            Self::Differential(inner) => p.differential(p, inner, out),
            Self::Wedge(factors) => p.wedge(p, factors, out),
            Self::Equation(lhs, rhs) => p.equation(p, lhs, rhs, out),
            Self::Join(operands) => p.join(p, operands, out),
            Self::Meet(operands) => p.meet(p, operands, out),
            Self::Complement(inner) => p.complement(p, inner, out),
            Self::Matrix(rows) => p.matrix(p, rows, out),
        }
    }

    /// The tree as `printer` writes it, as a string.
    pub fn printed(&self, printer: &dyn Printer) -> String {
        let mut out = String::new();
        // NOTE: writing to a `String` cannot fail.
        let _ = self.write(printer, &mut out);
        out
    }
}

// ================================================================================
// Lowering
// ================================================================================

impl Math {
    /// The syntax tree `ast` of `grammar` as mathematics: each operator and
    /// function becomes the node its [`Role`] names, and one without a role
    /// an [`Operation`](Math::Operation) or an [`Apply`](Math::Apply).
    /// Chains of one role flatten into one node, but never through
    /// parentheses, so a printer still shows the grouping the tree has.
    pub fn from_ast(ast: &Ast, grammar: &Grammar) -> Self {
        let commutative = grammar
            .roles()
            .any(|(_, role)| role == Role::Product { commutative: true });
        Lowering {
            grammar,
            commutative,
        }
        .lower(ast, false)
    }
}

/// [`Math::from_ast`] for one grammar.
struct Lowering<'g> {
    grammar: &'g Grammar,
    /// Whether the grammar's product commutes, which decides between
    /// [`Math::Reciprocal`] and [`Math::Inverse`] for a divided factor.
    commutative: bool,
}

impl Lowering<'_> {
    /// `ast`, which is a factor of a product when `in_product` is set.
    fn lower(&self, ast: &Ast, in_product: bool) -> Math {
        let lower = |ast: &Ast| self.lower(ast, false);
        let boxed = |ast: &Ast| Box::new(self.lower(ast, false));
        let role = |name: &str| self.grammar.role_of(name);
        match ast {
            Ast::Number(text) => match text.split_once('/') {
                Some((n, d)) => Math::Ratio(
                    Box::new(Math::Number(n.to_owned())),
                    Box::new(Math::Number(d.to_owned())),
                ),
                None => Math::Number(text.clone()),
            },
            Ast::Ident(name) => Math::Symbol(name.clone()),
            Ast::Group(inner) => self.lower(inner, in_product),
            Ast::Call(name, args) => match (role(name), args.as_slice()) {
                (Some(Role::Quotient), [a]) => Math::Inverse(boxed(a)),
                (Some(Role::Derivative), [of, x]) => Math::Derivative(boxed(of), boxed(x)),
                (Some(Role::Integral), [of, x]) => Math::Integral(boxed(of), boxed(x)),
                (Some(Role::Differential), [a]) => Math::Differential(boxed(a)),
                _ => Math::Apply(name.clone(), args.iter().map(lower).collect()),
            },
            Ast::Prefix(op, inner) => match role(op) {
                Some(Role::Difference) => Math::Neg(boxed(inner)),
                Some(Role::Quotient) => Math::Inverse(boxed(inner)),
                Some(Role::Complement) => Math::Complement(boxed(inner)),
                _ => Math::Apply(op.clone(), vec![lower(inner)]),
            },
            Ast::Postfix(op, inner) => Math::Apply(op.clone(), vec![lower(inner)]),
            Ast::Infix(op, lhs, rhs) => match role(op) {
                Some(Role::Sum | Role::Difference) => Math::Sum(
                    self.chain(ast, |_, role| match role {
                        Some(Role::Sum) => Some(false),
                        Some(Role::Difference) => Some(true),
                        _ => None,
                    })
                    .into_iter()
                    .map(|(negated, term)| match negated {
                        true => Math::Neg(boxed(term)),
                        false => lower(term),
                    })
                    .collect(),
                ),
                Some(Role::Product { .. } | Role::Quotient) => Math::Product {
                    factors: self
                        .chain(ast, |_, role| match role {
                            Some(Role::Product { .. }) => Some(false),
                            Some(Role::Quotient) => Some(true),
                            _ => None,
                        })
                        .into_iter()
                        .map(|(divided, factor)| match divided {
                            true if self.commutative => Math::Reciprocal(boxed(factor)),
                            true => Math::Inverse(boxed(factor)),
                            false => self.lower(factor, true),
                        })
                        .collect(),
                    commutative: self.commutative,
                },
                Some(Role::Power) => {
                    let power = Math::Power(boxed(lhs), boxed(rhs));
                    // NOTE: a negative power on its own is a one-factor
                    // product, so that a printer may write it as a fraction.
                    match power {
                        Math::Power(_, ref exponent)
                            if self.commutative
                                && !in_product
                                && matches!(**exponent, Math::Neg(_)) =>
                        {
                            Math::Product {
                                factors: vec![power],
                                commutative: true,
                            }
                        }
                        power => power,
                    }
                }
                Some(Role::Multiple) => Math::Multiple(boxed(lhs), boxed(rhs)),
                Some(Role::Wedge) => Math::Wedge(
                    self.chain(ast, |_, role| (role == Some(Role::Wedge)).then_some(false))
                        .into_iter()
                        .map(|(_, factor)| lower(factor))
                        .collect(),
                ),
                Some(Role::Equation) => Math::Equation(boxed(lhs), boxed(rhs)),
                Some(kind @ (Role::Join | Role::Meet)) => {
                    let operands = self
                        .chain(ast, |_, role| (role == Some(kind)).then_some(false))
                        .into_iter()
                        .map(|(_, operand)| lower(operand))
                        .collect();
                    match kind {
                        Role::Join => Math::Join(operands),
                        _ => Math::Meet(operands),
                    }
                }
                _ => Math::Operation(
                    op.clone(),
                    self.chain(ast, |other, _| (other == op).then_some(false))
                        .into_iter()
                        .map(|(_, operand)| lower(operand))
                        .collect(),
                ),
            },
        }
    }

    /// The operands of a chain of infix operators, as
    /// [`Ast::operands`] flattens it, by reference: `continues` classifies
    /// each operator by its spelling and role.
    fn chain<'a>(
        &self,
        ast: &'a Ast,
        continues: impl Fn(&str, Option<Role>) -> Option<bool> + Copy,
    ) -> Vec<(bool, &'a Ast)> {
        let mut out = Vec::new();
        self.collect(ast, continues, false, &mut out);
        out
    }

    fn collect<'a>(
        &self,
        ast: &'a Ast,
        continues: impl Fn(&str, Option<Role>) -> Option<bool> + Copy,
        inverted: bool,
        out: &mut Vec<(bool, &'a Ast)>,
    ) {
        match ast {
            Ast::Infix(op, lhs, rhs) => match continues(op, self.grammar.role_of(op)) {
                Some(inverse) => {
                    self.collect(lhs, continues, inverted, out);
                    self.collect(rhs, continues, inverted ^ inverse, out);
                }
                None => out.push((inverted, ast)),
            },
            ast => out.push((inverted, ast)),
        }
    }
}

/// A value that can be written as mathematics: it lowers to a [`Math`] tree,
/// and any [`Printer`] writes that tree. Every [`ToAst`] type is one, through
/// [`Math::from_ast`] and its notation's roles.
pub trait ToMath {
    /// The value as a neutral expression tree.
    fn to_math(&self) -> Math;

    /// The value as `printer` writes it, as a [`fmt::Display`].
    fn printed_with<'p, P: Printer>(&self, printer: &'p P) -> Printed<'p, P> {
        Printed {
            math: self.to_math(),
            printer,
        }
    }

    /// The value as LaTeX in the default style, SymPy's `latex(expr)`:
    /// `expr.latex().to_string()`. For another style, use
    /// [`printed_with`](Self::printed_with) and a configured
    /// [`LatexPrinter`].
    fn latex(&self) -> Printed<'static, LatexPrinter> {
        self.printed_with(&LatexPrinter::DEFAULT)
    }

    /// The value as Unicode text in the default style, SymPy's
    /// `pprint(expr)` on one line: `expr.unicode().to_string()`. For another
    /// style, use [`printed_with`](Self::printed_with) and a configured
    /// [`UnicodePrinter`].
    fn unicode(&self) -> Printed<'static, UnicodePrinter> {
        self.printed_with(&UnicodePrinter::DEFAULT)
    }
}

impl<T: ToAst> ToMath for T {
    fn to_math(&self) -> Math {
        Math::from_ast(&self.to_ast(), &T::notation().unwrap_or_default())
    }
}

/// A lowered value together with the printer that writes it.
pub struct Printed<'p, P> {
    math: Math,
    printer: &'p P,
}

impl<P: Printer> fmt::Display for Printed<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.math.write(self.printer, f)
    }
}

// ================================================================================
// Printers
// ================================================================================

/// A notation for [`Math`] trees: one method per kind of node.
///
/// Every method receives `p`, the printer the whole tree is written with,
/// and writes its children through it ([`Math::write`] or
/// [`operand`](Self::operand)), so a printer that overrides one method
/// still has its override applied at every depth. A method it does not
/// override is answered by [`fallback`](Self::fallback). To change one
/// thing about LaTeX output, wrap a [`LatexPrinter`], return it from
/// `fallback`, and override the one method.
pub trait Printer {
    /// The printer that answers every method this one does not override.
    fn fallback(&self) -> &dyn Printer {
        &LatexPrinter::DEFAULT
    }

    /// How tightly `math` binds as this notation writes it.
    fn precedence(&self, p: &dyn Printer, math: &Math) -> Precedence {
        self.fallback().precedence(p, math)
    }

    /// `math` in a position that needs `needed`: grouped when it binds
    /// looser.
    fn operand(
        &self,
        p: &dyn Printer,
        math: &Math,
        needed: Precedence,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        if p.precedence(p, math) < needed {
            p.group(p, math, out)
        } else {
            math.write(p, out)
        }
    }

    /// `math` in parentheses.
    fn group(&self, p: &dyn Printer, math: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().group(p, math, out)
    }

    /// See [`Math::Number`].
    fn number(&self, p: &dyn Printer, text: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().number(p, text, out)
    }

    /// See [`Math::Symbol`].
    fn symbol(&self, p: &dyn Printer, name: &str, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().symbol(p, name, out)
    }

    /// See [`Math::Neg`].
    fn neg(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().neg(p, inner, out)
    }

    /// See [`Math::Sum`].
    fn sum(&self, p: &dyn Printer, terms: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().sum(p, terms, out)
    }

    /// See [`Math::Product`].
    fn product(
        &self,
        p: &dyn Printer,
        factors: &[Math],
        commutative: bool,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().product(p, factors, commutative, out)
    }

    /// See [`Math::Reciprocal`].
    fn reciprocal(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().reciprocal(p, inner, out)
    }

    /// See [`Math::Inverse`].
    fn inverse(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().inverse(p, inner, out)
    }

    /// See [`Math::Ratio`].
    fn ratio(
        &self,
        p: &dyn Printer,
        numerator: &Math,
        denominator: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().ratio(p, numerator, denominator, out)
    }

    /// See [`Math::Power`].
    fn power(
        &self,
        p: &dyn Printer,
        base: &Math,
        exponent: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().power(p, base, exponent, out)
    }

    /// See [`Math::Multiple`].
    fn multiple(
        &self,
        p: &dyn Printer,
        base: &Math,
        multiplier: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().multiple(p, base, multiplier, out)
    }

    /// See [`Math::Operation`].
    fn operation(
        &self,
        p: &dyn Printer,
        symbol: &str,
        operands: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().operation(p, symbol, operands, out)
    }

    /// See [`Math::Apply`].
    fn apply(
        &self,
        p: &dyn Printer,
        name: &str,
        arguments: &[Math],
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().apply(p, name, arguments, out)
    }

    /// See [`Math::Derivative`].
    fn derivative(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().derivative(p, of, with_respect_to, out)
    }

    /// See [`Math::Integral`].
    fn integral(
        &self,
        p: &dyn Printer,
        of: &Math,
        with_respect_to: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().integral(p, of, with_respect_to, out)
    }

    /// See [`Math::Differential`].
    fn differential(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().differential(p, inner, out)
    }

    /// See [`Math::Wedge`].
    fn wedge(&self, p: &dyn Printer, factors: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().wedge(p, factors, out)
    }

    /// See [`Math::Equation`].
    fn equation(
        &self,
        p: &dyn Printer,
        lhs: &Math,
        rhs: &Math,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        self.fallback().equation(p, lhs, rhs, out)
    }

    /// See [`Math::Join`].
    fn join(&self, p: &dyn Printer, operands: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().join(p, operands, out)
    }

    /// See [`Math::Meet`].
    fn meet(&self, p: &dyn Printer, operands: &[Math], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().meet(p, operands, out)
    }

    /// See [`Math::Complement`].
    fn complement(&self, p: &dyn Printer, inner: &Math, out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().complement(p, inner, out)
    }

    /// See [`Math::Matrix`].
    fn matrix(&self, p: &dyn Printer, rows: &[Vec<Math>], out: &mut dyn fmt::Write) -> fmt::Result {
        self.fallback().matrix(p, rows, out)
    }
}

#[cfg(test)]
mod tests;
