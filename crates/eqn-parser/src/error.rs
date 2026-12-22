use std::fmt;

/// A lexing, parsing or lowering failure.
///
/// # Mental model
///
/// A message, and a byte offset when there is one to give. Failures of the
/// grammar know where in the text they happened; failures of a lowering do
/// not, because the [`Ast`](crate::Ast) carries no spans.
///
/// # Examples
///
/// ```
/// use eqn_parser::{Assoc, Grammar, ParseError};
///
/// let grammar = Grammar::new().infix("+", 1, Assoc::Left)?;
///
/// // The grammar points at the byte that broke the parse.
/// let error = grammar.parse("x + (y").unwrap_err();
/// assert_eq!(error.offset(), Some(6));
/// assert_eq!(
///     error.to_string(),
///     "expected `)`, found end of input (at byte 6)"
/// );
///
/// // A lowering has no position to report.
/// let error = ParseError::new("no node for `y`");
/// assert_eq!(error.offset(), None);
/// assert_eq!(error.message(), "no node for `y`");
/// # Ok::<(), anyhow::Error>(())
/// ```
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub struct ParseError {
    message: String,
    /// Byte offset into the source, when known. Lowering errors have none:
    /// the [`Ast`](crate::Ast) carries no spans.
    offset: Option<usize>,
}

impl ParseError {
    /// A failure with no known position in the source.
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            offset: None,
        }
    }

    /// A failure at byte `offset` of the source.
    pub fn at(offset: usize, message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            offset: Some(offset),
        }
    }

    /// What went wrong, without the position.
    pub fn message(&self) -> &str {
        &self.message
    }

    /// The byte offset into the source, when known.
    pub fn offset(&self) -> Option<usize> {
        self.offset
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.offset {
            Some(offset) => write!(f, "{} (at byte {offset})", self.message),
            None => f.write_str(&self.message),
        }
    }
}
