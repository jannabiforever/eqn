//! Rich output in the Jupyter kernel evcxr.
//!
//! evcxr shows the last expression of a cell by calling its
//! `evcxr_display` method, which writes one block per MIME type to standard
//! output. [`EvcxrDisplay`] is that method for every value that can be
//! written as mathematics, so a cell that ends in an expression shows it
//! typeset, as SymPy does in IPython. Bring the trait into scope in the
//! notebook, `use eqn::core::print::jupyter::EvcxrDisplay;`, and end a cell
//! with the value.
//!
//! The protocol is written here and not taken from `evcxr_runtime`, so the
//! feature adds no dependency.
//!
//! # Why this shape
//!
//! A value offers the viewer two renderings of one tree, plain text and
//! LaTeX, and the viewer picks the richest it can show. The notebook
//! therefore degrades to the text a terminal prints instead of to nothing.
//!
//! # Examples
//!
//! ```
//! use std::fmt;
//!
//! use eqn_core::print::jupyter::MimeBundle;
//! use eqn_core::print::{Math, ToMath};
//!
//! struct Half;
//!
//! impl ToMath for Half {
//!     fn to_math(&self) -> Math {
//!         Math::Ratio(
//!             Box::new(Math::Number("1".to_owned())),
//!             Box::new(Math::Number("2".to_owned())),
//!         )
//!     }
//! }
//!
//! impl fmt::Display for Half {
//!     fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
//!         f.write_str("1/2")
//!     }
//! }
//!
//! let bundle = MimeBundle::of(&Half);
//! assert_eq!(bundle.plain(), "1/2");
//! assert_eq!(bundle.latex(), "$$\\frac{1}{2}$$");
//! ```

use std::{fmt, io};

use super::ToMath;

/// The renderings of one value that a notebook chooses among: plain text
/// and a LaTeX formula in display math.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct MimeBundle {
    plain: String,
    latex: String,
}

impl MimeBundle {
    /// The renderings of `value`: its [`fmt::Display`] text, and its
    /// [`ToMath::latex`] between `$$` delimiters, as `text/latex` expects.
    pub fn of<T: ToMath + fmt::Display + ?Sized>(value: &T) -> Self {
        Self {
            plain: value.to_string(),
            latex: format!("$${}$$", value.latex()),
        }
    }

    /// The `text/plain` content.
    pub fn plain(&self) -> &str {
        &self.plain
    }

    /// The `text/latex` content.
    pub fn latex(&self) -> &str {
        &self.latex
    }

    /// Writes the bundle in the form evcxr reads: one block per MIME type,
    /// each opened by `EVCXR_BEGIN_CONTENT` and closed by
    /// `EVCXR_END_CONTENT`.
    pub fn write_to(&self, out: &mut dyn io::Write) -> io::Result<()> {
        for (mime_type, content) in [("text/plain", &self.plain), ("text/latex", &self.latex)] {
            writeln!(
                out,
                "EVCXR_BEGIN_CONTENT {mime_type}\n{content}\nEVCXR_END_CONTENT"
            )?;
        }
        Ok(())
    }
}

/// A value that evcxr shows as a [`MimeBundle`] when a cell ends in it.
///
/// Every value that is both [`ToMath`] and [`fmt::Display`] has it.
pub trait EvcxrDisplay {
    /// Writes the value's [`MimeBundle`] to standard output, where evcxr
    /// collects it.
    fn evcxr_display(&self);
}

impl<T: ToMath + fmt::Display + ?Sized> EvcxrDisplay for T {
    fn evcxr_display(&self) {
        // NOTE: a closed standard output is not an error evcxr can show, so
        // the write result is dropped.
        let _ = MimeBundle::of(self).write_to(&mut io::stdout().lock());
    }
}
