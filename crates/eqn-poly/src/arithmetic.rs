//! Arithmetic notation: an element of a field written as constants
//! combined by the four operations and integer powers.

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingElem;
use eqn_parser::{Ast, ParseError};

/// A field whose elements are read from arithmetic notation. The field
/// says what its constants are; sums, differences, products, quotients
/// and integer powers of them are then read by the field operations.
pub(crate) trait Arithmetic: Field {
    /// The element that `ast` stands for, when it is a literal, a name
    /// or a function of arguments.
    fn constant(ast: Ast) -> Result<RingElem<Self>, ParseError>;

    /// The one argument of the function `name`.
    fn sole_argument(name: &str, arguments: Vec<Ast>) -> Result<Ast, ParseError> {
        <[Ast; 1]>::try_from(arguments)
            .map(|[argument]| argument)
            .map_err(|_| ParseError::new(format!("`{name}` takes one argument")))
    }

    /// `a / b`, which no element is when `b` is zero.
    fn quotient(a: RingElem<Self>, b: RingElem<Self>) -> Result<RingElem<Self>, ParseError> {
        match b == Self::zero() {
            true => Err(ParseError::new("division by zero")),
            false => Ok(Self::multiply(a, Self::invert(b))),
        }
    }

    /// `base^{exponent}`, by repeated squaring.
    fn power(base: RingElem<Self>, exponent: usize) -> RingElem<Self> {
        let mut power = Self::one();
        let mut square = base;
        let mut left = exponent;
        while left > 0 {
            if left & 1 == 1 {
                power = Self::multiply(power, square.clone());
            }
            left >>= 1;
            if left > 0 {
                square = Self::multiply(square.clone(), square);
            }
        }
        power
    }

    /// The element that the expression `ast` evaluates to.
    fn value(ast: Ast) -> Result<RingElem<Self>, ParseError> {
        match ast {
            Ast::Group(inner) => Self::value(*inner),
            Ast::Prefix(op, inner) if op == Self::SUB_SYMBOL => {
                Self::value(*inner).map(Self::negate)
            }
            Ast::Infix(op, base, exponent) if op == "^" => {
                let exponent = exponent.integer(Self::SUB_SYMBOL).ok_or_else(|| {
                    ParseError::new(format!(
                        "exponent must be an integer literal, found `{exponent}`"
                    ))
                })?;
                let base = match exponent < 0 {
                    true => Self::quotient(Self::one(), Self::value(*base)?)?,
                    false => Self::value(*base)?,
                };
                Ok(Self::power(base, exponent.unsigned_abs()))
            }
            Ast::Infix(op, lhs, rhs) => {
                let (lhs, rhs) = (Self::value(*lhs)?, Self::value(*rhs)?);
                match op {
                    op if op == Self::ADD_SYMBOL => Ok(Self::add(lhs, rhs)),
                    op if op == Self::SUB_SYMBOL => Ok(Self::add(lhs, Self::negate(rhs))),
                    op if op == Self::MUL_SYMBOL => Ok(Self::multiply(lhs, rhs)),
                    op if op == Self::DIV_SYMBOL => Self::quotient(lhs, rhs),
                    op => Err(ParseError::new(format!(
                        "arithmetic has no `{op}` operator"
                    ))),
                }
            }
            Ast::Prefix(op, _) | Ast::Postfix(op, _) => Err(ParseError::new(format!(
                "arithmetic has no `{op}` operator"
            ))),
            constant => Self::constant(constant),
        }
    }
}
