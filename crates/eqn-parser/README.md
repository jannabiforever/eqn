# eqn-parser

The text syntax of [eqn](https://github.com/jannabiforever/eqn): a Pratt
parser whose operators are not built in but declared, as a table, by each
expression type that uses it.

Parsing has two stages. A `Grammar` reads text into an untyped `Ast`; a
`FromAst` impl lowers the `Ast` into a typed expression and rejects what
that type has no node for. The machinery is written once, and each
expression type keeps full control of its own syntax: `+` is an operator
only where a grammar says so.

Most users never name this crate. They call `str::parse` on an expression
type from `eqn-algebra` or `eqn-poly`, which implements `FromAst` through
this crate.

## Status

Pre-1.0: any release may change the public API. The crate compiles on
stable Rust.

## Install

```toml
[dependencies]
eqn-parser = { git = "https://github.com/jannabiforever/eqn" }
```

## A quick look

A grammar declares each operator with its fixity, precedence and
associativity; juxtaposition can stand for one of them, so `2 x` reads as a
product.

```rust
use eqn_parser::{Assoc, Ast, Grammar};

let grammar = Grammar::new()
    .infix("+", 1, Assoc::Left).unwrap()
    .infix("*", 2, Assoc::Left).unwrap()
    .juxtaposition("*").unwrap();

let number = |text: &str| Box::new(Ast::Number(text.into()));
let ident = |name: &str| Box::new(Ast::Ident(name.into()));

assert_eq!(
    grammar.parse("2 x + y").unwrap(),
    Ast::Infix(
        "+".into(),
        Box::new(Ast::Infix("*".into(), number("2"), ident("x"))),
        ident("y"),
    )
);
```

An operator is any text that cannot be mistaken for an identifier or a
number, so a LaTeX name is declared like `+`; an operator the grammar does
not declare is a parse error.

```rust
use eqn_parser::{Assoc, Grammar};

let grammar = Grammar::new().infix(r"\oplus", 1, Assoc::Left).unwrap();

assert!(grammar.parse(r"a \oplus b").is_ok());
assert!(grammar.parse("a + b").is_err());
```

`FromAst` pairs a grammar with a lowering, and `FromAst::parse` runs both
stages. This lowering reads integer arithmetic and has no node for a
symbol, so it rejects one.

```rust
use eqn_parser::{Assoc, Ast, FromAst, Grammar, ParseError};

struct Value(i64);

impl FromAst for Value {
    fn grammar() -> anyhow::Result<Grammar> {
        Grammar::new().infix("+", 1, Assoc::Left)?.infix("*", 2, Assoc::Left)
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        let value = match ast {
            Ast::Number(text) => text.parse().map_err(|_| ParseError::new("not an integer"))?,
            Ast::Group(inner) => Self::from_ast(*inner)?.0,
            Ast::Infix(op, a, b) => {
                let (a, b) = (Self::from_ast(*a)?.0, Self::from_ast(*b)?.0);
                if op == "+" { a + b } else { a * b }
            }
            _ => return Err(ParseError::new("only integers, sums and products")),
        };
        Ok(Value(value))
    }
}

assert_eq!(Value::parse("2 * (3 + 4)").unwrap().0, 14);
assert!(Value::parse("x + 1").is_err());
```

## Where to go next

- **API docs**: `cargo doc -p eqn-parser --open`; the crate docs give the
  full syntax: literals, identifiers, calls, and how parentheses survive
  into the tree.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
