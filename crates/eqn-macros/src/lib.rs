//! Derive macros for `eqn-core` traits. Generated code names traits via
//! `::eqn_core::...`, so `eqn_core` re-exports these instead of the other
//! way around.

use proc_macro::TokenStream;
use quote::quote;
use syn::parse::Parse;
use syn::punctuated::Punctuated;
use syn::{
    DeriveInput, Expr, Path, Token, Type, WhereClause, WherePredicate, parse_macro_input,
    parse_quote,
};

/// Emits `impl <trait> for <ty> {}` for a marker trait, preserving generics.
fn marker_impl(input: TokenStream, trait_path: Path) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();
    quote! {
        impl #impl_generics #trait_path for #name #ty_generics #where_clause {}
    }
    .into()
}

/// Declares the operator associative. Requires a `BinaryOperator` impl.
#[proc_macro_derive(Associative)]
pub fn derive_associative(input: TokenStream) -> TokenStream {
    marker_impl(input, parse_quote!(::eqn_core::op::Associative))
}

/// Declares the operator commutative. Requires a `BinaryOperator` impl.
#[proc_macro_derive(Commutative)]
pub fn derive_commutative(input: TokenStream) -> TokenStream {
    marker_impl(input, parse_quote!(::eqn_core::op::Commutative))
}

/// Declares the type a set. Requires `Clone + Eq + Debug`.
#[proc_macro_derive(Set)]
pub fn derive_set(input: TokenStream) -> TokenStream {
    marker_impl(input, parse_quote!(::eqn_core::set::Set))
}

/// ```ignore
/// #[derive(BinaryOperator)]
/// #[operator(domain = i64, symbol = "+", apply = Add::add, identity = 0, inverse = |a| -a, inverse_symbol = "-")]
/// struct Add;
/// ```
/// `identity` and `inverse` are optional and add `Identity` / `Inverse` impls;
/// `inverse` needs `inverse_symbol`.
///
/// The bare flags `associative` and `commutative` add the `Associative` and
/// `Commutative` markers. A law that holds only under a hypothesis lists the
/// hypothesis as where-predicates, which join the type's own where clause:
///
/// ```ignore
/// #[derive(BinaryOperator)]
/// #[operator(domain = ..., symbol = "*", apply = ..., associative, commutative(I::Ring: CommutativeRing))]
/// struct QuotientMul<I: Ideal>(PhantomData<I>);
/// ```
#[proc_macro_derive(BinaryOperator, attributes(operator))]
pub fn derive_binary_operator(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let op = match Operator::parse(&input) {
        Ok(op) => op,
        Err(e) => return e.to_compile_error().into(),
    };
    let name = &input.ident;
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();
    let Operator {
        domain,
        symbol,
        apply,
        identity,
        inverse,
        associative,
        commutative,
    } = op;
    let elem = quote!(#domain);

    let law = |predicates: Option<Punctuated<WherePredicate, Token![,]>>, trait_path: Path| {
        predicates.map(|predicates| {
            let mut where_clause = where_clause.cloned().unwrap_or_else(|| WhereClause {
                where_token: Default::default(),
                predicates: Punctuated::new(),
            });
            where_clause.predicates.extend(predicates);
            quote! {
                impl #impl_generics #trait_path for #name #ty_generics #where_clause {}
            }
        })
    };
    let associative = law(associative, parse_quote!(::eqn_core::op::Associative));
    let commutative = law(commutative, parse_quote!(::eqn_core::op::Commutative));

    let identity = identity.map(|id| {
        quote! {
            impl #impl_generics ::eqn_core::op::Identity for #name #ty_generics #where_clause {
                fn identity() -> #elem {
                    #id
                }
            }
        }
    });
    let inverse = inverse.map(|(inv, sym)| {
        quote! {
            impl #impl_generics ::eqn_core::op::Inverse for #name #ty_generics #where_clause {
                const INVERSE_SYMBOL: &'static str = #sym;
                fn inverse(a: #elem) -> #elem {
                    let f: fn(#elem) -> #elem = #inv;
                    f(a)
                }
            }
        }
    });
    quote! {
        impl #impl_generics ::eqn_core::op::BinaryOperator for #name #ty_generics #where_clause {
            type Domain = #domain;
            const SYMBOL: &'static str = #symbol;
            fn apply(a: #elem, b: #elem) -> #elem {
                let f: fn(#elem, #elem) -> #elem = #apply;
                f(a, b)
            }
        }
        #identity
        #inverse
        #associative
        #commutative
    }
    .into()
}

struct Operator {
    domain: Type,
    symbol: Expr,
    apply: Expr,
    identity: Option<Expr>,
    inverse: Option<(Expr, Expr)>,
    /// `Some` when the law is declared, holding its hypotheses (often none).
    associative: Option<Punctuated<WherePredicate, Token![,]>>,
    commutative: Option<Punctuated<WherePredicate, Token![,]>>,
}

impl Operator {
    fn parse(input: &DeriveInput) -> syn::Result<Self> {
        let attr = input
            .attrs
            .iter()
            .find(|a| a.path().is_ident("operator"))
            .ok_or_else(|| {
                syn::Error::new_spanned(
                    &input.ident,
                    "missing `#[operator(domain = D, symbol = \"+\", apply = ...)]`",
                )
            })?;
        let mut domain: Option<Type> = None;
        let mut fields: [Option<Expr>; 5] = Default::default();
        let mut laws: [Option<Punctuated<WherePredicate, Token![,]>>; 2] = Default::default();
        const KEYS: [&str; 5] = ["symbol", "apply", "identity", "inverse", "inverse_symbol"];
        const LAWS: [&str; 2] = ["associative", "commutative"];
        attr.parse_nested_meta(|meta| {
            if let Some(i) = LAWS.iter().position(|key| meta.path.is_ident(key)) {
                laws[i] = Some(if meta.input.peek(syn::token::Paren) {
                    let content;
                    syn::parenthesized!(content in meta.input);
                    content.parse_terminated(WherePredicate::parse, Token![,])?
                } else {
                    Punctuated::new()
                });
                return Ok(());
            }
            let value = meta.value()?;
            if meta.path.is_ident("domain") {
                domain = Some(value.parse()?);
                return Ok(());
            }
            match KEYS.iter().position(|key| meta.path.is_ident(key)) {
                Some(i) => fields[i] = Some(value.parse()?),
                None => {
                    return Err(meta.error(format!(
                        "expected `domain`, one of {KEYS:?}, or one of {LAWS:?}"
                    )));
                }
            }
            Ok(())
        })?;
        let [symbol, apply, identity, inverse, inverse_symbol] = fields;
        let [associative, commutative] = laws;
        let missing = |what: &str| syn::Error::new_spanned(attr, format!("missing `{what}`"));
        let domain = domain.ok_or_else(|| missing("domain = D"))?;
        let inverse = match (inverse, inverse_symbol) {
            (None, None) => None,
            (Some(inv), Some(sym)) => Some((inv, sym)),
            (Some(_), None) => return Err(missing("inverse_symbol = \"-\"")),
            (None, Some(_)) => return Err(missing("inverse = |a| ...")),
        };
        Ok(Self {
            domain,
            symbol: symbol.ok_or_else(|| missing("symbol = \"+\""))?,
            apply: apply.ok_or_else(|| missing("apply = |a, b| ..."))?,
            identity,
            inverse,
            associative,
            commutative,
        })
    }
}
