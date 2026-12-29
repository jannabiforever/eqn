//! Native timings of the cases the Node benchmark runs through WebAssembly:
//! `cargo run --release -p eqn-wasm --example bench -- cases.json`.

use std::time::Instant;

use eqn_wasm::{Integers, Rationals};

fn main() {
    let path = std::env::args().nth(1).expect("path of cases.json");
    let text = std::fs::read_to_string(path).unwrap();
    let cases = reader::Case::all(&text);
    for case in cases {
        let mut best = f64::MAX;
        for _ in 0..5 {
            let start = Instant::now();
            case.run();
            best = best.min(start.elapsed().as_secs_f64());
        }
        println!("{} {:.6}", case.name, best * 1e3);
    }
}

mod reader {
    use super::{Integers, Rationals};

    pub struct Case {
        pub name: String,
        op: String,
        ring: String,
        a: String,
        b: String,
    }

    impl Case {
        pub fn run(&self) {
            macro_rules! on {
                ($s:ident) => {{
                    let a = || $s::poly(&self.a).ok().unwrap();
                    let b = || $s::poly(&self.b).ok().unwrap();
                    match self.op.as_str() {
                        "factor" => drop(a().factor()),
                        "expand" => drop(a().expand()),
                        "gcd" => drop(a().gcd(&b())),
                        "mul" => drop(a().mul(&b())),
                        "solve" => drop($s::solve(&self.a, &self.b).ok().unwrap()),
                        other => panic!("{other}"),
                    }
                }};
            }
            match self.ring.as_str() {
                "Z" => on!(Integers),
                _ => on!(Rationals),
            }
        }
    }

    impl Case {
        /// The cases of the flat JSON `gen.py` writes: an array of objects of
        /// strings.
        pub fn all(text: &str) -> Vec<Case> {
            let mut cases = Vec::new();
            let mut rest = text;
            while let Some(start) = rest.find('{') {
                let end = rest[start..].find('}').unwrap() + start;
                let body = &rest[start + 1..end];
                let mut fields = std::collections::HashMap::new();
                let mut chars = body.chars().peekable();
                let mut strings = Vec::new();
                while let Some(c) = chars.next() {
                    if c == '"' {
                        let mut s = String::new();
                        while let Some(c) = chars.next() {
                            match c {
                                '\\' => s.push(chars.next().unwrap()),
                                '"' => break,
                                c => s.push(c),
                            }
                        }
                        strings.push(s);
                    }
                }
                for pair in strings.chunks(2) {
                    fields.insert(pair[0].clone(), pair[1].clone());
                }
                cases.push(Case {
                    name: fields["name"].clone(),
                    op: fields["op"].clone(),
                    ring: fields["ring"].clone(),
                    a: fields["a"].clone(),
                    b: fields.get("b").cloned().unwrap_or_default(),
                });
                rest = &rest[end + 1..];
            }
            cases
        }
    }
}
