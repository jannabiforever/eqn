//! Word equations with one unknown in a free monoid: equations between
//! two words over letters and an unknown word `X`, such as `aXbX = Xc`.
//!
//! After common prefixes and suffixes cancel, one side begins with a
//! block of letters `A_0` and the other with `X`, so `X` is a prefix of
//! `A_0 X` and hence of `A_0^\omega`: a solution is determined by its
//! length. When the two sides hold different numbers of `X`, the lengths
//! of the sides fix that length. Otherwise, with `p` the primitive root
//! of `A_0` and `N` the number of letters in the equation, whether the
//! prefix of length `L \ge 2 N + |p|` solves the equation depends only
//! on `L` modulo `|p|`, so finitely many tests describe every solution.

use std::fmt;
use std::str::FromStr;

/// One position of a side of a word equation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Term {
    Letter(char),
    Unknown,
}

/// The equation `lhs = rhs` between two words of a free monoid, written
/// as strings; which letter stands for the unknown word is chosen when
/// the equation is solved, and every other letter is a generator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WordEquation {
    /// The left-hand side.
    pub lhs: String,
    /// The right-hand side.
    pub rhs: String,
}

/// The words `period^k tail` for `k \ge from`, with `tail` a proper
/// prefix of the primitive word `period`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PeriodicWords {
    /// The primitive word that repeats.
    pub period: String,
    /// The proper prefix of the period that ends each word.
    pub tail: String,
    /// The least number of repetitions.
    pub from: usize,
}

impl PeriodicWords {
    /// The word `period^k tail`.
    pub fn word(&self, k: usize) -> String {
        self.period.repeat(k) + &self.tail
    }

    /// Whether `word` is `period^k tail` for some `k \ge from`.
    pub fn contains(&self, word: &str) -> bool {
        let Some(powers) = word.strip_suffix(self.tail.as_str()) else {
            return false;
        };
        let k = powers.len() / self.period.len();
        k >= self.from && powers == self.period.repeat(k)
    }
}

/// `(ab)^k a for k >= 2`: the period in parentheses unless it is one
/// letter, then the tail unless it is empty.
impl fmt::Display for PeriodicWords {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.period.chars().count() {
            1 => write!(f, "{}^k", self.period)?,
            _ => write!(f, "({})^k", self.period)?,
        }
        if !self.tail.is_empty() {
            write!(f, " {}", self.tail)?;
        }
        write!(f, " for k >= {}", self.from)
    }
}

/// The set of words that solve a [`WordEquation`], described exactly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WordSolutionSet {
    /// Every word.
    All,
    /// The listed words and the words of the listed families, and
    /// nothing else. No word is described twice.
    Described {
        /// The solutions outside the families, shortest first.
        words: Vec<String>,
        /// The infinite families of solutions.
        families: Vec<PeriodicWords>,
    },
}

/// `all`, or the words and then the families in braces:
/// `{ab, (ab)^k a for k >= 2}`, with the empty word written `""` and the
/// empty set `{}`.
impl fmt::Display for WordSolutionSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self::Described { words, families } = self else {
            return f.write_str("all");
        };
        let word = |w: &String| match w.is_empty() {
            true => "\"\"".to_owned(),
            false => w.clone(),
        };
        let members: Vec<_> = words
            .iter()
            .map(word)
            .chain(families.iter().map(PeriodicWords::to_string))
            .collect();
        write!(f, "{{{}}}", members.join(", "))
    }
}

impl WordSolutionSet {
    /// The set of the listed words.
    fn finite(words: Vec<String>) -> Self {
        Self::Described {
            words,
            families: Vec::new(),
        }
    }

    /// Whether `word` is in the set.
    pub fn contains(&self, word: &str) -> bool {
        match self {
            Self::All => true,
            Self::Described { words, families } => {
                words.iter().any(|w| w == word) || families.iter().any(|f| f.contains(word))
            }
        }
    }
}

impl WordEquation {
    /// The equation `lhs = rhs`.
    pub fn new(lhs: impl Into<String>, rhs: impl Into<String>) -> Self {
        Self {
            lhs: lhs.into(),
            rhs: rhs.into(),
        }
    }

    /// Whether the word `value` for the letter `unknown` makes the two
    /// sides equal.
    pub fn holds(&self, unknown: char, value: &str) -> bool {
        let at = |side: &str| side.replace(unknown, value);
        at(&self.lhs) == at(&self.rhs)
    }

    fn terms(side: &str, unknown: char) -> Vec<Term> {
        side.chars()
            .map(|c| match c == unknown {
                true => Term::Unknown,
                false => Term::Letter(c),
            })
            .collect()
    }

    /// The side with the word `value` in place of the unknown.
    fn evaluated(side: &[Term], value: &[char]) -> Vec<char> {
        side.iter()
            .flat_map(|term| match term {
                Term::Letter(c) => std::slice::from_ref(c),
                Term::Unknown => value,
            })
            .copied()
            .collect()
    }

    /// The length of the shortest word whose power `block` is.
    fn primitive_period(block: &[char]) -> usize {
        (1..=block.len())
            .find(|d| {
                block.len().is_multiple_of(*d)
                    && block.iter().zip(&block[*d..]).all(|(a, b)| a == b)
            })
            .expect("a block is a power of itself")
    }

    /// The words for the letter `unknown` that satisfy the equation.
    pub fn solve_for(&self, unknown: char) -> WordSolutionSet {
        let (lhs, rhs) = (
            Self::terms(&self.lhs, unknown),
            Self::terms(&self.rhs, unknown),
        );
        let prefix = lhs.iter().zip(&rhs).take_while(|(a, b)| a == b).count();
        let (lhs, rhs) = (&lhs[prefix..], &rhs[prefix..]);
        let suffix = lhs
            .iter()
            .rev()
            .zip(rhs.iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        let (lhs, rhs) = (&lhs[..lhs.len() - suffix], &rhs[..rhs.len() - suffix]);

        // NOTE: `constant` begins with a letter and `variable` with the
        // unknown, unless the equation is settled without that.
        let (constant, variable) = match (lhs.first(), rhs.first()) {
            (None, None) => return WordSolutionSet::All,
            (None, Some(_)) | (Some(_), None) => {
                // NOTE: a word made of unknowns alone is empty exactly
                // when the unknown is.
                let only_unknowns = lhs.iter().chain(rhs).all(|term| *term == Term::Unknown);
                return WordSolutionSet::finite(match only_unknowns {
                    true => vec![String::new()],
                    false => Vec::new(),
                });
            }
            (Some(Term::Letter(_)), Some(Term::Letter(_))) => {
                return WordSolutionSet::finite(Vec::new());
            }
            (Some(Term::Letter(_)), Some(Term::Unknown)) => (lhs, rhs),
            (Some(Term::Unknown), Some(Term::Letter(_))) => (rhs, lhs),
            (Some(Term::Unknown), Some(Term::Unknown)) => {
                unreachable!("common prefixes are cancelled")
            }
        };

        let block: Vec<char> = constant
            .iter()
            .map_while(|term| match term {
                Term::Letter(c) => Some(*c),
                Term::Unknown => None,
            })
            .collect();
        let period = Self::primitive_period(&block);
        let candidate =
            |length: usize| -> Vec<char> { block.iter().cycle().take(length).copied().collect() };
        let solves = |length: usize| {
            let value = candidate(length);
            Self::evaluated(constant, &value) == Self::evaluated(variable, &value)
        };
        let word = |length: usize| candidate(length).into_iter().collect::<String>();

        let unknowns = |side: &[Term]| side.iter().filter(|t| **t == Term::Unknown).count();
        let (in_constant, in_variable) = (unknowns(constant), unknowns(variable));
        let (letters_constant, letters_variable) =
            (constant.len() - in_constant, variable.len() - in_variable);

        if in_constant != in_variable {
            // NOTE: the two sides have equal lengths, which fixes the
            // length of the unknown.
            let (more, fewer) = (in_constant.max(in_variable), in_constant.min(in_variable));
            let (short, long) = match in_constant > in_variable {
                true => (letters_constant, letters_variable),
                false => (letters_variable, letters_constant),
            };
            let length = long
                .checked_sub(short)
                .filter(|gap| gap.is_multiple_of(more - fewer))
                .map(|gap| gap / (more - fewer));
            return WordSolutionSet::finite(
                length
                    .filter(|length| solves(*length))
                    .map(word)
                    .into_iter()
                    .collect(),
            );
        }
        if letters_constant != letters_variable {
            return WordSolutionSet::finite(Vec::new());
        }

        // NOTE: from `threshold` on, whether a length solves the equation
        // depends on its residue modulo `period` alone.
        let threshold = 2 * (letters_constant + letters_variable) + period;
        let mut short: Vec<usize> = (0..threshold).filter(|length| solves(*length)).collect();
        let families = (threshold..threshold + period)
            .filter(|length| solves(*length))
            .map(|length| {
                let residue = length % period;
                // NOTE: the family reaches down through the shorter
                // solutions of its residue for as long as they solve.
                let mut from = length / period;
                while from > 0 && short.contains(&((from - 1) * period + residue)) {
                    from -= 1;
                    short.retain(|other| *other != from * period + residue);
                }
                PeriodicWords {
                    period: word(period),
                    tail: word(residue),
                    from,
                }
            })
            .collect();
        WordSolutionSet::Described {
            words: short.into_iter().map(word).collect(),
            families,
        }
    }
}

/// `lhs = rhs`.
impl fmt::Display for WordEquation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} = {}", self.lhs, self.rhs)
    }
}

/// `lhs = rhs`, each side a string of letters without spaces; an empty
/// side is the empty word.
impl FromStr for WordEquation {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let sides: Vec<&str> = s.split('=').map(str::trim).collect();
        let [lhs, rhs] = sides.as_slice() else {
            anyhow::bail!("a word equation needs exactly one `=` between its two sides");
        };
        if let Some(space) = lhs.chars().chain(rhs.chars()).find(|c| c.is_whitespace()) {
            anyhow::bail!("a word has no space in it, but found {space:?}");
        }
        Ok(Self::new(*lhs, *rhs))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn solve(src: &str) -> WordSolutionSet {
        src.parse::<WordEquation>().unwrap().solve_for('X')
    }

    #[test]
    fn solution_sets_of_word_equations_print_in_braces() {
        for (src, printed) in [
            ("aX = Xa", "{a^k for k >= 0}"),
            ("abX = Xba", "{(ab)^k a for k >= 0}"),
            ("X = X", "all"),
            ("aX = bX", "{}"),
            ("X = ", "{\"\"}"),
        ] {
            assert_eq!(solve(src).to_string(), printed, "{src}");
        }
        let mixed = WordSolutionSet::Described {
            words: vec![String::new(), "ab".to_owned()],
            families: vec![PeriodicWords {
                period: "ab".to_owned(),
                tail: "a".to_owned(),
                from: 2,
            }],
        };
        assert_eq!(mixed.to_string(), "{\"\", ab, (ab)^k a for k >= 2}");
    }

    /// Every word over `alphabet` of length at most `max`.
    fn words(alphabet: &[char], max: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut last = all.clone();
        for _ in 0..max {
            last = last
                .iter()
                .flat_map(|w| {
                    alphabet.iter().map(move |c| {
                        let mut w = w.clone();
                        w.push(*c);
                        w
                    })
                })
                .collect();
            all.extend(last.iter().cloned());
        }
        all
    }

    /// Compares the described set with brute force over short words, and
    /// tests the members of its families far beyond them.
    fn the_set_is_the_solution_set(equation: &WordEquation) {
        let solutions = equation.solve_for('X');
        for word in words(&['a', 'b'], 7) {
            assert_eq!(
                solutions.contains(&word),
                equation.holds('X', &word),
                "{equation} at {word:?}"
            );
        }
        let WordSolutionSet::Described { words, families } = &solutions else {
            return;
        };
        for word in words {
            assert!(equation.holds('X', word), "{equation} at {word:?}");
            assert!(!families.iter().any(|f| f.contains(word)), "{equation}");
        }
        for family in families {
            assert!(family.tail.len() < family.period.len());
            for k in family.from..family.from + 12 {
                let word = family.word(k);
                assert!(family.contains(&word));
                assert!(equation.holds('X', &word), "{equation} at {word:?}");
            }
        }
    }

    #[test]
    fn the_described_set_is_the_solution_set_of_every_short_equation() {
        let sides = words(&['a', 'b', 'X'], 4);
        for lhs in &sides {
            for rhs in &sides {
                the_set_is_the_solution_set(&WordEquation::new(lhs, rhs));
            }
        }
    }

    #[test]
    fn the_described_set_is_the_solution_set_of_longer_equations() {
        for src in [
            "aXbX = Xc",
            "abXba = Xbaab",
            "abaXabX = XabaabX",
            "XabXba = abXXab",
            "aabXaXb = XaabXab",
            "abababX = Xababab",
            "XbXaXb = bXaXbX",
            "aXXb = XabX",
            "baXabXX = XXbaXab",
        ] {
            the_set_is_the_solution_set(&src.parse().unwrap());
        }
    }

    #[test]
    fn the_words_that_commute_with_a_word_are_the_powers_of_its_root() {
        assert_eq!(
            solve("ababX = Xabab"),
            WordSolutionSet::Described {
                words: Vec::new(),
                families: vec![PeriodicWords {
                    period: "ab".into(),
                    tail: String::new(),
                    from: 0,
                }],
            }
        );
    }

    #[test]
    fn a_conjugating_word_ends_with_the_overlap() {
        assert_eq!(
            solve("abX = Xba"),
            WordSolutionSet::Described {
                words: Vec::new(),
                families: vec![PeriodicWords {
                    period: "ab".into(),
                    tail: "a".into(),
                    from: 0,
                }],
            }
        );
        assert_eq!(solve("aX = Xb"), WordSolutionSet::finite(Vec::new()));
    }

    #[test]
    fn sides_with_different_numbers_of_the_unknown_have_at_most_one_solution() {
        assert_eq!(
            solve("XaX = aXa"),
            WordSolutionSet::finite(vec!["a".into()])
        );
        assert_eq!(
            solve("XX = abab"),
            WordSolutionSet::finite(vec!["ab".into()])
        );
        assert_eq!(solve("XX = aba"), WordSolutionSet::finite(Vec::new()));
        assert_eq!(solve("XX = "), WordSolutionSet::finite(vec![String::new()]));
    }

    #[test]
    fn an_identity_holds_for_every_word() {
        assert_eq!(solve("aXb = aXb"), WordSolutionSet::All);
        assert!(solve("X = X").contains("anything"));
    }

    #[test]
    fn the_unknown_is_any_letter_and_the_others_are_generators() {
        let equation: WordEquation = "Xa = aX".parse().unwrap();

        assert!(equation.solve_for('X').contains("aaa"));
        assert_eq!(
            equation.solve_for('a'),
            WordSolutionSet::Described {
                words: Vec::new(),
                families: vec![PeriodicWords {
                    period: "X".into(),
                    tail: String::new(),
                    from: 0,
                }],
            }
        );
    }

    #[test]
    fn an_equation_has_one_equals_sign_and_no_spaces_in_its_words() {
        assert!("ab".parse::<WordEquation>().is_err());
        assert!("a = b = c".parse::<WordEquation>().is_err());
        assert!("a b = X".parse::<WordEquation>().is_err());
        assert_eq!(
            "aX = Xa".parse::<WordEquation>().unwrap().to_string(),
            "aX = Xa"
        );
    }
}
