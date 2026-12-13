# Thirteen posts and their Hacker News threads

Collected on 2026-12-13 through the HN Algolia search API (stories by
points, queried for Rust, types, launches, algebra and named classics),
then each post and its HN thread read. Points and comment counts are from
Algolia on that day. Comment notes cover the visible part of each thread
(HN pages were read up to about 100k characters, so very long threads are
partial). Lessons are about structure and reception, not wording.

## Design essays

### Parse, Don't Validate (Alexis King, 2019)

- Post: https://lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/
- HN: https://news.ycombinator.com/item?id=21476261 (642 points, 230
  comments; resubmitted four more times since, each 250 to 400 points)
- Shape: about 4,000 words. Opens with a personal admission of failing to
  explain type-driven design, thesis in bold in the second paragraph.
  Sections: the realm of possibility, turning partial functions total,
  the power of parsing, the danger of validation, in practice, recap and
  related reading. A dozen code blocks, most one to three lines, each led
  by a sentence ("Consider the following Haskell type signature:") and
  followed by what changed. Hedges ("I believe") only on contested points;
  closes by saying the refactoring is not always easy and the principles
  are ideals.
- Praised: it taught people ("I learned a lot from this article and hope
  to revisit it"); the slogan stuck ("Encode invariants in your data,
  don't enforce invariants on your data").
- Criticized: the top comment called it "Typed Hungarian notation", i.e.
  an old idea under a new name; others argued over the definitions
  (whether a parser must be partial). The author conceded "a reasonable
  point" in the thread.
- Lesson: a slogan title that is the thesis, tiny examples, and a recap
  with related reading. Name the prior art yourself.

### What Color Is Your Function? (Bob Nystrom, 2015)

- Post: https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/
- HN: https://news.ycombinator.com/item?id=8984648 (410 points, 146
  comments; resubmitted many times)
- Shape: 3,500 to 4,000 words. An invented language with red and blue
  functions and five rules; the real subject (async) is revealed about 40%
  in. Wry, profane, addresses the reader. Concedes his own language (Dart)
  has the problem. Ends by returning to the metaphor.
- Praised: the writing style ("I enjoyed your writing style a lot").
- Criticized: "I had no clue this was about async functions"; "Good rant,
  but I didn't expect him to serve such a shallow conclusion"; skips the
  cost of threads.
- Lesson: an allegory can make a post memorable, but hiding the subject
  costs readers, and the ending has to be as strong as the opening.

### The Hunt for the Missing Data Type (Hillel Wayne, 2024)

- Post: https://www.hillelwayne.com/post/graph-types/
- HN: https://news.ycombinator.com/item?id=39592444 (690 points, 254
  comments)
- Shape: about 3,000 words. Opens with a definition of a graph, poses the
  question (why no mainstream language has a graph type), answers with
  three reasons as sections, then "It was unanimous", then an appendix of
  languages that do have graph types. Evidence: interviews with four
  experts, cloc counts, a GitHub search for graphlib usage. States its
  limits (four interviews, did not test Mathematica for licensing reasons,
  unanswered emails). Ends with a one-line personal note and thanks.
- Praised: in depth; "answers the questions"; people would link it instead
  of re-explaining.
- Criticized: "too quick with its conclusions"; the query-language part
  "reads like exactly the marketing copy"; the "too many choices" argument
  is overstated because a library could offer several representations.
- Lesson: a question as the frame, sourced evidence and an appendix of
  prior art make a post citable. Do not generalize past the sample.

## Launch and release posts

### Zero-cost futures in Rust (Aaron Turon, 2016)

- Post: http://aturon.github.io/blog/2016/08/11/futures/
- HN: https://news.ycombinator.com/item?id=12268988 (930 points, 337
  comments)
- Shape: about 2,300 words. First sentence names the gap in the ecosystem,
  second why the existing option is too low level, then the claim (futures
  compile to a state machine with no overhead). Sections: why async I/O,
  futures, streams, zero cost?, the future. Code blocks short, with a
  "quick quiz" and a step-by-step walkthrough after each. Design rationale
  names each rejected alternative (green threads, raw mio) and why.
  Benchmark: TechEmpower plaintext, 8-core Linux, against Go, fasthttp,
  rapidoid and Node, with the admission that the workload is "trivial"; an
  update added a hand-written mio baseline within 0.3%. Ends asking for
  feedback on specific open design questions and where to find the
  authors.
- Praised: "This is huge"; the design discussion (futures vs M:N threads)
  drew the most substantive engagement.
- Criticized: "Do you have any numbers about this implementation?";
  "Can you quantify the performance tax associated with M:N?";
  comparisons called overgeneralized.
- Lesson: the model for an eqn design-plus-launch post. Rejected
  alternatives with reasons, a benchmark with its weakness stated, open
  questions as the call to action. Every unquantified claim got asked for
  numbers.

### Announcing Alacritty (Joe Wilm, 2017)

- Post: http://blog.jwilm.io/announcing-alacritty/
- HN: https://news.ycombinator.com/item?id=13338592 (1,170 points, 476
  comments; Show HN)
- Shape: 1,200 to 1,400 words. Title is name, category, differentiator.
  Sections: about the project, initial features, what makes it fast
  (OpenGL renderer, parser, zero-cost abstractions, table-driven parsing),
  new libraries, closing. Calls itself "pre-alpha", lists supported
  platforms, states five values (correctness, performance, appearance,
  simplicity, portability) and non-goals (scrollback, tabs, GUI config:
  use tmux). Speed evidence: about 500 FPS full screen, two draw calls per
  frame, a suggested `find /usr` comparison. Ends with a meetup talk date
  and the repository.
- Praised: responsiveness; the minimal design.
- Criticized: "no scroll back is a deal-breaker for me"; "I'm not going to
  start tmux on every local prompt". The author replied "This decision was
  expected to be polarizing" and said they might reconsider (Alacritty
  later added scrollback).
- Lesson: stated values and non-goals are good, but a missing basic
  feature framed as a non-goal becomes the whole thread. Answer in person.

### A 10x Faster TypeScript (Anders Hejlsberg, 2025)

- Post: https://devblogs.microsoft.com/typescript/typescript-native-port/
- HN: https://news.ycombinator.com/item?id=43332830 (1,827 points, 907
  comments)
- Shape: about 1,000 words. Opens with the value proposition, then the
  problem (does not scale to the largest codebases), then the
  announcement. Sections: How Much Faster?, Editor Speed, Versioning
  Roadmap, Next Steps. The headline number is backed by a table of six
  public codebases (2.1k to 1.5M lines) with before/after times and 9.1x
  to 13.5x speedups, plus "not yet feature-complete, these numbers are
  representative". A dated roadmap for maturity. Does not explain the
  choice of Go in the body.
- Reception: the thread barely argued the numbers; it argued the one
  thing the post did not explain, why Go ("Go is a wild choice";
  "why not C#?").
- Lesson: a number in the title with a table of real projects behind it
  holds up. The decision the post leaves unexplained is the one the thread
  will be about.

### ty 1.0 (Astral, 2026)

- Post: https://astral.sh/blog/ty-1.0
- HN: https://news.ycombinator.com/item?id=50717444 (734 points, 163
  comments)
- Shape: long; TL;DR first (what it is, what it replaces, a 24x median
  speedup at OpenAI). Benchmarks on 18 projects (cold CLI) and 17 (editor
  update), fastest on 16 and 14, geometric means, methodology linked and
  pinned to a commit. Concedes losses to Pyrefly on PyTorch. Some
  promotional phrasing ("most sophisticated Python type engine in the
  world"). Ends with what's next, thanks by name, and a CTA button.
- Praised: speed, confirmed by commenters with their own timings;
  reliability over the past year.
- Criticized: "feels poorly written" with unlabeled graphs and a confusing
  chart; emphasis on adoption numbers over features; conformance 97%
  vs competitors' 100%; missing Django features. Staff answered in the
  thread.
- Lesson: reproducible benchmarks win the argument on speed; then the
  thread moves to gaps and chart clarity. Label every axis.

### Symbolics.jl announcement (Julia Discourse, 2021)

- Post: https://discourse.julialang.org/t/ann-symbolics-jl-a-modern-computer-algebra-system-for-a-modern-language/56251
- HN: https://news.ycombinator.com/item?id=26356854 (379 points, 94
  comments)
- Shape: several thousand words. Opens with a run of "We need..."
  statements leading to the project. Feature list, links to sibling
  projects, goals, next steps, how to contribute, thanks. Claims
  C++-level performance; a benchmark suite is listed as future work.
  Says "We have not met all of our goals yet." Rarely names SymPy or
  Mathematica directly.
- Praised: the surrounding ecosystem; a free alternative to Mathematica
  for some work.
- Criticized: "modern" overstated; Maxima and SymPy already exist;
  building a CAS from scratch is costly, why not build on Axiom/FriCAS.
- Lesson for eqn: the closest precedent. A CAS launch is asked "why not
  SymPy, why not Axiom" immediately. Answer both in the post. Unbenchmarked
  speed claims earn nothing.

### Symbolica (2024)

- Site: https://symbolica.io/
- HN: https://news.ycombinator.com/item?id=40297423 (156 points, 119
  comments)
- Reception: speed confirmed by a commenter's own test against SymPy;
  the Rust code called "amazingly readable". Most of the thread was about
  the license: "it's not open source", source-available, a phone-home
  license check ("a non-starter"), "Contact us for a quote" pricing. The
  author answered, considered dropping the check, and posted a price.
  "Is it a CAS or a polynomial library?" was answered with "Deep down
  every CAS is about manipulating polynomials."
- Lesson: for a CAS, the license and the scope question come before any
  technical discussion. State both in one sentence each.

### Show HN: Warp (2022)

- HN: https://news.ycombinator.com/item?id=30921231 (946 points, 726
  comments)
- Reception (mostly negative despite the score): login required for a
  terminal; telemetry to Segment and Sentry; closed source with "maybe it
  will eventually be"; "blazingly-fast" with no benchmarks; most
  front-page features "coming soon"; "platform" pitch. Founders answered
  and said they would "adjust course".
- Lesson: the catalog of what HN punishes in a launch. Points do not mean
  approval; read the thread.

## Retrospectives and walkthroughs

### Fish 4.0: The Fish of Theseus (fish-shell team, 2024)

- Post: https://fishshell.com/blog/rustport/
- HN: https://news.ycombinator.com/item?id=42535217 (906 points, 198
  comments)
- Shape: several thousand words. Title is a pun that still names the
  subject. Opens with how a joke PR became their most-read item.
  Sections: Why are we doing this again?, Why Rust?, The Gripes, The
  Mistakes, The Good, The Sad. Specific numbers (commits, authors, lines
  before and after). Wry and self-deprecating. Ends briefly: it worked,
  and it was fun.
- Praised: "Great writeup with lots of interesting detail".
- Criticized: should have "just admitted" C++ wins on portability and ABI;
  the line count growth from 57k to 75k was questioned; dropping Cygwin.
- Lesson: sections for bad news earn trust; every number will be
  questioned, so give its explanation next to it.

### Why Discord is switching from Go to Rust (Discord, 2020)

- HN: https://news.ycombinator.com/item?id=22238335 (1,582 points, 642
  comments). The original Medium URL now redirects, so the post was not
  re-read; notes are from the thread.
- Reception: the result was accepted ("Even with just basic optimization,
  Rust was able to outperform the hyper hand-tuned Go version" was quoted
  approvingly), but much of the thread examined the Go baseline: a known
  GC issue with large maps of pointer-containing keys, whether other key
  types were tried, alternatives (JVM collectors, off-heap caches).
- Lesson: a comparison post is judged on the fairness of its baseline.

### A half-hour to learn Rust (Amos Wenger, 2020)

- Post: https://fasterthanli.me/articles/a-half-hour-to-learn-rust
- HN: https://news.ycombinator.com/item?id=25610741 (1,444 points, 330
  comments)
- Shape: about 6,000 words in 65 short sections, each one to three
  sentences then a code block. Builds from `let x;` to closures, reusing
  earlier snippets. Pattern: code, the compiler error as a comment, the
  fix. Casual, direct. Ends with what the reader can now do and where to
  go next.
- Praised: approachable for a newcomer.
- Criticized: "very beginner Rust"; a simplified definition of `'static`
  was called misleading, and the thread argued its precise meaning.
- Lesson: code-first with tiny steps teaches; a simplification of a
  precise concept will be corrected in public, so say it is a
  simplification.

## Venue guidelines

- Show HN rules: https://news.ycombinator.com/showhn.html. Must be
  something people can run; blog posts and landing pages do not qualify;
  no sign-up to try; do not ask for upvotes.
- HN launch guidance: https://news.ycombinator.com/yli.html and dang's
  Show HN tips (https://news.ycombinator.com/item?id=22336638). Factual,
  direct language; "Drop any language that sounds like marketing or
  sales"; backstory and what is different; full paragraphs over feature
  bullets; reply to critics by acknowledging what they got right. The tips
  were edited in 2026 to say: write your text by hand, not with an LLM.
- This Week in Rust: https://github.com/rust-lang/this-week-in-rust.
  Project/Tooling Updates are taken from r/rust, not by pull request.
  Observations/Thoughts and Rust Walkthroughs accept pull requests to the
  draft. Page title as link text, canonical URL, no tracking parameters,
  no paywalls or email walls, disclose LLM-written articles.
- r/rust rules: not read (the site and its mirrors were not reachable from
  the research session). Check the sidebar before posting.

## Not used

Searched but not read in full: "The Rust I wanted had no future" (Graydon
Hoare, HN 36193326; the page failed to load) and the r/rust rules page.
