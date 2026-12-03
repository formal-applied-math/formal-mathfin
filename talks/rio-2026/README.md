# Research in Options 2026

*Formally verified option pricing: a Lean 4 library of mathematical finance.*
FGV EMAp, Rio de Janeiro, 3 December 2026. A talk of 15 to 17 minutes. It has a page on the docs
site, <https://formal-applied-math.github.io/formal-mathfin/rio-2026.html>, generated from
[`docs/talks/rio-2026.toml`](../../docs/talks/rio-2026.toml); the QR code on the summary slide
points to it.

| file | what it is |
|---|---|
| `rio-2026.pdf` | the deck: 20 numbered frames and 12 backup frames, 16:9 |
| `rio-2026.tex`, `preamble.tex` | its source (Beamer, the Metropolis theme restyled, pdfLaTeX) |
| `build.sh` | builds the PDF |
| `counts.py` | recomputes the counts on the slides from the working tree |
| `fig/gen_data.py` | writes the data of the two computed plots |
| `fig/tree_figs.py` | captures the program-tree figures from the docs site |

The longer version of the deck (35 frames, the stock Madrid theme) is at commit `89735bd5`.

## Build

```bash
./build.sh        # two pdfLaTeX passes in .build/, writes rio-2026.pdf
```

It needs TeX Live with `beamer`, the `metropolis` theme, `pgfplots`, `tcolorbox`, `fancyvrb`,
`qrcode`, `microtype`, `appendixnumberbeamer`, `booktabs`, and the Fira Sans, Fira Mono and
`newtxsf` fonts. The deck is pdfLaTeX on purpose: it builds without `luaotfload`. Lean's Unicode
symbols are mapped to mathematics glyphs in `preamble.tex`; a symbol a new listing uses needs one
`\DeclareUnicodeCharacter` line there. The page background is the paper colour of the program tree
on the docs site, so the tree figures sit in the slide without a frame.

## The order of the talk

About sixteen and a half minutes at a steady pace. Frames 8 and 18 can be skipped to land at
fifteen and a half.

| frame | title | time |
|---|---|---|
| title | | 0:20 |
| 1 | An open problem, solved and machine-checked | 0:50 |
| 2 | Outline | 0:15 |
| | **Why trust a formal proof?** | |
| 3 | A proof is a program. Checking it is type-checking. | 1:00 |
| 4 | Only the kernel is trusted | 1:00 |
| 5 | The real objection: is it the theorem in the paper? | 1:00 |
| 6 | So the statement is what a referee reads | 1:15 |
| | **MathFin: mathematical finance as one tree** | |
| 7 | The library is one tree | 1:00 |
| 8 | The trunk: one price system | 0:35 |
| 9 | Contracts: a term sheet is a term | 1:00 |
| 10 | Textbook results, with the skipped step proved | 0:50 |
| 11 | A second open problem: butterfly arbitrage in SVI | 0:50 |
| | **In use: code, people and AI agents** | |
| 12 | A Lean limit found a bug in QuantLib | 1:00 |
| 13 | Who builds on it today | 0:40 |
| 14 | Built for AI agents to work in | 0:50 |
| | **The cátedra: how the tree grows** | |
| 15 | The tree shows what comes next (three steps) | 1:20 |
| 16 | The cátedra: from a paper to a proved node | 1:15 |
| 17 | Next: an open lab of AI scientists | 0:45 |
| 18 | What this makes possible | 0:25 |
| 19 | Summary | 0:30 |
| 20 | References | |

The argument of the first section: a proof is a term and the kernel type-checks it, so the author,
the tactics and the proof are not trusted (frames 3 and 4). What is left is the statement, and the
objection that it may not be the theorem of the paper (frame 5). Frame 6 reads one statement the
way a referee would, and frame 16 shows how the cátedra keeps the statement of an open problem
faithful before anyone proves it.

Frame 15 is three steps on one frame number: the landmarks in Lean with the landmarks planned
next, then the open problems, then the literature behind them. The 955 results of frames 7 and 10
and the 204 landmarks are two counts of one library: the tree draws the landmarks, and the
results hang on them as leaves (the site's Corpus layer). The other counts are not disjoint
either: each open problem still open is one of the planned landmarks, and the two solved ones
are among the landmarks in Lean. A planned node is stated in words, in `docs/blueprint_frontier.toml`; frame 16 shows the
step that turns such a sentence into a Lean statement, and gives that state its own mark.

The backup frames hold what the longer version showed in full: the theorems checked this way since
2005, the trust base line by line, the binomial, hedge and American put statements as Lean prints
them, Dupire, what each spine result leaves out, the entry statuses, the literature chart and the
table of what the open problems need.

## Rules the slides follow

* Every Lean listing is copied from the library; only line breaks differ. The two examples on
  frame 3 (`mp`, `wrong`) are the deck's own. The name under a theorem is the declaration that
  proves it.
* A slide states what the Lean statement proves. Where that is less than the textbook result the
  slide says so (frame 10, and the backup frames on Dupire and on what each result leaves out).
* Every count comes from the main branch at `0804cdc4` (2 December 2026). The latest release,
  v2.1.0 of 29 November, has 935 entries; main has 955.

| on the slide | source |
|---|---|
| 955 entries: 909 full, 18 library wrappers, 28 reduced cores | `python3 talks/rio-2026/counts.py` (the same split as `python3 -m tools.verify.coverage_report`) |
| 3 axioms | `MathFin/AxiomAudit.lean`, `MathFin/AxiomAuditGen.lean` |
| the logic has a set-theoretic model; the kernel is re-implemented | Carneiro, *The Type Theory of Lean* (2019); Carneiro, *Lean4Lean* (arXiv:2403.14064); the Rust checker is nanoda |
| the precedents of frame 4 and the first backup frame | the published formalizations: four-colour (Gonthier, 2005), odd-order (Gonthier et al., 2012), Kepler (Hales et al., completed 2014), Liquid Tensor Experiment (2022), polynomial Freiman–Ruzsa (2023) |
| Erdős problem 124 (frame 5) | the Lean Zulip thread "Erdos 124 AI Solution" (Machine Learning for Theorem Proving): the proof is by Harmonic's Aristotle, and Thomas Bloom writes on 30 November 2025 that it is correct, that Erdős asked two versions of the problem, and that "the one AI solved is the easier one" |
| the three cards of frame 6 | `docs/american-put-boundary.md` (the value is a supremum over stopping times; a positive lower bound is proved before the logarithm; chord convexity on the constructed Brownian space) and `brownianUsual_boundary_eq_classical` |
| prose may not claim more than the statement | `tests/test_values.py::test_prose_does_not_outrun_statement`, `::test_reduced_core_description_discloses_scope`, and the first pass of `docs/values-review.md` |
| 15 of 36 descriptions overstated (backup) | `CLAUDE.md`, the audit of 7 August 2026 |
| 2.4 million lines of Mathlib, 226,000 of MathFin (backup) | the pinned sources in the verify image (2,368,060 lines under `.lake/packages/mathlib/Mathlib`); `counts.py` (226,244 lines under `MathFin/`) |
| the two joints of frame 8 | the `joints` of the docs site's tree data; both are proved on finite state spaces |
| the hypothesis `hna` holds when `\|r\|√T < σ` | `binomialNoArb_crr` in `MathFin/Models/Binomial/CRRConvergence.lean` |
| MathFin #502, QuantLib #3097 | the two pull requests, merged 19 and 20 November 2026; the Lean theorem is `MathFin.tendsto_nssYield_decay_atTop` |
| the L² isometry was an axiom of LevyStochCalc | the module docstrings of `MathFin/Probability/Jumps/`; that the project now calls the theorem is from the earlier draft of this deck |
| 9 contributors | `## Contributors` in the repository README |
| 1,400 downloads last month | the Hugging Face API for `formal-applied-math/formal-mathfin-theorems`: 1,429 on 3 December 2026 |
| 955 results, 204 landmarks | the corpus is 955 benchmark entries, each a statement of its own proved by citing the library; the tree draws 204 declarations of the library, tagged in `MathFin/Blueprint.lean` (landmarks, joints, shared definitions: 166 theorems and 38 definitions by `latexEnv` in `docs/blueprint_nodes.json`). The docs site's `tree-numbers.html` gives the relation: the library proves 7,612 public theorems; 647 of the 955 entries rest on a result of the tree or are used by one, 281 cite library results in no relation the tree records, 27 cite Mathlib alone |
| 115 landmarks planned, stated in words, 3 of them in Lean | `docs/blueprint_frontier.toml`: each node is one sentence of mathematics with what it uses and an open issue; 3 carry a `lean` field naming a statement in `MathFinFrontier/`. 16 of the 115 are the open problems not yet solved |
| 18 problems: 13 open, 3 resolution reported, 2 solved | `docs/research-problems/problems.json` |
| 22,059 papers placed, of 24,505; 71% | `docs/atlas.json` (`corpus`, `classifier.heldout.top1`) |
| anchors, the blind referee, the pin, the comparator (frame 16) | `docs/specs/2026-11-20-catedra-design.md`, the Formalizer and Referee chairs and `lake comparator` |
| 936 agents, 35 labs, twelve weeks | the same spec, after alphaXiv's *A Society of AI Scientists* |
| the shares of the literature chart (backup) | the `literature.cells` of the docs site's tree data (`field` and `library`, in per cent), computed by `tools/verify/docs_site.py` |
| the table of what the open problems need (backup) | `python3 -m tools.verify.research_problems needs` |

## Figures

* `fig/scene-base.jpg`, `fig/scene-future.jpg`, `fig/scene-next.jpg`, `fig/scene-literature.jpg`
  and `fig/tree-trunk.jpg`: the program tree of the docs site (`tree.html`), captured on
  3 December 2026 by `fig/tree_figs.py`. A scene is a whole slide with the tree at the right: the
  proved tree; the same with the planned nodes of the frontier (hollow rings, dashed edges);
  the same with the open problems (stars); the same over the literature, where a darker band is a
  larger share of the papers and a dashed outline marks the three cells with the widest gap
  between the field's share and the library's. The trunk figure is a close-up of the proved tree.
* `fig/callcurves.dat`: Black–Scholes call values for `K = 100`, `r = 0`, `σ = 20%` at one year,
  three months and two weeks from expiry (`fig/gen_data.py`).
* `fig/vogt.dat`: the raw SVI total variance and Durrleman's function `g` for Axel Vogt's
  parameters `(a, b, m, ρ, σ) = (−0.0410, 0.1331, 0.3586, 0.3060, 0.4153)`, from Gatheral and
  Jacquier, *Arbitrage-free SVI volatility surfaces* (2014). `g` is negative for
  `0.645 < k < 1.255`, with minimum `−0.0329` at `k = 0.88` (`fig/gen_data.py`).
* `fig/american-put-boundary.png`: Robert Martin's numerical illustration of the exercise
  boundary, from the earlier draft of this deck.
