# Research in Options 2026

*Formally verified option pricing: a Lean 4 library of mathematical finance.*
FGV EMAp, Rio de Janeiro, 3 December 2026. The talk has a page on the docs site,
<https://formal-applied-math.github.io/formal-mathfin/rio-2026.html>, generated from
[`docs/talks/rio-2026.toml`](../../docs/talks/rio-2026.toml); the QR code on the summary slide
points to it.

| file | what it is |
|---|---|
| `rio-2026.pdf` | the deck: 35 numbered frames and 4 backup frames, 16:9 |
| `rio-2026.tex`, `preamble.tex` | its source (Beamer, the stock Madrid theme, pdfLaTeX) |
| `build.sh` | builds the PDF |
| `counts.py` | recomputes the counts on the slides from the working tree |
| `fig/gen_data.py` | writes the data of the two computed plots |
| `fig/tree_figs.py` | captures the four program-tree figures from the docs site |

## Build

```bash
./build.sh        # two pdfLaTeX passes in .build/, writes rio-2026.pdf
```

It needs TeX Live with `beamer`, `pgfplots`, `tcolorbox`, `fancyvrb`, `qrcode`, `microtype`,
`appendixnumberbeamer` and the DejaVu Sans Mono font package. The deck is pdfLaTeX on purpose:
it builds without `luaotfload`. Lean's Unicode symbols are mapped to mathematics glyphs in
`preamble.tex`; a symbol a new listing uses needs one `\DeclareUnicodeCharacter` line there.

## The order of the talk

The outline returns at the start of each section, so 28 of the 35 frames carry content.

1. **Why trust a formal proof?** (frames 3 to 10). Three results of the field and the step each
   usual proof leaves to the reader; a statement is a type and a proof is a program; checking is
   type-checking, with a wrong proof rejected; the author, the tactics and the proof are not
   trusted, the kernel is; the four things that are trusted and why each is credible; the
   theorems checked this way since 2005; one statement read line by line; what a formal proof
   does not guarantee.
2. **MathFin: mathematical finance as one tree** (12 to 16). Size; the tree, read from the docs
   site; its trunk; contracts as terms; what each spine result leaves out.
3. **Results in option pricing** (18 to 21). The delta hedge up to expiry, the SVI butterfly
   criterion, Dupire in weak form, the convexity of the American put boundary.
4. **In use: code, people and AI agents** (23 to 25). The QuantLib fix; who uses the library; the
   loop an agent works in.
5. **The cátedra: open problems, a roadmap, an open lab** (27 to 33). The literature on the tree
   and the gaps it shows; the open-problem catalogue; the chairs; the objects the open problems
   need; the open lab of AI scientists; what this makes possible.

For a shorter slot, frames 9, 16, 20, 28 and 33 can go without breaking the argument.

## Rules the slides follow

* Every Lean listing is copied from the library; only line breaks differ. The two-line examples
  on frames 4 and 5 (`mp`, `wrong`) are the deck's own. The name under a theorem is the
  declaration that proves it.
* A slide states what the Lean statement proves. Where that is less than the textbook result the
  slide says so (frame 16, and "Leaves out" on frame 20).
* Every count comes from the main branch at `0804cdc4` (2 December 2026). The latest release,
  v2.1.0 of 29 November, has 935 entries; main has 955.

| on the slide | source |
|---|---|
| 955 entries: 909 full, 18 library wrappers, 28 reduced cores | `python3 talks/rio-2026/counts.py` (the same split as `python3 -m tools.verify.coverage_report`) |
| 923 modules, 226,000 lines | `counts.py` (226,244 lines under `MathFin/`) |
| 3 axioms | `MathFin/AxiomAudit.lean`, `MathFin/AxiomAuditGen.lean` |
| Mathlib: 2.4 million lines | the pinned sources in the verify image: 2,368,060 lines under `.lake/packages/mathlib/Mathlib` |
| the hypothesis `hna` holds when `\|r\|√T < σ` | `binomialNoArb_crr` in `MathFin/Models/Binomial/CRRConvergence.lean` |
| the logic has a set-theoretic model; the kernel is re-implemented | Carneiro, *The Type Theory of Lean* (2019); Carneiro, *Lean4Lean* (arXiv:2403.14064); the Rust checker is nanoda |
| the five theorems of frame 8 | the published formalizations: four-colour (Gonthier, 2005), odd-order (Gonthier et al., 2012), Kepler (Hales et al., completed 2014), Liquid Tensor Experiment (2022), polynomial Freiman–Ruzsa (2023) |
| the two joints of frame 14 | the `joints` of the docs site's tree data; both are proved on finite state spaces |
| MathFin #502, QuantLib #3097 | the two pull requests, merged 19 and 20 November 2026; the Lean theorem is `MathFin.tendsto_nssYield_decay_atTop` |
| the L² isometry was an axiom of LevyStochCalc | the module docstrings of `MathFin/Probability/Jumps/`; that the project now calls the theorem is from the earlier draft of this deck |
| 9 contributors | `## Contributors` in the repository README |
| 1,400 downloads last month | the Hugging Face API for `formal-applied-math/formal-mathfin-theorems`: 1,429 on 3 December 2026 |
| 22,059 of 24,505 papers; 71% | `docs/atlas.json` (`corpus`, `classifier.heldout.top1`) |
| the shares of frame 28 | the `literature.cells` of the docs site's tree data (`field` and `library`, in per cent), computed by `tools/verify/docs_site.py` |
| 18 problems: 13 open, 3 resolution reported, 2 solved | `docs/research-problems/problems.json` |
| the table of frame 31 | `python3 -m tools.verify.research_problems needs` |
| 204 proved, 115 stated next | `docs/blueprint_nodes.json`, `docs/blueprint_frontier.toml` |
| 936 agents, 35 labs, twelve weeks | `docs/specs/2026-11-20-catedra-design.md`, after alphaXiv's *A Society of AI Scientists* |

## Figures

* `fig/tree-base.jpg`, `fig/tree-open.jpg`, `fig/tree-literature.jpg`, `fig/tree-trunk.jpg`: the
  program tree of the docs site (`tree.html`), captured on 3 December 2026 by `fig/tree_figs.py`:
  the proved tree, the same with the open-problem layer, the same with the literature layer, and
  the trunk close up. In the literature view a dashed outline marks the three cells with the
  widest gap between the field's share and the library's.
* `fig/callcurves.dat`: Black–Scholes call values for `K = 100`, `r = 0`, `σ = 20%` at one year,
  three months and two weeks from expiry (`fig/gen_data.py`).
* `fig/vogt.dat`: the raw SVI total variance and Durrleman's function `g` for Axel Vogt's
  parameters `(a, b, m, ρ, σ) = (−0.0410, 0.1331, 0.3586, 0.3060, 0.4153)`, from Gatheral and
  Jacquier, *Arbitrage-free SVI volatility surfaces* (2014). `g` is negative for
  `0.645 < k < 1.255`, with minimum `−0.0329` at `k = 0.88` (`fig/gen_data.py`).
* `fig/american-put-boundary.png`: Robert Martin's numerical illustration of the exercise
  boundary, from the earlier draft of this deck.
