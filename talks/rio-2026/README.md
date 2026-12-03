# Research in Options 2026

*Formally verified option pricing: a Lean 4 library of mathematical finance.*
FGV EMAp, Rio de Janeiro, 3 December 2026. The talk has a page on the docs site,
<https://formal-applied-math.github.io/formal-mathfin/rio-2026.html>, generated from
[`docs/talks/rio-2026.toml`](../../docs/talks/rio-2026.toml); the QR code on the closing slide
points to it.

| file | what it is |
|---|---|
| `rio-2026.pdf` | the deck: 17 slides and 4 backup slides, 16:9 |
| `rio-2026.tex`, `theme.tex` | its source (Beamer, pdfLaTeX) |
| `build.sh` | builds the PDF |
| `counts.py` | recomputes the counts on the slides from the working tree |
| `fig/gen_data.py` | writes the data of the two computed figures |

## Build

```bash
./build.sh        # two pdfLaTeX passes in .build/, writes rio-2026.pdf
```

It needs TeX Live with `beamer`, `pgfplots`, `tcolorbox`, `fancyvrb`, `qrcode`, `microtype` and
the fonts XCharter, newtx, Inter and DejaVu (`texlive-fonts-extra`). The deck is pdfLaTeX on
purpose: it builds without `luaotfload`. Lean's Unicode symbols are mapped to mathematics glyphs
in `theme.tex`; a symbol a new listing uses needs one `\DeclareUnicodeCharacter` line there.

## The order of the talk

1. Why check: three results every option course states, and the step each usual proof skips.
2. What Lean is (slides 3 to 5): a statement is a type, a proof is a program, a small kernel
   checks it; what that settles and what it leaves to a reader; one statement read line by line.
3. The library: its size, the price system the modules hang from, and the option-pricing spine
   with what each result does not prove.
4. Four results for this audience: the delta hedge up to expiry, Dupire in weak form, the SVI
   butterfly test with the calendar criterion, and payoffs compiled to static hedges.
5. Research: the American put boundary, the QuantLib fix, the open-problem catalogue.
6. What is not proved yet, and how to use the library.

## Rules the slides follow

* Every Lean listing is copied from the library; only line breaks differ. A grey comment is
  the deck's own: it marks omitted proof lines or names a namespace. The name under a theorem
  is the declaration that proves it.
* A slide states what the Lean statement proves. Where that is less than the textbook result, the
  slide says so in a box headed "What it leaves out".
* Every count comes from the main branch at `0804cdc4` (2 December 2026). The latest release,
  v2.1.0 of 29 November, has 935 entries; main has 955.

| on the slide | source |
|---|---|
| 955 entries: 909 full, 18 library wrappers, 28 reduced cores | `python3 talks/rio-2026/counts.py` (the same split as `python3 -m tools.verify.coverage_report`) |
| 923 modules, 226,000 lines | `counts.py` (226,244 lines under `MathFin/`) |
| Lean 4.36 | `lean-toolchain` |
| 3 axioms | `MathFin/AxiomAudit.lean`, `MathFin/AxiomAuditGen.lean` |
| 9 contributors | `## Contributors` in the repository README |
| 18 questions: 13 open, 3 resolution reported, 2 solved | `docs/research-problems/problems.json` |
| 204 proved nodes, 115 targets | `docs/blueprint_nodes.json`, `docs/blueprint_frontier.toml` |
| 22,059 of 24,505 papers | `docs/atlas.json` |
| Mathlib: 8,700 files, 2.4 million lines | the pinned sources in the verify image: 8,712 files and 2,368,060 lines under `.lake/packages/mathlib/Mathlib` |
| MathFin #502, QuantLib #3097 | the two pull requests, merged 19 and 20 November 2026 |

## Figures

* `fig/callcurves.dat`: Black–Scholes call values for `K = 100`, `r = 0`, `σ = 20%` at one year,
  three months and two weeks from expiry (`fig/gen_data.py`).
* `fig/vogt.dat`: the raw SVI total variance and Durrleman's function `g` for Axel Vogt's
  parameters `(a, b, m, ρ, σ) = (−0.0410, 0.1331, 0.3586, 0.3060, 0.4153)`, from Gatheral and
  Jacquier, *Arbitrage-free SVI volatility surfaces* (2014). `g` is negative for
  `0.645 < k < 1.255`, with minimum `−0.0329` at `k = 0.88` (`fig/gen_data.py`).
* `fig/american-put-boundary.png`: Robert Martin's numerical illustration of the exercise
  boundary, from the earlier draft of this deck.
