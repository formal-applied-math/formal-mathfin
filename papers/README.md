# MathFinLib papers

Sources and built drafts for the library overview and its companion papers on FTAP and Itô
calculus. The drafts cite [MathFinLib at `809b8315`][snapshot]. The
[v3.0.0 software archive][release] covers the preceding release.

| Paper | Published arXiv version | Draft revision | Source | PDF |
|---|---|---|---|---|
| A Formally Verified Library of Mathematical Finance in Lean 4 | [2606.01356v4](https://arxiv.org/abs/2606.01356v4) | v5 | [TeX](library/library.tex) | [PDF](library/library.pdf) |
| The Fundamental Theorem of Asset Pricing, Formalized in Lean 4 | [2606.28990v2](https://arxiv.org/abs/2606.28990v2) | v3 | [TeX](ftap/ftap.tex) | [PDF](ftap/ftap.pdf) |
| A Machine-Checked Itô Calculus for Brownian Motion | [2606.15089v2](https://arxiv.org/abs/2606.15089v2) | v3 | [TeX](ito/ito.tex) | [PDF](ito/ito.pdf) |

[snapshot]: https://github.com/formal-applied-math/mathfinlib/tree/809b8315048416e2fa4ecfe20c8eea21188ad055
[release]: https://doi.org/10.5281/zenodo.25434956

## Building

```sh
papers/build.sh
```

The script uses pdfLaTeX (TeX Live 2025), pdfinfo, GNU tar and sha256sum. It writes each PDF next to its source and
one arXiv tarball per paper to `papers/dist/` (ignored by git). Each archive contains one TeX file and the shared style at its root. Each PDF is built from a fresh extraction with shell escape disabled. The checksums are in `papers/dist/SHA256SUMS`. The script also regenerates
[`arxiv-submission-notes.md`](arxiv-submission-notes.md): ASCII title, abstract, replacement comments and existing categories for each paper. The abstract limit is 1,920 characters. See [arXiv metadata requirements](https://info.arxiv.org/help/prep.html).

## How the papers were checked

The quantitative claims use the corpus, source tree and compiled declaration index at the
pinned snapshot. To reproduce the graph count, run the [statement graph checker at
`713b87ea`](https://github.com/formal-applied-math/mathfinlib/blob/713b87eaeddef941e1ef9b6dc111ee254d03257f/tools/verify/chain_reach.py)
on the index from `809b8315`. It uses the statement constants recorded by Lean.
The displayed current theorem names, paths and corpus entries refer to
that snapshot. Each paper records the scope of the newest results and the
mathematical work that remains open.

## Style

`common/mathfin-paper.sty` is shared by all three papers. It provides:
- Palatino text and math;
- a `listings` language for Lean with Unicode mappings, and a `leancode` environment that keeps
  listings unbroken;
- `\lean{}` and `\file{}` for identifiers that break at `_`, `.` and `/`;
- `\bench{}` for benchmark ids, which break at hyphens.

The bibliographies are inline `thebibliography` blocks, so no `.bbl` file is needed.
