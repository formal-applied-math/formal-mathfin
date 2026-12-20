# arXiv replacement notes

Use Replace for each existing record. Upload only its own tarball. Keep the existing license and check the compiled preview. The DOI in Comments identifies the software, not a journal publication.

## arXiv:2606.28990 → v3

**Upload:** `dist/ftap-arxiv.tar.gz` (`ftap.tex` + `mathfin-paper.sty`; pdflatex).

**Title**

```
The Fundamental Theorem of Asset Pricing, Formalized in Lean 4
```

Author: Raphael Coelho. Primary category: q-fin.MF.

**Abstract** (1191 characters; arXiv limit 1920):

```
We formalize the discrete-time fundamental theorem of asset pricing in Lean 4 over Mathlib. For an adapted discounted price with finitely many assets, a finite horizon and an arbitrary filtered probability space, absence of arbitrage by bounded predictable strategies is equivalent to the existence of an equivalent martingale measure. The backward proof delivers a bounded density without an integrability assumption on the original price. An initial reweighting makes the price integrable. In each conditional one-period market, a measurable selection of a stationary point of the softplus potential gives a strictly positive bounded weight that balances the price increment. Applying the weights backward and normalising once gives the martingale measure. We also formalize the one-period variational construction, the finite-state second theorem for one asset, and the bridge from the general discrete-time theorem to the shared market pricing functional. The equivalent-measure implication in continuous time applies to simple strategies, and a calibrated measure rules out semistatic arbitrage in the two-date setting. The corpus cites Lean proofs whose axioms are pinned by the build.
```

**Comments:**

```
15 pages. Adds the full discrete-time Dalang-Morton-Willinger theorem for finitely many assets and a general probability space, its conditional density construction, and an application to the shared market valuation interface. Lean code at https://github.com/formal-applied-math/mathfinlib/tree/809b8315048416e2fa4ecfe20c8eea21188ad055. Earlier software release v3.0.0, doi:10.5281/zenodo.25434956.
```

## arXiv:2606.15089 → v3

**Upload:** `dist/ito-arxiv.tar.gz` (`ito.tex` + `mathfin-paper.sty`; pdflatex).

**Title**

```
A Machine-Checked It\^o Calculus for Brownian Motion
```

Author: Raphael Coelho. Primary category: q-fin.MF. Cross-list: math.PR.

**Abstract** (1181 characters; arXiv limit 1920):

```
We develop the It\^o calculus of Brownian motion in Lean 4 over Mathlib and BrownianMotion. The It\^o integral is built on the half-line as a Hilbert-space isometry. Its restriction to $[0,T]$ composes the same integral with extension by zero. Conditional projection of the terminal integral gives a time-indexed martingale and isometry. A maximal inequality gives a continuous modification, and the range of the isometry together with the constants is $L^2(\mathcal{F}^B_T)$, by totality of Dol\'eans exponentials. We prove It\^o's formula for Brownian motion under growth hypotheses in $L^2$, and without growth bounds in a continuous-local-martingale formulation. For It\^o processes with continuous adapted coefficients it holds as an identity of processes on a fixed horizon. We also prove L\'evy's characterisation, the terminal change of measure for predictable drifts satisfying Novikov's condition in the natural filtration, and existence and uniqueness of a predictable $L^2$ solution of a Lipschitz stochastic differential equation on each finite horizon. The shared construction also supports the finite-family versions of the formula and the Black-Scholes delta hedge.
```

**Comments:**

```
27 pages. Adds It\^o formulae for processes, martingale representation, L\'evy's characterisation, the terminal Novikov change of measure and Lipschitz SDEs in predictable L2. Lean code at https://github.com/formal-applied-math/mathfinlib/tree/809b8315048416e2fa4ecfe20c8eea21188ad055. Earlier software release v3.0.0, doi:10.5281/zenodo.25434956.
```

## arXiv:2606.01356 → v5

**Upload:** `dist/library-arxiv.tar.gz` (`library.tex` + `mathfin-paper.sty`; pdflatex).

**Title**

```
A Formally Verified Library of Mathematical Finance in Lean 4
```

Author: Raphael Coelho. Primary category: q-fin.MF. Cross-list: q-fin.CP.

**Abstract** (1209 characters; arXiv limit 1920):

```
We describe MathFinLib, a Lean 4 library of mathematical finance built on Mathlib and BrownianMotion. Its corpus records 1,173 statements with their Lean proofs and scopes: 1,136 full formalizations, 19 wrappers of upstream theorems and 18 reduced cores. The library constructs the Brownian It\^o integral and proves It\^o's formula, martingale representation and a terminal change of measure under Novikov's condition in the natural filtration. In discrete time it proves the Dalang-Morton-Willinger theorem for finitely many assets on a general filtered probability space. A shared market and contract interface carries these results to valuation. In the Black-Scholes family the price is a contract value in a specified model, with its closed form proved on the appropriate domain. The same pricing framework accommodates the discrete discounted-gains recursion and term-structure examples. The build pins the axioms of every library constant cited by the corpus, and a compiled dependency audit tracks how prices connect to the shared pricing functional. We give examples of refactoring that make mathematical relationships explicit and of statement reviews that exposed gaps invisible to kernel checking.
```

**Comments:**

```
13 pages. Updates the MathFinLib overview to 1,173 corpus entries, the shared pricing architecture, and the checked discrete-time and stochastic-calculus results. Lean code at https://github.com/formal-applied-math/mathfinlib/tree/809b8315048416e2fa4ecfe20c8eea21188ad055. Earlier software release v3.0.0, doi:10.5281/zenodo.25434956.
```
