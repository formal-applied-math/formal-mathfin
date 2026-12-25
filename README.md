# MathFinLib

[![build](https://github.com/formal-applied-math/mathfinlib/actions/workflows/build.yml/badge.svg)](https://github.com/formal-applied-math/mathfinlib/actions/workflows/build.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2606.01356-b31b1b.svg)](https://arxiv.org/abs/2606.01356)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20477781.svg)](https://doi.org/10.5281/zenodo.20477781)
[![dataset](https://img.shields.io/badge/Hugging%20Face-dataset-ffcc4d.svg)](https://huggingface.co/datasets/formal-applied-math/mathfinlib-theorems)

A library of mathematical finance in [Lean 4](https://lean-lang.org), built on
[Mathlib](https://github.com/leanprover-community/mathlib4) and Rémy Degenne's
[BrownianMotion](https://github.com/RemyDegenne/brownian-motion). A theorem enters only when every
hypothesis is stated and every step is checked by Lean's kernel. It covers stochastic calculus,
no-arbitrage theory, derivative pricing, fixed income, portfolio choice, risk measures and
actuarial mathematics.

The [corpus](docs/glossary.md#corpus) records 1586 results in [`benchmarks/`](benchmarks), each
with a Lean statement, proof and literature references. Of these, 1548 are proved in
full, 19 restate a lemma from Mathlib or BrownianMotion, and 19 are
[reduced cores](docs/glossary.md#status) that prove less than the result they are named after,
and say so. The library contains no `sorry`, and a build-time audit checks that every library
theorem the corpus cites depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

Here is the convergence of the Cox–Ross–Rubinstein call price to the Black–Scholes price
([`CRRClosedForm.lean`](MathFinLib/Models/Binomial/CRRClosedForm.lean)):

```lean
theorem binomialPrice_call_tendsto_bs_closed {r σ T S₀ K : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hna : ∀ n, 0 < n → BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)) :
    Tendsto (fun n : ℕ ↦ binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
        (fun x ↦ max (x - K) 0) n S₀) atTop
      (𝓝 (S₀ * Phi (bsd1 S₀ K r σ T)
          - K * Real.exp (-(r * T)) * Phi (bsd2 S₀ K r σ T)))
```

The textbook proof leaves `hna` implicit: the tree must be free of arbitrage at every step. Lean
will not proceed without it, and [`binomialNoArb_crr`](MathFinLib/Models/Binomial/CRRConvergence.lean)
shows it holds whenever $`|r|\sqrt{T} < \sigma`$.

## Main results

The [landmarks page](https://formal-applied-math.github.io/mathfinlib/landmarks.html) prints
the Lean statements of selected results below and describes the scope of each.

- **Brownian motion.** The reflection principle, the law of the iterated logarithm, and almost
  surely no derivative at any time.
- **Stochastic calculus.** Itô's formula for f(t, B_t) with no growth condition, and for
  finitely many Itô processes driven by finitely many independent Brownian motions with continuous
  adapted coefficients; for finitely many semimartingales with jumps, on an open set which they and
  their left limits do not leave; and for convex functions of one continuous semimartingale, with its
  local time; Lévy's characterization; Girsanov's theorem under
  Novikov's condition; martingale representation for finitely many independent Brownian motions, of
  integrable variables and of every local martingale; for Lipschitz coefficients, a stochastic
  differential equation in several dimensions has exactly one solution, path by path; for smooth
  coefficients, a smooth payoff and a constant rate the discounted expectation solves the
  Feynman–Kac equation, and is its only solution of polynomial growth.
- **No arbitrage.** Both [fundamental theorems of asset pricing](docs/ftap.md) for finitely
  many assets and trading dates on a general probability space. For continuous paths, no free
  lunch with vanishing risk for limits of localized gains is equivalent to the existence of an
  equivalent local martingale law. A measurable claim bounded below has a finite superhedge
  under this condition exactly when it is integrable under every such law. The least cost is
  the supremum of these expectations. Under this condition, uniqueness on terminal
  information is equivalent to bounded replication of every bounded terminal claim.
  In the natural filtration of one Brownian motion, a separate theorem characterizes
  replication by price integrals. The minimum root-mean-square hedging error gives
  the sharp bound on price changes per unit of L² change in the pricing density.
  When prices have no drift under the pricing law, and there are as many assets as independent
  Brownian motions with an invertible loading matrix, every square-integrable claim on the
  information of those Brownian motions is replicated, and the holdings are unique. A claim that
  is only integrable is replicated by holdings whose value is a martingale, and these are unique.
- **Black–Scholes.** The PDE from Feynman–Kac and a unique pricing law on terminal information.
  For positive spot, strike, volatility and maturity, all pricing measures give the canonical
  call and put values. The call price equals the terminal superreplication cost for holdings
  square-integrable under the stock's bracket measure and funds the terminal delta hedge.
  An admissible trading gain plus that price tracks the discounted call value through expiry.
  The delta of a Lipschitz payoff is the mean of the discounted payoff times one weight that does
  not depend on the payoff, by the Malliavin derivative on Brownian paths.
- **Contracts.** The compiler turns piecewise-linear expressions in one terminal price into a
  bond, a forward and calls. Their path values agree whenever the terminal price is nonnegative.
  Under a pricing measure with a deterministic numéraire, the prices of those instruments give
  the price of the payoff. In Black–Scholes with positive initial stock price and nonzero volatility,
  a fixed-date contract whose observations and payments fall by T has a unique hedge in the stock
  if its total discounted payoff is square-integrable. Its initial cost is the contract value.
  For the European call the holding agrees with Φ(d₁) almost everywhere for the stock's bracket
  measure. An autocall redeems at the first scheduled barrier hit or at maturity.
- **Trees and the limit.** Cox–Ross–Rubinstein converges to Black–Scholes: the call price, the
  American put price with the premium for early exercise, and by Donsker's invariance principle the
  law of the whole path of the log-price.
- **The smile.** An exact polynomial-sign certificate for butterfly-free raw SVI; calendar
  arbitrage as monotone total variance; Dupire's equation in the sense of distributions, with no
  smoothness assumed of the call surface.
- **The American put.** Its exercise boundary is convex in time to expiry for 0 ≤ q ≤ r, an open
  question settled here by Robert Martin's proof.
- **Jumps and rates.** Merton's jump-diffusion price derived from a model whose price process solves
  `dS = S₋ dX`, as a series and by Fourier inversion; Vasicek, Hull–White and Cox–Ingersoll–Ross
  bonds, Jamshidian's bond options, swaptions under the annuity measure; the Heath–Jarrow–Morton
  drift condition for regular models with one Brownian motion.
- **[Discounted cash flow (DCF) valuation.](MathFinLib/Pricing/DCF/README.md)** Conditions under which
  discounting expected cash flows at the appropriate costs of capital yields the same firm value
  as risk-neutral valuation, including the APV, FTE, TCF and WACC approaches.
- **Risk, insurance and choice.** A coherent risk measure on bounded losses with the Fatou
  property is the supremum of expected losses over a family of probability laws. If the surplus X of an insurer has
  right-continuous paths and e^(−γX) is a supermartingale for some γ ≥ 0, ruin from the capital u has
  probability at most e^(−γu); Lundberg's inequality for a random walk is a case. The von Neumann–Morgenstern theorem on finitely many outcomes.
- **Markov chains.** The strong Markov property and the recurrence criterion on a countable state
  space. A nonempty finite irreducible chain has a unique stationary distribution, and its time
  averages converge to the stationary mean almost surely and in mean square. With aperiodicity, its
  transition probabilities converge to that distribution.

## How it is kept honest

- **Every entry has a status**, and only `full` and `library_wrapper` entries may be cited as the
  named theorem. Each entry also publishes, beside its description, what it leaves out.
- **Reduced cores.** Nineteen of the results prove less than the theorem they are named after.
  The [coverage table](docs/coverage.md#remaining-reduced-cores) lists the missing conclusions
  and assumptions for every one.
- **Known gaps.** Girsanov is proved for predictable θ under Novikov's condition at the horizon.
  The martingale property of the density process is still open in that generality.
  A formula for the integrand of a general Brownian claim remains open
  (Clark–Ocone, [#886](https://github.com/formal-applied-math/mathfinlib/issues/886)).
  In continuous time the [first fundamental theorem](docs/ftap.md) covers finitely many
  semimartingale prices with jumps, on a finite horizon. If the jumps are not locally bounded, the
  pricing laws make the prices σ-martingales. The second theorem and the
  optional decomposition hold for the same prices. The [finite-family Itô
  formula](docs/coverage.md#local-brownian-integrals) allows a random start and predictable
  coefficients without global bounds, and functions with one continuous time derivative and two
  continuous space derivatives on an open set of times and states.
- **Below the elaborator.** Axiom pins on every constant the corpus cites, a comparator check of
  the [Palomar](docs/palomar.md) statements, and a monthly `leanchecker` replay of every module.
  BrownianMotion has `sorry`s of its own; the pins show that no cited theorem depends on one.
  Outside the library, `sorry` appears on purpose in the Comparator challenges under
  [`Palomar/`](Palomar) and [`Catedra/`](Catedra), and in the open statements under
  [`MathFinLibFrontier/`](MathFinLibFrontier).

## How the library is organized

Financial mathematics has one economic object, a price system: positions in a market and the set
of pricing measures that price them. Its deep theorems are three dualities of that set: with
trading gains (valuation), with the positions a risk measure accepts (risk), and with the positions
an investor prefers (choice). The library is one tree: probability at the roots, the price system
as the trunk, valuation, choice and risk as the limbs, with the model families as a second axis.
Contracts are terms of their own language, priced by any model.

The [program tree](https://formal-applied-math.github.io/mathfinlib/tree.html) draws it, with
what is proved and what is stated next. [`docs/organization.md`](docs/organization.md) gives the
account; one file, [`docs/taxonomy.toml`](docs/taxonomy.toml), drives the directories, the
[blueprint](docs/blueprint.md), the issue labels and the site.

## Where to start

- **To read.** The [documentation site](https://formal-applied-math.github.io/mathfinlib/), with
  a page for every module and a search over every declaration; nothing to install.
- **To learn Lean through the library.** The [beginners' manual](docs/beginners-manual.md), with
  checked exercises, and worked [applications](MathFinLibExamples/Applications), from a capped call to a
  chain-ladder reserve.
- **To do research.** The [open problems](docs/research-problems/README.md) of the field, each with a
  precise statement and dated sources, and the blueprint's frontier.
- **To contribute.** [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`docs/onboarding.md`](docs/onboarding.md).
- **For agents.** [`AGENTS.md`](AGENTS.md), the site's
  [`llms.txt`](https://formal-applied-math.github.io/mathfinlib/llms.txt), and the corpus as a
  [Hugging Face dataset](https://huggingface.co/datasets/formal-applied-math/mathfinlib-theorems).

## Building and using

```bash
git clone https://github.com/formal-applied-math/mathfinlib.git
cd mathfinlib
lake exe cache get   # prebuilt Mathlib
lake build           # checks every proof
```

To depend on it, add to your `lakefile.toml`, with a `lean-toolchain` matching the library's:

```toml
[[require]]
name = "MathFinLib"
git = "https://github.com/formal-applied-math/mathfinlib"
rev = "v4.0.0"
```

and `import MathFinLib`. [`scripts/reproduce.sh`](scripts/reproduce.sh) reproduces a release's claims
from its tag; [`docs/README.md`](docs/README.md) indexes the rest of the documentation.

For upgrades from v3, see [Upgrading to v4](docs/migration-v4.md), and from v2 the
[MathFinLib migration guide](docs/migration-v3.md).

## Contributors

<p>
  <a href="https://github.com/raphaelrrcoelho"><img src="https://github.com/raphaelrrcoelho.png?size=88" width="44" height="44" alt="Raphael Coelho (maintainer)" title="Raphael Coelho (maintainer)"></a>
  <a href="https://github.com/Code-yD"><img src="https://github.com/Code-yD.png?size=88" width="44" height="44" alt="Code-yD" title="Code-yD"></a>
  <a href="https://github.com/andreasloe"><img src="https://github.com/andreasloe.png?size=88" width="44" height="44" alt="Andreas Löffler" title="Andreas Löffler"></a>
  <a href="https://github.com/IvyXRobotics"><img src="https://github.com/IvyXRobotics.png?size=88" width="44" height="44" alt="Huishu Xue" title="Huishu Xue"></a>
  <a href="https://github.com/GgMacroFinance-dotcom"><img src="https://github.com/GgMacroFinance-dotcom.png?size=88" width="44" height="44" alt="Granville Gu" title="Granville Gu"></a>
  <a href="https://github.com/BboyGT"><img src="https://github.com/BboyGT.png?size=88" width="44" height="44" alt="Godstime Aburu" title="Godstime Aburu"></a>
  <a href="https://github.com/abenenson"><img src="https://github.com/abenenson.png?size=88" width="44" height="44" alt="Adam Benenson" title="Adam Benenson"></a>
  <a href="https://github.com/oxarbitrage"><img src="https://github.com/oxarbitrage.png?size=88" width="44" height="44" alt="Alfredo Garcia" title="Alfredo Garcia"></a>
  <a href="https://github.com/ProfitChef"><img src="https://github.com/ProfitChef.png?size=88" width="44" height="44" alt="Pavel Gusev" title="Pavel Gusev"></a>
  <a href="https://github.com/robertmartin8"><img src="https://github.com/robertmartin8.png?size=88" width="44" height="44" alt="Robert Martin" title="Robert Martin"></a>
  <a href="https://github.com/anoopmenon9"><img src="https://github.com/anoopmenon9.png?size=88" width="44" height="44" alt="Anoop R. Menon" title="Anoop R. Menon"></a>
  <a href="https://github.com/kernelpanic888"><img src="https://github.com/kernelpanic888.png?size=88" width="44" height="44" alt="Aleksey Salkutsan" title="Aleksey Salkutsan"></a>
  <a href="https://github.com/mertunsall"><img src="https://github.com/mertunsall.png?size=88" width="44" height="44" alt="Mert Unsal" title="Mert Unsal"></a>
  <a href="https://github.com/WorldianAI"><img src="https://github.com/WorldianAI.png?size=88" width="44" height="44" alt="WorldianAI" title="WorldianAI"></a>
  <a href="https://github.com/leafyoung"><img src="https://github.com/leafyoung.png?size=88" width="44" height="44" alt="Yang Ye" title="Yang Ye"></a>
  <a href="https://github.com/akiezun"><img src="https://github.com/akiezun.png?size=88" width="44" height="44" alt="Adam Kiezun" title="Adam Kiezun"></a>
  <a href="https://github.com/axknxla"><img src="https://github.com/axknxla.png?size=88" width="44" height="44" alt="axknxla" title="axknxla"></a>
</p>

Raphael Coelho maintains the library. What each contributor did is in the
[contribution notes](docs/contributors.md).

## Citation and acknowledgements

Cite the library paper, [arXiv:2606.01356](https://arxiv.org/abs/2606.01356), or the software
through the Zenodo DOI [10.5281/zenodo.20477781](https://doi.org/10.5281/zenodo.20477781), which
resolves to the latest release; both are in [`CITATION.cff`](CITATION.cff).
The library, FTAP and Itô calculus manuscripts are maintained on the
[papers branch](https://github.com/formal-applied-math/mathfinlib/tree/papers/library-v4/papers).

The library depends on Mathlib and on BrownianMotion, the formalization of Brownian motion and
stochastic integration led by Rémy Degenne. The stochastic-processes part of the corpus follows
Yuri F. Saporito's *Stochastic Processes*. The contract language takes its design ideas, but no
code, from Paul Bilokon's *The Contract Is Not the Model* (2026), and the survival models draw on
Yosuke Ito's Archive of Formal Proofs entry on actuarial mathematics
([`docs/sources.md`](docs/sources.md)).

Apache 2.0. See [`LICENSE`](LICENSE).
