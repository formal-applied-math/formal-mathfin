# Roadmap — strategy

This file states where the library is going and why. It is kept short and current. The phase log
of how it got here, from May 2026 on, is [`archive/roadmap-history.md`](archive/roadmap-history.md);
the live backlog is the issue tracker, indexed in [`status.md`](status.md).

## What the library is for

A place to learn, use and extend mathematical finance in Lean, on Mathlib and Degenne's
BrownianMotion and nothing else, organized as the field organizes itself
([`organization.md`](organization.md)): one object, a price system; three questions asked of it,
valuation, risk and choice; the model families as a second axis; probability and statistics as
the tools. A result is worth adding when it turns a hypothesis somewhere in the library into a
theorem, or when it connects two parts of the library that were apart.

What the library is not trying to be: the largest theorem count, or a catalogue of closed forms.

## Depth before breadth

The leverage is on the spine: Itô's formula, Girsanov's theorem, the fundamental theorems of asset
pricing, martingale representation. Results there compound. Each one turns hypotheses elsewhere
into theorems: `BSCallHyp` stopped being an axiom when the risk-neutral measure was constructed,
and a hedge became a holding in the price once the integral against the price existed. A new
closed form on its own does not move the library, and the review panel reads a run of them as
drift. Breadth is still welcome, but only on the terms below.

## How breadth is admitted

Every module connects to the library (`tests/test_architecture.py`):

* It stands on the library's objects. There is one normal law (`Phi`, `PhiInv`, `quantile`), one
  `valueAtRisk`, one Black–Scholes call price `bsCallPrice`, one numéraire, one bond lemma. Where a new area has
  its own encoding of an existing object, the two are proved equal.
* A formula the library can derive is derived, not posited. A cost-of-carry forward comes from
  `forward_price_from_no_arbitrage`; a bond price comes from a pricing measure the library
  constructs.
* A module is imported by another module or cited by a corpus entry. A result that nothing uses
  and nothing cites is a claim nobody checks.
* Imports follow the layers of [`architecture.md`](architecture.md), and a join lives in the module
  that consumes it.

Satellites such as market making, DeFi mechanics and the machine-learning utilities of López de
Prado are integrated by bridges, not fenced off. A satellite that cannot be bridged honestly is a
sign it does not belong yet. That is a conversation with the maintainer, not a module.

## Direction

The next rungs, each carried by an open issue; the blueprint's
[frontier](glossary.md#frontier) states them as results.

* **The spine's open seams.** Clark–Ocone ([#886](https://github.com/formal-applied-math/mathfinlib/issues/886)),
  and the bridges between the Wiener and Itô integrals ([#366](https://github.com/formal-applied-math/mathfinlib/issues/366), partly blocked on Doob–Meyer
  upstream).
* **Continuous trading.** [Both fundamental theorems](ftap.md) hold for continuous paths, with
  limits of localized gains and, for finitely many prices, with vector stochastic integrals. The
  same argument shows that all Black–Scholes pricing measures agree on terminal events
  ([#607](https://github.com/formal-applied-math/mathfinlib/issues/607)). Both theorems, the
  superhedging duality and the optional decomposition also hold for finitely many semimartingales
  with jumps, with σ-martingale laws if the jumps are not locally bounded. A next step is an
  infinite horizon.
* **Interest rates.** The Heath–Jarrow–Morton drift condition is proved for regular models with one
  driver, and the CMS convexity adjustment in the linear terminal swap-rate model. Next are several
  drivers, the change from the physical to a pricing measure, the equation of the short rate and the
  Musiela parametrization ([#138](https://github.com/formal-applied-math/mathfinlib/issues/138);
  [`hjm-program.md`](hjm-program.md#what-is-open)).
* **Jumps.** The compound-Poisson jump-diffusion ([#305](https://github.com/formal-applied-math/mathfinlib/issues/305))
  is in the library with càdlàg paths (`exists_jumpDiffusionDrivers`), and its price solves
  `dS = S₋ dX` (`JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral`). With random
  coefficients it satisfies the Itô–Lévy formula and, for a bounded `σ`, a bounded `f'` and a bounded
  jump term, solves the martingale problem of its generator
  (`JumpDiffusionDrivers.ito_levy_formula_jumps`, `JumpDiffusionDrivers.martingale_generator`); the
  general form covers infinitely many jumps of finite variation (`IsItoLevyProcess.ito_levy_formula`). Next is
  the pricing PIDE ([#133](https://github.com/formal-applied-math/mathfinlib/issues/133)). The formula
  with compensated small jumps is open.
* **Coherence.** The [pricing trunk](architecture.md#the-pricing-trunk) now connects each
  price in the audited inventory to the shared pricing functional. Connect corpus results to
  proved nodes and add the intermediate theorems that shorten their dependency paths.

## What the literature says (2026-11-26)

The [literature atlas](specs/2026-11-25-literature-atlas-design.md) placed 22,059 of 24,505 corpus
papers in the taxonomy's cells, then compared each cell's share of the field with its share of the
library's corpus entries. The program tree's Literature layer draws it; `docs/atlas.json` holds the
numbers. The three largest gaps are below. The classifier finds 73–80% of each cell's labelled
papers, so these three are well measured.

* **Collective risk theory** (`risk/insurance`): 9.8% of the field, 0.5% of the library (4
  entries, no proved node). The field rests on ruin theory: Gerber's *Introduction to
  Mathematical Risk Theory*, the Gerber–Shiu *time value of ruin*, Grandell and Rolski et al.
* **Dynamic choice** (`choice/dynamic`): 8.0% of the field, 0.9% of the library (8 entries, one
  proved node). It rests on Merton's continuous-time portfolio problem (1969, 1971),
  Kramkov–Schachermayer's utility maximisation in incomplete markets, and Fleming–Soner's
  controlled Markov processes. Since this count, Merton's problem without consumption and the
  verification theorem behind it are proved (`thm:merton-adapted-strategies`,
  `thm:hjb-verification`; 2026-12-23), and the verification theorem on an infinite horizon
  (`thm:hjb-verification-infinite-horizon`; 2026-12-25).
* **Market microstructure** (`choice/trading`): 6.7% of the field, 1.2% of the library (11
  entries, three proved nodes). It rests on Almgren–Chriss optimal execution, Kyle's insider
  trading model and Avellaneda–Stoikov market making.

Depth before breadth still decides what is built. Each of the three cells now has a road: planned
results on the blueprint's frontier that build on one another and start from something proved. Every
one of them has an issue with its statement, its sources and what has been checked. A cell can also
be dense for empirical work the library does not formalise.

## Three roads (2026-12-23)

An arrow means that the second result is proved with the first.

**Ruin and dividends.** Starts from the Cramér–Lundberg surplus and the bound on its ruin probability.

* The exact ruin probability: `thm:ruin-geometric-sum` → `thm:cramer-ruin-asymptotics` and, for
  heavy tails, `thm:subexponential-ruin`.
* Scale functions: `def:scale-function` → `thm:scale-function-exit` → `thm:dividend-barrier-levy`.
* Dividends: `thm:dividend-barrier-brownian` → `thm:dividend-capital-injection`.
* Contracts and risk sharing: `thm:deductible-optimal`, `thm:pareto-risk-sharing`.

**Portfolio choice over time.** Starts from Merton's problem without consumption and the verification
theorem.

* Consumption and an infinite horizon: `thm:hjb-verification-infinite-horizon` →
  `thm:merton-consumption` → `thm:davis-norman`, the first one proved.
* Duality: `def:utility-conjugate` → `thm:abstract-utility-duality` → `thm:kramkov-schachermayer`,
  and → `thm:robust-utility-duality`, all four proved. The same abstract theorem gives
  `thm:transaction-cost-duality`.
* Exponential utility: `thm:minimal-entropy-martingale-measure` → `thm:exponential-entropy-duality`
  → `thm:indifference-price-superhedging-limit`, all three proved.
* Backward equations: `thm:bsde-lipschitz` → `thm:bsde-comparison`, and `thm:bsde-quadratic` →
  `thm:exponential-utility-constraints`, all four proved.
* Preferences that change over time: `def:equilibrium-control` → `thm:mean-variance-equilibrium`.

**Trading.** Starts from the discrete optimum of Almgren and Chriss, the propagator criterion, Kyle's
auctions and the Poisson random measure.

* Execution: `thm:almgren-chriss-continuous` → `thm:cara-liquidation-deterministic`.
* Informed trading: `def:brownian-bridge` → `thm:back-equilibrium`.
* Market making: `def:controlled-intensity` → `thm:verification-controlled-jumps` →
  `thm:avellaneda-stoikov-solution` → `thm:market-making-stationary-quotes`.
* Order flow: `def:hawkes-process` → `thm:hawkes-nearly-unstable`.

Some planned results stood alone because a definition or a theorem below them was missing. Those are
on the frontier too: the tails of random sums and perpetuities. The integral of integrands that are
not locally bounded, the optional decomposition for continuous prices, Donsker's theorem, the
derivative of a solution in its starting point, the Malliavin derivative on Brownian paths, and
viscosity solutions with their comparison theorem were among them and are proved
(`def:stochastic-integral-general`, `thm:optional-decomposition-continuous`,
`thm:donsker-invariance`, `thm:sde-flow-derivative`, `def:malliavin-derivative`,
`def:viscosity-solution`, `thm:hjb-viscosity-comparison`).

## Four more roads (2026-12-25)

Seventy planned results, each with a statement checked against its source or derived again, and an
issue that says what is there and what is missing. An arrow means that the second result is proved
with the first.

**Insurance.** Starts from the reserves, the Cox construction of a lifetime and the layers of a
reinsurance contract.

* Reinsurance and retirement as control problems: `thm:excess-of-loss-optimal`,
  `thm:lifetime-ruin-investment`, `thm:merton-life-insurance`.
* Between insurers: `thm:reinsurance-layers` → `thm:bowley-reinsurance`, and
  `thm:conditional-mean-sharing`.
* Premiums, reserves and lifetimes: `thm:additive-premium-principles`, `thm:exact-credibility`,
  `thm:chain-ladder-poisson-likelihood`, `thm:forward-mortality-drift`, `thm:optimal-tontine`.
* Liabilities in a market: `thm:risk-minimising-payment-processes`,
  `thm:indifference-price-independent-risk`.

**Rates and credit.** Starts from the drift condition of forward rates and the Cox default time.

* What forces a model: `thm:affine-term-structure-necessary`, `thm:nelson-siegel-inconsistent`,
  `thm:long-rates-never-fall`, `thm:positive-rates-potential`.
* Existence: `thm:affine-diffusion-canonical`, `thm:hjmm-existence`.
* A general default time: `thm:hazard-process-pricing` → `thm:immersion-hypothesis` →
  `thm:default-density`, and → `thm:incomplete-information-intensity`.
* Many names: `thm:granular-portfolio`, `thm:default-clustering-limit`,
  `thm:eisenberg-noe-clearing`.

**Volatility and exercise.** Starts from Heston's characteristic function, the American put and the
embedding of laws in Brownian motion.

* Rough and explosive volatility: `thm:stochastic-volterra-existence` → `thm:rough-heston-cf`, and
  `thm:stochastic-vol-martingality`, `thm:heston-moment-explosion`.
* American claims in continuous time: `thm:snell-envelope-continuous` →
  `thm:american-superhedging-duality` → `thm:american-put-superhedging-price`, and
  `thm:american-obstacle-viscosity`.
* Bounds from the law at maturity: `thm:azema-yor-lookback-bound`,
  `thm:root-rost-variance-bound`. The duality for marginals at several dates is proved
  (`thm:martingale-transport-duality`).
* Simulation: `thm:euler-maruyama-rates`, `thm:bismut-elworthy-li`,
  `thm:binomial-american-put-rate`.

**Risk, statistics and portfolios.** Starts from convex risk measures, the central limit theorem and
the integral against a semimartingale.

* What the axioms force: `thm:law-invariant-fatou` → `thm:kusuoka` →
  `thm:coherent-elicitable-expectile`, and `thm:schmeidler-representation`.
* Extremes: `def:regular-variation` → `thm:fisher-tippett-gnedenko` →
  `thm:pickands-balkema-de-haan`, and → `thm:hill-estimator`.
* Volatility from data: `thm:realised-variance-clt` → `thm:realised-variance-two-scales`.
* Portfolios without a model: `thm:functionally-generated-portfolios` →
  `thm:relative-arbitrage-volatility`, and `thm:universal-portfolio`.

One more closes a gap in the control part: `thm:hjb-value-viscosity`, the value function as the
viscosity solution of its equation, where the verification theorem needs a smooth one.

## Portfolio choice, from the papers (2026-12-25)

The roads above came from textbooks and from the best-known papers. This part was read the other
way round: the stated theorems of the 342 arXiv papers on dynamic portfolio choice whose text the
corpus has, sorted into families, and each family compared with what the library has or plans. What
was missing is 68 planned results in 55 issues. Papers that vary a result already planned are listed
in the issue of that result. An arrow means that the second result is proved with the first.

* Duality beyond nonnegative wealth and one date: `thm:utility-duality-bounded-endowment`,
  `thm:utility-duality-whole-line`, `thm:consumption-investment-duality` →
  `thm:opportunity-process`, `thm:utility-maximisation-stability`.
* A stochastic factor and long horizons: `thm:power-utility-distortion`,
  `thm:long-run-power-utility`, `thm:portfolio-turnpike`, `thm:long-run-outperformance`,
  `def:forward-performance` → `thm:time-monotone-forward-performance`.
* What the investor knows: `thm:innovation-brownian-motion` → `thm:kalman-bucy-drift-filter` and
  `thm:wonham-filter`; `thm:jacod-initial-enlargement` → `thm:insider-log-utility`.
* What the investor fears or likes: `thm:robust-merton-saddle-point`, `def:prospect-theory-value` →
  `thm:prospect-theory-well-posedness`, `thm:epstein-zin-utility` → `thm:epstein-zin-merton`.
* Constraints: `thm:mean-variance-cone`, `thm:mean-variance-no-bankruptcy`,
  `thm:power-utility-constraints`, and the maximum principle, `thm:stochastic-maximum-principle`.
* Preferences that change over time: `thm:extended-hjb-verification` →
  `thm:non-exponential-discounting-merton`.
* Costs: `thm:singular-tracking-band` → `thm:small-cost-consumption-expansion`,
  `thm:small-cost-cara-ito-price`, `thm:small-price-impact-tracking`.
* Pushing, switching and stopping: `thm:singular-verification`, `thm:reflected-bsde` →
  `thm:optimal-switching`, and `def:irreversible-investment-problem` →
  `thm:irreversible-investment-first-order` → `thm:irreversible-investment-base-capacity`.

## Six more areas, from the papers (2026-12-25)

The same reading for the 625 arXiv papers on volatility models, no-arbitrage, general pricing,
American options, risk measures and trading: 159 planned results in 130 issues. Papers that vary a
planned result are listed in its issue; more general forms of theorems already proved are in five
issues of their own, one for each area.

* The smile at its edges: `def:large-deviation-principle` → `thm:freidlin-wentzell` →
  `thm:short-maturity-stochastic-vol`, `thm:rough-volatility-short-time-ldp` →
  `thm:short-maturity-atm-skew`; `thm:gartner-ellis` → `thm:long-maturity-smile`; all through
  `thm:implied-vol-price-asymptotics`.
* Volatility models: `thm:stochastic-volatility-mixing`, `thm:option-price-decomposition`,
  `thm:fast-mean-reversion-price`, `thm:hawkes-rough-heston-limit`,
  `thm:affine-sv-moment-explosion`.
* Between arbitrage and none: `def:no-arbitrage-first-kind` →
  `thm:nupbr-sigma-martingale-deflator` → `thm:numeraire-portfolio-existence`,
  `thm:absolutely-continuous-change-arbitrage`; with a random time,
  `thm:jeulin-progressive-enlargement` → `thm:nupbr-before-random-time`,
  `thm:honest-time-arbitrage`; with infinitely many assets, `thm:large-market-contiguity` and
  `thm:large-market-ftap`; without short sales, `thm:short-sale-ftap`.
* Costs in the fundamental theorem: `def:convex-trading-costs` → `thm:convex-cost-ftap`,
  `thm:convex-cost-superhedging`; `thm:bid-ask-ftap` → `thm:bid-ask-second-kind`;
  `def:conditional-full-support` → `thm:sticky-consistent-price-system`,
  `thm:fixed-cost-buy-and-hold`.
* Pricing without one model: `thm:robust-ftap-nondominated`,
  `thm:pointwise-superhedging-duality` → `thm:pointwise-ftap`,
  `thm:pathwise-superhedging-duality`, `thm:skorokhod-embedding-duality`,
  `thm:uncertain-volatility-superhedging`.
* Incomplete markets: `thm:good-deal-bounds`, `thm:indifference-price-nontraded-asset` →
  `thm:large-position-indifference-price`, `thm:facelift-superreplication`.
* Stopping: `thm:diffusion-stopping-concave-majorant`, `thm:levy-perpetual-stopping`,
  `thm:dynkin-game-value` → `thm:binomial-game-option`, `thm:multiple-stopping-snell` →
  `thm:multiple-stopping-dual`, `thm:lower-snell-envelope`.
* Risk functionals: `thm:lebesgue-property` → `thm:inf-convolution-penalty`,
  `thm:monotone-convex-continuity` → `thm:law-invariant-lp-continuity`,
  `def:utility-shortfall-risk` → `thm:convex-level-sets-shortfall`,
  `thm:comonotone-additive-coherent-risk`, `thm:osband-principle`.
* Capital, time and systems: `def:capital-requirement` → `thm:capital-requirement-duality`,
  `def:set-valued-risk-measure` → `thm:multiportfolio-time-consistency`,
  `thm:systemic-risk-aggregation` → `thm:systemic-risk-duality`,
  `thm:markov-risk-dynamic-programming`.
* Execution: `thm:impact-game-equilibrium` → `thm:impact-game-continuous-time`,
  `thm:execution-time-varying-resilience`, `thm:execution-with-price-drift`,
  `thm:dark-pool-liquidation`, `thm:trade-crowding-mean-field`.
* The order book and the informed trader: `thm:queue-depletion-time`,
  `thm:price-limit-markov-renewal`, `thm:order-book-ergodicity`,
  `def:multivariate-hawkes-process` → `thm:hawkes-covariance`, `thm:hawkes-limit-theorems`,
  `thm:kyle-dynamic-information`, `thm:glosten-milgrom-insider-equilibrium`.

## Transport and the stability of model-free bounds (2026-12-26)

The duality for marginals at several dates (`thm:martingale-transport-duality`) gives the price
bounds when the calls are known exactly. Two planned results say what happens around it. An arrow
means that the second result is proved with the first.

* Slightly wrong call prices: `thm:martingale-transport-stability`, on the line. In two or more
  dimensions the statement is false (Brückerhoff and Juillet, arXiv:2101.06964).
* A slightly wrong model: a distance between laws of price paths that respects what is known at each
  date bounds the change of the hedging error, for finitely many dates
  (`thm:adapted-wasserstein-hedging`, proved). It adds up the differences of the prices, so the bound
  gets worse with more trading dates. `thm:adapted-wasserstein-semimartingale` is the version that
  compares martingale parts by their quadratic variation and holds in continuous time.
* Costs that depend on the conditional law of the next price: existence and duality are proved
  (`thm:weak-transport-duality`). They give the martingale with given laws at two dates
  that has the greatest mean exposure `E ∫ σ dt` to a Brownian motion
  (`thm:bass-martingale`, proved).

## What stays out

Results that need mathematics Mathlib or BrownianMotion does not yet have, and that the library
should not build for itself, are labelled `status:blocked-upstream`. The label is for the exception:
a missing definition that the library can write down is planned here instead, as the noncentral
chi-squared law was for the CEV price. [`upstreaming.md`](upstreaming.md) logs what the library
contributes back. The library depends on Mathlib and BrownianMotion only. A third dependency is a
decision for the maintainer, not a convenience.
