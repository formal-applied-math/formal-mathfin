# Asset pricing, completeness and superhedging

A pricing law specifies what discounted payoffs are worth. Completeness asks which of
those payoffs a trader can generate. The answer depends on the information, the dates
when trading is allowed and the restrictions on losses.

## Choosing the theorem

| Setting | Start here |
|---|---|
| A finite state space and one period | [Superhedging](../MathFinLib/Risk/Superhedging.lean) gives the coherent risk measure and its dual probability vectors. |
| One period, arbitrary probability space, an investor with a utility on the real line | [OnePeriodUtility](../MathFinLib/Pricing/FTAP/OnePeriodUtility.lean) shows that for a utility bounded above an optimal portfolio exists exactly when there is no arbitrage. It also gives a condition under which marginal utility at the optimal wealth is a pricing density. |
| Finitely many assets and dates, arbitrary probability space, superhedging | Without arbitrage, [GeneralSuperhedging](../MathFinLib/Pricing/FTAP/GeneralSuperhedging.lean) shows that the infimum of the constant capitals that superhedge a nonnegative claim is the supremum of its prices under the equivalent martingale measures, attained when that is finite. [OptionalDecomposition](../MathFinLib/Risk/OptionalDecomposition.lean) writes every process that is a supermartingale under all of them as its initial value plus trading gains less an adapted increasing process. |
| A finite-state market on a trading grid | [SuperhedgingOnGrid](../MathFinLib/Risk/SuperhedgingOnGrid.lean) relates those bounds to pricing measures on the grid. |
| Finitely many dates, arbitrary probability space | [MartingaleRepresentation](../MathFinLib/Pricing/FTAP/MartingaleRepresentation.lean) gives the second theorem for bounded predictable positions. |
| A Brownian driver, square-integrable claims and Itô hedges | [MarketCompleteness](../MathFinLib/Pricing/MarketCompleteness.lean) gives replication, superreplication and uniqueness under `PricesGainsAtZero`. |
| As many driftless assets as Brownian drivers, claims that are only integrable | [IntegrableClaimCompleteness](../MathFinLib/Pricing/IntegrableClaimCompleteness.lean) gives a self-financing hedge whose value is a martingale. It is unique among such hedges. |
| A family of martingales driven by one Brownian motion | [BrownianCompleteness](../MathFinLib/Pricing/FTAP/Continuous/BrownianCompleteness.lean) tests uniqueness and spanning. [BrownianClaim](../MathFinLib/Pricing/FTAP/Continuous/BrownianClaim.lean) tests replication at a proposed price. |
| Continuous adapted prices, trading by localized gains and their limits | [LocalizedGains](../MathFinLib/Pricing/FTAP/Continuous/LocalizedGains.lean) gives the first theorem and [ExactReplication](../MathFinLib/Pricing/FTAP/Continuous/ExactReplication.lean) the second. For finitely many prices [IntegralCompleteness](../MathFinLib/Pricing/FTAP/Continuous/IntegralCompleteness.lean) writes the replicating gain as one vector stochastic integral, and [OptionalDecomposition](../MathFinLib/Pricing/FTAP/Continuous/OptionalDecomposition.lean) gives the decomposition of supermartingales. |
| Finitely many semimartingale prices, possibly with jumps, and admissible vector stochastic integrals | [DelbaenSchachermayer](../MathFinLib/Pricing/FTAP/Continuous/DelbaenSchachermayer.lean) and, for σ-martingale laws, [SigmaMartingaleLaw](../MathFinLib/Pricing/FTAP/Continuous/SigmaMartingaleLaw.lean) give the first theorem and the superhedging duality ([JumpSuperhedging](../MathFinLib/Pricing/FTAP/Continuous/JumpSuperhedging.lean)), [CompletenessJumps](../MathFinLib/Pricing/FTAP/Continuous/CompletenessJumps.lean) the second theorem, and [OptionalDecompositionJumps](../MathFinLib/Pricing/FTAP/Continuous/OptionalDecompositionJumps.lean) the decomposition of supermartingales. |
| An investor with an Inada utility on the positive half-line, with finitely many dates, continuous prices, or locally bounded prices with jumps | [MarketUtilityDuality](../MathFinLib/Choice/Utility/MarketUtilityDuality.lean) gives, for asymptotic elasticity below one and a finite value, the optimal terminal wealth and the dual optimiser, which need not be the density of a law. |

The discrete and continuous results both compare laws on observable events. If the
sample space also records information revealed *after* maturity, two measures can price
every terminal claim identically and still differ on those later events. The Lean
expression `Q.trim (M.𝓕.le T)` restricts `Q` to the market information at `T`.

## Finitely many trading dates

For adapted prices in a finite-dimensional real inner product space,
`MathFinLib.noArbitrage_iff_exists_isEMM` gives the first theorem on a general probability
space. The [second theorem](../MathFinLib/Pricing/FTAP/MartingaleRepresentation.lean),
`MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM`, says that
no arbitrage and completeness together are equivalent to existence of exactly one
terminal law induced by an equivalent martingale measure. When the terminal information
is the ambient σ-algebra, `noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM`
compares the full measures.

Suppose the terminal law is unique. With `d` price coordinates and `N` trading steps,
each real terminal observation has a law with at most `(d + 1) ^ N` support points. A bounded perturbation of the pricing law would separate any missing
direction. Hence cash and the next price increments span each new layer of information.
Counting the resulting spanning family gives the support bound. Truncating a measurable
payoff outside its finite support then gives a bounded predictable hedge for that payoff,
even when no bound was assumed.

[GridCompleteness](../MathFinLib/Pricing/FTAP/GridCompleteness.lean) applies this to the
deflated asset vector and the sampled filtration of a `Market` with finitely many
assets and a finite reference measure. Suppose the grid is complete and the original
market has a pricing measure through the last date. For every measurable payoff of the
terminal asset vector, `IsPricingMeasure.replicates_terminalClaim_onGrid` gives an
integrable discounted payoff and a bounded predictable hedge at `Market.price`.

## Continuous trading

The reference law is a probability. The price family can be infinite. Its coordinates
are real, adapted and continuous on a compact, densely ordered, second-countable time
interval. The `Market` specialization uses `Set.Icc 0 T` and the prices `M.deflated`.
Open `MathFinLib.Market` for the interval order instances.

1. [Elementary gains](../MathFinLib/Pricing/FTAP/Continuous/SimpleGains.lean) start from
   price increments. They allow finite linear combinations, stopping and bounded
   positions chosen with the information available at a deterministic date. Each
   price is first stopped at integer exit levels. An exit at the initial date gives
   zero for that stopped coordinate.
2. A claim is [covered](../MathFinLib/Pricing/FTAP/Continuous/AdmissibleLimit.lean) at
   cost `a` when a sequence of gains with a common lower bound has terminal lower
   limit at least the claim minus `a`, almost surely. The sequence must be Cauchy in
   probability uniformly over time and under all predictable transforms on finite
   grids with positions of absolute value at most one.
3. [An admissible gain](../MathFinLib/Pricing/FTAP/Continuous/AdmissibleValue.lean) is an
   adapted process starting at zero realized by such a sequence with almost sure
   uniform convergence. Coverage is equivalent to having an admissible gain that
   dominates the net payoff at maturity. Under every equivalent local martingale
   law the gain is a supermartingale.
4. [Bounded replication](../MathFinLib/Pricing/FTAP/Continuous/BoundedHedge.lean)
   requires exact terminal delivery and a common two-sided bound on the approximating
   gains. The bound concerns wealth. On a finite trading grid the bound in
   `IsCompleteMarket` concerns positions.

**First theorem.** No free lunch with vanishing risk (NFLVR) means the norm closure in
`L∞` of bounded claims covered for free contains no nonzero nonnegative claim.
`ProbabilityTheory.exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk`
identifies this condition with existence of a globally equivalent local martingale
law. The proof obtains the weak-star closure needed for separation from the loss
bound, switching strategies and lower-bounded limits.

**Second theorem.** Under NFLVR the equivalent local martingale laws agree on a
chosen σ-algebra precisely when every bounded claim measurable there admits bounded
replication from some initial capital. The [extreme point criterion](../MathFinLib/Pricing/FTAP/Continuous/ExtremePricingLaw.lean)
tests density of cash and elementary trading gains in `L¹(Q)`. Even a single extreme
point implies uniqueness of the full equivalent law.

A [test for one bounded claim](../MathFinLib/Pricing/FTAP/Continuous/LawUniqueness.lean)
starts with one equivalent local martingale law `Q`. Its price is a bounded replication
cost exactly when the other such laws `R ≤ 2 • Q` agree on that claim. A separating
functional produces a bounded change of law when the trading span misses the claim.
In the other direction, stopping an approximating gain at a floor below the centered
payoff cannot increase the mean absolute error. This converts density under one law
into admissible coverage and then exact replication.

## Bounds and actual prices

* For a bounded claim, [the least superhedging cost](../MathFinLib/Pricing/FTAP/Continuous/TerminalDuality.lean)
  is the supremum of the expectations over equivalent local martingale laws under NFLVR.
  A claim admitting bounded replication has one price. Otherwise the prices fill the open interval between
  their infimum and supremum. The hedge at the upper bound exists even when no pricing
  law attains the bound.
* For [a measurable claim bounded below](../MathFinLib/Pricing/FTAP/Continuous/IntegrableClaims.lean),
  finite superhedgeability under NFLVR is equivalent to integrability under every such
  law. Countable mixtures force a common upper bound on expectations. At an attained
  maximum the hedge delivers the claim exactly. Its gain is a martingale under every
  maximizing law. Suppose the claim is integrable under every equivalent local
  martingale law and two valuations differ. Then [the lower endpoint](../MathFinLib/Pricing/FTAP/Continuous/PriceEndpoints.lean)
  is excluded. The upper endpoint belongs to the interval exactly when the claim lies
  in the closed trading span in `L¹(Q)` for some such law `Q`.
* To test this [upper valuation under one law](../MathFinLib/Pricing/FTAP/Continuous/ValuationTest.lean),
  assume only that the claim is measurable, bounded below and integrable under `Q`.
  Agreement with all equivalent local martingale laws dominated by twice `Q` is
  equivalent to admissible replication at the `Q` price by a gain that is a
  `Q`-martingale. Every equivalent local martingale law `R` then integrates the
  claim and gives `E_R[f] ≤ E_Q[f]`, with equality whenever `R ≤ 2 • Q`.
* [Simultaneous calibration](../MathFinLib/Pricing/FTAP/Continuous/Calibration.lean)
  allows an arbitrary family of bounded static claims. The test takes the Fatou closure
  of claims dominated by elementary gains and finite portfolios of the net static
  payoffs. Absence of a nonzero nonnegative claim there is equivalent to one local
  martingale law realizing all the quoted prices.

`Market.IsPricingMeasure` requires true martingales and equivalence on terminal
information. An almost sure deterministic bound per asset suffices to turn the first
theorem into an existence criterion for those measures. If a true pricing measure is
already available, [the second theorem](../MathFinLib/Pricing/FTAP/Continuous/PricingLaw.lean)
for pricing measures needs no asset bound. An equivalent change of law with bounded
density preserves a right-continuous martingale if it remains a local martingale.

For a [fixed-dated contract](../MathFinLib/Pricing/FTAP/Continuous/AdmissibleHedge.lean)
observed and paid by maturity, the hedged random variable is the aggregate present value
of its payments in time-zero units. With numéraire `N`, a payment at `t` uses the
deflator `N 0 / N t`, whereas the traded prices are `S t / N t`. The hedge delivers
the aggregate at maturity. Under a unique terminal pricing law, integrability and a
lower bound suffice. The wealth process is a martingale. At each fixed date it agrees
almost surely with `M.deflator t * M.priceAt Q t c`, evaluated at the same outcome.

## Brownian price portfolios

Suppose the filtration is generated by a single continuous Brownian motion. Each
traded price is a martingale under the reference probability. Its terminal increment
is a Brownian integral with square-integrable kernel `σ j`. A portfolio holds each
price in its own bracket-weighted `L²` space. For an infinite family of prices,
the terminal gains must converge in `L²` as the finite subsets increase.
Equivalent common martingale laws are equivalent on the ambient σ-algebra and make
each price stopped at maturity a martingale. Uniqueness compares their restrictions
to the information at maturity.

Four questions guide the choice of theorem.

* **Is the market complete?** [BrownianCompleteness](../MathFinLib/Pricing/FTAP/Continuous/BrownianCompleteness.lean)
  proves that the equivalent common martingale law is unique on terminal information
  precisely when the centered part of every square-integrable terminal claim is a
  price portfolio gain. Equivalently, some countable subfamily of the volatilities
  covers the predictable space up to a null set. At almost every point one of the
  selected volatilities must be nonzero. For a single price this is exactly the
  nonvanishing condition. [BrownianPricing](../MathFinLib/Pricing/FTAP/Continuous/BrownianPricing.lean)
  connects the stopped stock's martingale property to `PricesGainsAtZero`.
* **How much of this claim can be hedged?** [BrownianHedge](../MathFinLib/Pricing/FTAP/Continuous/BrownianHedge.lean)
  splits its Brownian kernel into a part supported by the assets and a residual
  whose product with each volatility vanishes almost everywhere. The claim's mean
  and the attainable part minimize expected squared error. The error is the squared
  norm of the residual kernel. The terminal gain is unique in `L²` even when several
  portfolios generate it.
* **Is this price a replication cost?** [BrownianClaim](../MathFinLib/Pricing/FTAP/Continuous/BrownianClaim.lean)
  tests the price of a square-integrable terminal claim under all equivalent common
  martingale laws whose densities are at most two. Agreement at the proposed price
  is equivalent to replication at that price. If the centered claim cannot be
  hedged, stopping the residual integral gives a bounded change of law in each
  direction. The two laws average to the reference probability and put the claim
  strictly on opposite sides of its reference mean.
* **How sensitive is the price to the choice of law?** Let `D` be the density of
  an equivalent common martingale law `R` relative to the reference probability `μ`.
  Write `e` for the minimum root-mean-square error using cash and portfolio gains.
  For a square-integrable terminal claim `H`, [BrownianClaim](../MathFinLib/Pricing/FTAP/Continuous/BrownianClaim.lean)
  gives the sharp bound
  $$
    |\mathbb{E}_R H - \mathbb{E}_\mu H| \le e \, \lVert D-1\rVert_{L^2(\mu)}.
  $$
  The inequality holds for every square-integrable density. No smaller nonnegative
  factor works even when the comparison is restricted to `R ≤ 2 • μ`. The proof
  stops the residual integral to produce bounded changes of law. The theorem
  makes no assertion that a nonzero price change attains equality.

The portfolio statements concern terminal gains. An `L²` limit of price integrals
alone gives no common pathwise bound on losses. The admissible gains used in the
continuous-path theorems have a separate construction.

## Two Brownian markets

[Black–Scholes](../MathFinLib/Models/BlackScholes/Completeness.lean) with positive spot
and volatility and [Bachelier](../MathFinLib/Models/Bachelier/Completeness.lean) with
nonzero volatility both have a unique terminal pricing law on the natural filtration
of a continuous Brownian driver. It suffices to test densities in `L²` because the
changes bounded by two have such densities. In Black–Scholes the law is the restriction
of the Girsanov measure. In Bachelier with no drift and unit numéraire it is the
restriction of the physical probability.

For positive maturity and any strike, every Black–Scholes pricing measure gives the
time-zero values `bsCallPrice` and `bsPutPrice`. For a positive strike these are the
usual closed forms. At any fixed date before expiry, [PriceProcess](../MathFinLib/Models/BlackScholes/PriceProcess.lean)
gives both formulas at the current spot and remaining maturity for positive strike. Equality
of each conditional expectation holds almost surely for each fixed date. For the
call hedge, continuity gives one physical null set outside which the wealth tracks the
discounted formula at **all** pre-expiry dates and delivers the discounted payoff at
maturity. The [stock delta theorem](../MathFinLib/Models/BlackScholes/BlackScholesStockDelta.lean)
identifies holdings for the Itô representation.

With finitely many assets whose deflated prices are continuous through the last grid
date, and a pricing measure, [a finite trading grid](../MathFinLib/Pricing/FTAP/Continuous/GridCompleteness.lean)
retaining the original filtration is complete exactly when every terminal event has
probability zero or one. At positive time the Brownian sign event has probability one
half. Thus Black–Scholes has bounded replication in continuous trading and no complete
finite trading grid ending at positive time.

## Updating existing proofs

- In `MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge`,
  stop at `hQ`. The three arguments giving a square-integrable density, its
  nonnegativity and the change of measure are no longer needed.
- Use `MeasureTheory.Martingale.of_dominated_limits` in place of
  `MathFinLib.BlackScholes.AmericanPut.Stopping.martingale_of_bounded_limits`.
  For a constant bound `C` on a finite measure space, pass the envelope
  `fun t ↦ ⟨fun _ ↦ C, integrable_const C, fun n ↦ ae_of_all _ (hYbound n t)⟩`. The limit no longer needs a separate bound.

## Scope

The theorems with localized gains work directly with the specified limits and allow infinitely many
prices. The theorems with stochastic integrals ask for finitely many prices which are integrators
and for a complete filtration. Their strategies are predictable vectors integrable against the
price vector
([`VectorIntegral`](../MathFinLib/Probability/Martingales/Semimartingale/VectorIntegral.lean)); the
holdings need not be locally bounded, and the integral of one component need not exist by itself.
For continuous prices no free lunch with vanishing risk for localized gains means that the prices
are integrators and that there is none for the gains of integrals
(`Market.noFreeLunchVanishingRisk_admissibleGains_iff_continuousGains`). If some price is not an
integrator, there is no vector integral, the set of admissible gains is empty, and the condition
with integrals alone says nothing.

[`IntegralGains`](../MathFinLib/Pricing/FTAP/Continuous/IntegralGains.lean) takes the gains of
predictable locally bounded holdings as integrals against the deflated prices. When the market
has a finite law, a filtration complete for it, a local pricing law and càdlàg deflated prices, the
gains are the same under every equivalent law.

With jumps the first theorem has two versions, both for prices which are integrators. For locally
bounded prices the laws make every price a local martingale. Without local boundedness they make
every price a σ-martingale
([`SigmaMartingaleLaw`](../MathFinLib/Pricing/FTAP/Continuous/SigmaMartingaleLaw.lean)). The second
theorem ([`CompletenessJumps`](../MathFinLib/Pricing/FTAP/Continuous/CompletenessJumps.lean)) and the optional
decomposition
([`OptionalDecompositionJumps`](../MathFinLib/Pricing/FTAP/Continuous/OptionalDecompositionJumps.lean))
hold for the same prices. The filtration is complete and need not be right-continuous. The
[coverage table](coverage.md) lists the corresponding corpus statements.
