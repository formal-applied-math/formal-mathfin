# Formalization Status

This project distinguishes two claims:

1. **Backend verification coverage:** active Lean code checks successfully.
2. **Faithful theorem formalization:** the checked statement closely matches the course theorem AND the proof is a real derivation, not a structural projection from an axiomatized conclusion.

The first claim is useful engineering evidence. The second is the academic claim. Do not collapse them.

## Status Vocabulary

- `full`: a faithful formal **derivation** of the textbook theorem from its hypotheses. The hypotheses must be encoded honestly (not the conclusion in disguise) and the proof must do real work — `ring`/`simp`/`rfl` on a structure-projection target does NOT qualify.
- `library_wrapper`: the active code directly invokes a named Lean library theorem whose statement matches the benchmark theorem. The library does the real work.
- `reduced_core`: the active code is honest but narrower than the textbook theorem. This includes:
  - Algebraic / analytic / distributional core checks (e.g., a constant-θ MGF identity behind Wald's exponential).
  - Lean specifications where the textbook conclusion is encoded as a structure field and the proof reads it off via projection. The structure pins down the textbook STATEMENT but does not derive the conclusion.
- `placeholder`: active prover code verifies but does not yet encode a meaningful formal statement of the textbook theorem.

For delivery claims, count only:

```text
full + library_wrapper
```

Report `reduced_core` and `placeholder` separately. **Spec-with-axiomatized-conclusion is `reduced_core`, not `full`.**

## The primary loss of one claim and the excess loss of another (2026-12-25)

`mf-split-loss-correlation` (`benchmarks/actuarial.json`, `full`). Experience rating splits a claim at a
point `K` into the primary loss `min X K` and the excess loss `min X C - min X K`. Hong conjectures that
the correlation between the primary loss of one claim and the excess loss of another, for claims that are
independent given a risk parameter, is nondecreasing in `K` and in `C` (Variance 12(2), 2019,
Conjecture 5.1). The entry gives a model with two classes of risk and three sizes of a claim in which it
is neither. This solves MF-OP-117, whose statement was pinned before the proof was recorded
(`Catedra/MF_OP_117/`). Limits: claims with a density, the sign of the correlation, and the aggregate
losses of Conjecture 5.2 are not treated.

## Sharing a loss between two Lambda values at risk (2026-12-25)

`mf-lambda-var-inf-convolution` (`benchmarks/risk_measures.json`, `full`). Lambda value at risk accepts
the capital `x` when the capacity of the event that the loss exceeds `x` is at most `Λ(x)`. Liu and
Schied prove that the least total risk of two agents who share a loss is again of this form when both
functions `Λ` are increasing, or both decreasing, and ask about general functions (arXiv:2511.00717v1,
after Proposition 8). The entry shows that it need not be: two agents with different beliefs, whose
functions go up and come down again, have a least total risk that is a Lambda value at risk for no set
function and no `Λ`. This solves MF-OP-101, whose statement was pinned before the proof was recorded
(`Catedra/MF_OP_101/`). Limits: the beliefs differ; for one common belief, or for functions that are
monotone in opposite directions, nothing is proved.

## Systemic risk sets of value at risk and expected shortfall (2026-12-25)

`mf-systemic-var-es-level-sets` (`benchmarks/risk_measures.json`, `full`). The systemic risk of a
system of firms is the set of capital vectors that make the aggregated system acceptable. For one
position the pair of value at risk and expected shortfall is elicitable. Fissler, Hlavinová and Rudloff
conjecture that the pair of the two sets in general has no convex level sets for two or more firms, so
that no scoring function elicits it (arXiv:1907.01306v2, Section 5). The entry proves it at every level:
with an aggregation that counts the failures of two firms, two laws of the gains have the same pair of
sets and none of their mixtures has it. This solves MF-OP-105, whose statement was pinned before the
proof (`Catedra/MF_OP_105/`). Limits: the aggregation is a step function and the laws have four atoms,
both allowed by the definitions of the paper; for a continuous aggregation, or for laws with continuous
distribution functions, nothing is proved.

## Balance of signed correlation networks (2026-12-25)

`mf-signed-network-conditioning-unbalanced` and `mf-single-index-network-balanced`
(`benchmarks/risk_measures.json`, `full`). Join two assets when the covariance of their returns is not
zero, with its sign. In a one-factor market every cycle of this network has a positive product of
signs. Bartesaghi, Diaz-Diaz, Grassi and Uberti compare the condition numbers of the signed and of the
unsigned network by a ratio `R(A)`, prove that it is one for a balanced or antibalanced network, and
conjecture the converse (arXiv:2407.14272v2). The converse is false: the ratio is multiplicative on
products of signed graphs, and the product of a positive and a negative triangle has the ratio one
and is neither. Every signed graph is the correlation network of some square-integrable returns, so
nine returns give the example. This solves MF-OP-119, whose statement was pinned before the proof
(`Catedra/MF_OP_119/`). Limits: the example is not a complete graph, so the case where every pair of
returns is correlated is not settled, and the authors' own direction is proved only for signs that are
all equal.

## A LIBOR market model, constructed (2026-12-25)

`mf-lmm-existence` and `mf-lmm-caplet-black` (`benchmarks/interest_rates.json`, `full`) deliver
blueprint node `thm:lmm-construction` (issue #885). Given tenor dates, accruals, positive initial
rates and continuous deterministic volatilities, `LiborMarketData` builds the rates under the
terminal measure by backward induction, each log rate the Itô integral of its volatility plus a
bounded drift in the later rates. Itô's formula makes each bond ratio a Doléans exponential,
Girsanov's theorem gives a Brownian motion of the same filtration under each forward measure, and a
Riemann-sum argument identifies the log rate there with a Wiener integral. The bond ratios are
martingales by backward induction, so the forward measures of the library are the payment measures
and `BondModel.libor_consistency_filtered` prices every caplet with positive strike by Black's
formula with the integrated variance, if that is positive. `condExp_exp_wienerIntegralLp` and `libor_consistency` now hold for a Brownian
motion of any filtration (`_filtered`); the natural-filtration statements are their instances.
Limits: one Brownian factor drives every rate (correlation one), the filtration contains the null
sets at time zero, and no bank account or spot measure is built.

## Infinite-horizon valuation and market-value financing

Andreas Löffler’s nine entries in `benchmarks/dcf.json` extend the finite-horizon pricing
arguments. The limits refer to a specified measure and discount account. Under the
pricing recursion, two integrable price processes for the same cash flows can be compared
with a fixed reference whose discounted conditional continuation vanishes. Agreement
with that reference is equivalent to the same limit for the candidate. This argument
allows signed payments and nonzero deterministic gross factors.

For equivalent laws, the perpetual equivalences require both recursions, the stated cash-flow
growth and nonvanishing hypotheses, positive gross factors and pricing-law transversality.
The exit-tree example computes conditional averages directly on the observed atoms.
It supplies positive normalized masses and distinguishes the two continuation limits.
The example itself uses explicit sums. The general equivalences use Mathlib conditional
expectation. [`ExitLaw`](../MathFinLib/Pricing/DCF/ExitLaw.lean) puts the same tree on two
equivalent probability measures and proves that Mathlib's conditional expectations are those
averages. The subjectively deflated prices are not uniformly integrable.

The market-value financing results distinguish the adjusted pricing recursion from a
complete tax model. At constant rates the existence theorem constructs a transversal
solution of that recursion. Positivity needs further hypotheses. The one-period
Miles–Ezzell correction keeps an integrable remainder at the next date.
`milesEzzell_residual_continuationValue` identifies that remainder with the discounted
continuation. It takes nonnegative prices and payments, positive adjusted gross factors,
deterministic growth under the pricing law with a convergent value multiplier, and the change of
measure for the next cash flow. The continuation is not shown to vanish. The deterministic
family `1 + c (23/20)^t` illustrates why discounting at the ordinary rate can leave the
choice of value unresolved.

The finite results and the source-specific gaps below retain their own scopes. The
extensions use Kruschwitz and Löffler, chapters 1 and 2, and Laitenberger and Löffler
(2006), Propositions 1 and 2, as background.

The [market-value financing example](../MathFinLibExamples/Applications/MarketValueFinancing.lean)
gives two initial quotes, 1 and 2. Both imply a weighted average cost of capital of 15% and
both pass ordinary continuation checks. Adjusted transversality selects 1. The separate
[perpetuity example](../MathFinLibExamples/Applications/PerpetuityValuation.lean) derives
a cutoff estimate after 21 payments under a price bound. On the countable exit tree,
it also computes the date-zero sums of all payments from the explicit atom moments.
They are 1 under the subjective law and 2 under the pricing law.

## Convex and coherent risk on a general probability space

A monotone, cash additive and convex function `ρ` of the essentially bounded losses with the Fatou
property is the supremum of `E_Q[X] - α(Q)` over the probability measures `Q ≪ P`, where
`α(Q) = sup_X (E_Q[X] - ρ(X))` is the least penalty with this property
([the representation](../MathFinLib/Risk/ConvexRepresentation.lean)). Conversely, every function
represented by a penalty has these four properties. For a coherent `ρ` the least penalty is `0` or
`∞`, which gives Delbaen's theorem. For the entropic risk measure it is `H(Q | P)/γ`
([least penalty](../MathFinLib/Risk/EntropicRisk.lean)).

[Delbaen's representation](../MathFinLib/Risk/Delbaen.lean) gives a common family of
absolutely continuous probability measures for every essentially bounded loss. For a
coherent risk measure the Fatou property is equivalent to this representation. It is
also equivalent to weak-star closedness of the acceptance cone. It is equivalent too to the
Fatou inequality under convergence in probability, to continuity along losses increasing to
their limit, and to representation by a convex, `L¹`-closed family of densities
([the six conditions](../MathFinLib/Risk/DelbaenFatou.lean)). Continuity along decreasing
losses implies it and is strictly stronger: on an atomless space the essential supremum
fails it. The proof separates
an unacceptable loss by an integrable density. The four coherence axioms are imposed
on bounded losses throughout. This uses the loss convention of the library for
Delbaen (2002), Theorem 3.2.

On finite spaces the canonical densities correspond to the existing scenario weights,
including when the reference law assigns some states zero mass. At level `0 < α < 1`
the expected-shortfall densities are bounded by `1 / (1 - α)`, and the supremum is
attained. The [worked stress example](../MathFinLibExamples/Applications/DelbaenStress.lean)
computes the capital for a unit default loss and tests the same laws on other losses.
It computes the capital of a loss with infinitely many layers, `4/7`, as the limit over its
first `n` layers, and shows that the worst-case capital of a shrinking default does not tend
to zero. A rule that counts the default scenario after a deduction is convex and not coherent. At
the equal mixture of its two laws its least penalty is `1/4`, while the penalty it was built from is
infinite there. For the average of expected shortfall and entropic risk, which comes without
scenarios, the convex representation gives stress laws with finite deductions that come as close to
the capital of the default loss as required.

## The ruin probability, exactly and asymptotically

Lundberg's inequality now has its exact companions for Poisson arrivals (#1002).
[`PollaczekKhinchine`](../MathFinLib/Insurance/PollaczekKhinchine.lean) gives
`1 − ψ(u) = (1 − ρ) Σₙ ρⁿ B₀*ⁿ([0, u])` with `ρ = λμ/c < 1` and `B₀` the equilibrium law of the
claims, the equation of `ψ`, and its uniqueness among solutions bounded on bounded intervals.
[`CramerAsymptotics`](../MathFinLib/Insurance/CramerAsymptotics.lean) gives
`e^{Ru} ψ(u) → (c − λμ)/(λE[Xe^{RX}] − c)` at an adjustment coefficient `R`. Entries
`mf-pollaczek-khinchine-ruin` and `mf-cramer-ruin-asymptotics` are `full`.

The limit rests on the key renewal theorem for a law with a density
([`KeyRenewal`](../MathFinLib/Probability/Laws/KeyRenewal.lean), entry `mf-key-renewal-density`,
`full`). It takes `z` measurable, bounded, integrable and tending to zero, which every Borel
measurable directly Riemann integrable function is; that implication is not formalized.
Nonarithmetic laws without a density are not covered. The [exponential-claims
example](../MathFinLibExamples/Applications/ExponentialClaimsRuin.lean) finds
`ψ(u) = ρ e^{−(β − λ/c)u}`, sums the geometric series of exponential variables and shows that
Cramér's approximation is then exact.

## Remaining reduced cores

Each row names the conclusion that is still missing. Related proofs in the library can
supply some of the ingredients. They do not change the scope of the checked entry.

| Corpus entry | What a complete proof still needs |
|---|---|
| `gir-thm-9.1.7` | Prove the density process is a martingale under Novikov's condition (#40). Unit mass at the horizon and the shifted driver's law are available. |
| `mc-thm-1.4.25` | Existence and uniqueness of the invariant probability for a countable irreducible positive recurrent chain. The current proof uses finiteness. |
| `mc-thm-1.4.32` | Almost-sure ergodic convergence for the countable positive recurrent chain. The entry gives mean-square convergence on a finite space. |
| `mc-thm-1.4.40` | Aperiodic convergence on a countable space without the uniform contraction supplied by a finite positive matrix power. |
| `mf-dcf-gordon-shapiro` | Justify the continuation limit under the cited assumptions. The current valuation formula uses transversality under P. The divergence proof concerns sums of payments. |
| `mf-dcf-theorem-2-3-perpetual` | Establish the termwise identity under the draft's hypotheses or identify an additional necessary assumption. The current proof uses the P limit. |
| `mf-dcf-miles-ezzell-adjustment` | Extend both directions of the finite default-free calculation to the intended debt payoffs. |
| `mf-american-put-premium-strict` | Nothing is left for a driver with continuous paths: `mf-american-put-premium-integral` has the premium as an integral and `mf-american-put-premium-positive-iff` its sign at every spot. This entry keeps the strip for a driver without continuous paths. |
| `mf-partial-time-barrier-down-add-up` | Nothing is left for a window at the start of the life: `mf-partial-time-barrier-price` prices the shorter window from its path event. This entry keeps the endpoint reduction and the algebraic sum of the formulas. |
| `mf-binary-barrier-inout-parity` | Nothing is left: `mf-binary-barrier-price` proves every entry of the table to be the price of its option. This entry keeps the in–out identities of the formulas. |
| `mf-continuous-lookback-floating-strike` | Integrate the available running-minimum tail and identify the discounted floating-strike payoff with the formula, including the zero-carry limit. |
| `mf-bgk-discrete-barrier-shift` | Compare the shift with actual discrete monitoring, deriving the correction constant and the error rate. |
| `mf-jarrow-yildirim-yoy-forward-convexity` | Derive the two-date payment's convexity inputs and the bond ratio under the same filtration and pricing measure (#605). |
| `mf-on-backward-caplet-black` | Derive the damped compounded-rate law and its forward-measure martingale property, then value the payment. |
| `mf-finite-attainable-claim` | Nothing is left in the price criterion: `mf-general-attainable-claim` proves it on a general probability space with unbounded predictable holdings. This entry keeps the finite-state equivalences with zero quadratic error and equal price endpoints. |
| `mf-semistatic-finite-entropy-ftap` | Give the entropy-sensitive trading criterion for general integrable two-date prices ([MF-OP-005](research-problems/README.md)). On finite full-support states finite entropy is automatic. |
| `mf-gamma-swap-replication` | Remove the compact band and justify the unbounded strike integral and nonzero-rate discounting. |
| `mf-implied-vol-safeguarded-newton` | Establish when the safeguard accepts Newton steps and prove the local rate for the actual iteration. The global bracket bound is geometric. |
| `mf-piecewise-linear-arbitrage-free-interpolation` | Give Kahalé's smooth Black–Scholes interpolation. The linear interpolant preserves the shape constraints and has a separate market realization under endpoint conditions. |

## Local Brownian integrals

On a supplied filtration, [the local integral](../MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoIntegral.lean)
takes a predictable integrand whose squared magnitude has finite time integral
on every path through the horizon. Stopping when this integral reaches a positive
integer level, or at the horizon if earlier, gives a martingale.

For a finite Brownian family on this filtration, the
[change-of-variables formula](../MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoFormula.lean)
uses a time-zero measurable initial state and continuous adapted drift and diffusion
coefficients. For each spatial C² test the identity holds simultaneously at every time
up to the horizon on an event of probability one. On that event the cutoff stochastic
integrals eventually agree throughout the horizon. Their limit is predictable and
has almost surely continuous paths there. This construction requires neither bounded
derivatives nor a global second moment of the diffusion. The separate stopped formula
with square-integrable kernels gives an integrable remainder with mean zero.

The coefficients need not have continuous paths.
[Itô's formula for predictable coefficients](../MathFinLib/Probability/Brownian/Ito/Filtered/PredictableItoFormula.lean)
holds for a function of class C^{1,2} on an open set of times and states, up to a stopping time and as
long as the state is in the set. The drift is integrable in time along almost every path and the
diffusion square integrable along every path. The filtration need not contain the null sets.
[Itô differentials](../MathFinLib/Probability/Brownian/Ito/Filtered/ItoDifferential.lean) turn it into
rules for C² functions, products and quotients of processes. These rules ask for the null sets at
time zero, and time can only enter as one of the processes.

When the filtration contains the null sets at time zero, the stochastic term is the sum of
the local integrals of the gradient times the diffusion coefficients, and
[the formula](../MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoFormulaTime.lean) holds
for functions with one continuous time derivative and two continuous space derivatives, on the
whole space or on an open set which the state does not leave. A Brownian family stays one after its
filtration is completed. A function of this class that solves the pricing equation along the state,
with a rate that is a process, discounts to a
[local martingale](../MathFinLib/Probability/Brownian/SDE/FeynmanKac.lean). If it solves the equation
before a time `T`, tends to its terminal value and is dominated by an integrable variable along the
state, it discounts to a martingale up to `T`, with no derivative asked there. The
[put from its pricing equation](../MathFinLibExamples/Applications/PutPricingEquation.lean) is an
example: with stock and strike at 100, no interest and a volatility of 20 %, the one-year premium is
proved to lie between 7.9 and 8.
The solution is assumed in the general theorems, except in
[the construction](../MathFinLib/Probability/Brownian/SDE/FeynmanKacConstruction.lean) for smooth
coefficients, a smooth payoff and a constant rate.

## Dynamic hedges on a finite state space

With an equivalent martingale measure and a reference law charging every state, bounded
predictable trading attains the minimum cost of superhedging a discounted claim. The price
is the supremum of its expectations under equivalent martingale measures. A maximizing
law can give a state zero probability and then lies outside that family. In the
[two-period example](../MathFinLibExamples/Applications/DynamicHedge.lean), an investor
who can trade after observing the first move spends 1/4. A buy-and-hold hedge costs 1/2.

The market theorem connects the dynamic hedge to `Market.superPrice` on a finite grid
for a terminal asset payoff. The optional decomposition gives predictable holdings and
adapted increasing consumption for a process that is a supermartingale under every
equivalent martingale measure. The equality holds in every state through the horizon.

The duality over the equivalent martingale measures and the optional decomposition are instances of
theorems on [any probability space](../MathFinLib/Pricing/FTAP/GeneralSuperhedging.lean) with
finitely many assets. There the domination and the equality hold almost surely and the positions
need not be bounded. For a [lognormal stock traded at two dates](../MathFinLibExamples/Applications/CallUpperPrice.lean)
the prices of a call under the equivalent martingale measures have the price of the stock as their
supremum, for every nonnegative strike. No measure attains it when the strike is positive.

## Hedging at scheduled exercise dates

In a complete discrete-time market with a deterministic initial Snell value, the
[scheduled hedge](../MathFinLib/Pricing/ExerciseSuperhedge.lean) replicates the
martingale in the Doob decomposition. Cumulative consumption is the negative of
the predictable part. Almost surely, consumption stays zero through the first
eligible contact, when gross wealth equals the exercise amount. Maturity is always
eligible. Positive mass on each nonempty event in the terminal information turns
the almost-sure hedge identities into a statewise result.
The [two-step put](../MathFinLibExamples/Applications/AmericanPutHedge.lean)
costs 39/50 with early exercise and 27/50 with exercise only at maturity.

## Valuing a stream of payments

`Market.exDividendPriceAt` keeps the payments strictly after the valuation date.
`Market.cumDividendPriceAt` includes the payment due that day. `Market.priceAt`
values the entire original contract, including past payments carried to the valuation
date. In [the two-year coupon example](../MathFinLibExamples/Applications/DividendStream.lean)
these amounts at maturity are 0, 105 and 110.25. The difference of 5.25 is the first
coupon carried forward at 5 percent.

The martingale theorem requires integrable total deflated payments and an adapted,
integrable cumulative deflated payment process. The recursion between stopping times
requires a finite grid for the first date and a countably valued, bounded second date.
Numéraire invariance uses a martingale density and an adapted schedule with the deflated
payments integrable under each law. The DCF theorem values a cashflow stream with
continuation at a later cutoff under an equivalent martingale measure for the DCF
discounted gains. Gross rates are positive and payments through valuation are adapted
and integrable under that law. The filtration
at valuation and the deflators through the cutoff must match. To read the result as a
market price, the same law must price the traded assets through the cutoff, and the
deflated payments must be integrable and known by their due dates. The continuation
must be known at the cutoff. Matching the filtrations only at valuation leaves these
payment-date conditions to be checked separately.
[`ScheduleValue`](../MathFinLib/Pricing/DCF/ScheduleValue.lean) proves them for a schedule with
its continuation, from the observation dates and integrability, when the market information
is the DCF information before the cutoff and a pricing measure makes the stopped discounted
gains a martingale.

[`FundedHedge`](../MathFinLib/Pricing/FundedHedge.lean) starts an account at the price of a
fixed-dated contract, observed and paid by a horizon, and adds the gains of its hedge. At each
date up to the horizon the account is almost surely the deflated ex-dividend value plus the
deflated payments made. This is proved for continuous deflated prices with one terminal pricing
law, when the present value is integrable and bounded below, and for a market complete on a
trading grid, when the payments are integrable.
[`FundedValuation`](../MathFinLib/Pricing/DCF/FundedValuation.lean) states the grid result for a
DCF schedule, and [the two-state example](../MathFinLibExamples/Applications/FundedDividendHedge.lean)
computes every amount.
In Black–Scholes, `exists_admissibleGain_callStrip` finances a finite strip of calls with
different payment dates, and gives its ex-dividend price as the sum of the values of the calls
not yet paid.

## Infinite cashflow streams

For a given probability law and nonnegative deflated payouts, take a nonnegative,
adapted, integrable solution of the one-step pricing equation. The conditional value
of payouts through each future cutoff increases to the
[fundamental value](../MathFinLib/Pricing/DCF/FundamentalValue.lean). The difference
between the given value and this limit is a nonnegative martingale. Its value at each
date equals the limit of the conditional expected continuation, so transversality
selects a unique solution.

Transferring transversality between two laws takes additional hypotheses. Suppose the
subjective law is absolutely continuous with respect to the pricing law, the nonnegative
subjective deflated value is a supermartingale, and it is bounded above by the
integrable pricing-law deflated value. Under pricing-law conditional transversality,
[subjective conditional transversality](../MathFinLib/Pricing/DCF/TransversalityUI.lean)
then holds exactly when the subjective deflated values are uniformly integrable.
The [perpetuity example](../MathFinLibExamples/Applications/PerpetuityTransversality.lean)
uses deterministic payments and two Poisson laws with an unbounded likelihood ratio.

## Portfolio choice and equilibrium

There are two routes to the covariance CAPM relation. For two assets, stationarity of
squared Sharpe with nonzero variance and expected excess return implies tangency
(`capm_covariance_of_sharpeSqTwo_critical`). For a finite portfolio, an affine discount
factor pricing each asset and the riskless return gives the same cross-products
(`capm_from_market_equilibrium_of_discountFactor`). Both proofs use
`capm_from_market_equilibrium_covariance` and require nonzero market variance.
The discount-factor proof allows arbitrary weights. Its weighted sum of premia equals
the excess return of the market portfolio in expectation for fully invested weights.
When finitely many mean-variance investors each hold their optimal position and the positions sum
to the market portfolio, `capm_of_market_clearing` derives the relation with no tangency hypothesis,
and `exists_meanVariance_clearing_iff` says when such an equilibrium exists. In a single-index
model the variance splits into a systematic term using the portfolio's covariance beta and a
residual term using the individual shock variances. Pairwise zero covariances suffice for this
split.

The capital market line construction takes one given fund of positive variance and cash.
For every target volatility there is exactly one nonnegative fund weight giving the
specified volatility and the line's mean. The weight may exceed one. The theorem
makes no efficiency claim about the fund.

For one asset and a direct view, `condExp_eq_posteriorMean1d` identifies the conditional
mean given the noisy view by Gaussian regression. The prior and the centered noise
are jointly Gaussian and uncorrelated, with positive variances. The resulting
conditional mean minimizes the Theil–Goldberger loss almost surely by the matrix
result (`isMinOn_blLoss_condExp`). The posterior variance formula is taken as given.
For several views the normal equation remains the starting hypothesis.

## Counterparty loss on a netting set

The clean mark adds each trade’s ex-dividend price after that date’s payments settle.
The signed collateral balance offsets the aggregate mark before taking the positive
part. The bilateral adjustment uses DVA less CVA, includes the maturity date and assigns
zero loss to simultaneous defaults. On a finite default grid the dependence correction
at each date is the covariance of the default indicator and the discounted exposure.
A stochastic deflator stays inside that covariance. When the bank survives past
maturity, the bilateral loss functional reduces to the negative of the unilateral
counterparty loss functional. With a law pricing the market, integrable deflated trade
remainders and an integrable discounted loss, the adjustment is minus unilateral CVA.

Conditional values are defined up to pricing-law null sets. For integrable deflated
remaining cashflows and a finite pricing law, the
[exposure theorem](../MathFinLib/Risk/ContractExposure.lean) allows a different
scenario law. Absolute continuity on the information available at valuation makes
the conditional marks agree under that law. A candidate mark must be known at
valuation with integrable deflated value under the valuation law. The exposure
comparison assumes scenario integrability and allows a fixed collateral offset.
Potential future exposure uses a confidence level strictly between zero and one.

In the [two-state book](../MathFinLibExamples/Applications/CounterpartyRisk.lean), the
same default law and fair single-period CDS spread are compatible with CVA of 0, 1/2 or
1. The middle value comes from independence. Moving default to the state where the
counterparty owes money raises CVA to 1. This example fixes the cashflows, recovery
and discounting across the three calculations.

## Portfolio risk and the cost of a hedge

For any integrable loss and any level strictly between zero and one, expected shortfall
is at least the mean. Equality holds exactly for an almost surely constant loss.
At the quantile, the integrand in the Rockafellar–Uryasev bound exceeds the loss
on either side of the quantile. If their expectations agree, both strict inequalities
must occur on null sets. The argument allows atoms.

For two perfectly anticorrelated losses with positive standard deviations and equal
means, this identifies the minimum-variance weight as the unique minimizer of expected
shortfall. The proof in [PortfolioOptimization](../MathFinLib/Risk/PortfolioOptimization.lean)
works without a Gaussian law. The Gaussian comparison with arbitrary covariance fixes
the portfolio mean and allows singular covariance. It applies to expected shortfall
at all interior levels and to value at risk above the median. With a varying mean, the
KKT result is a sufficient condition with a calibrated penalty. Matching a positive
risk coefficient to the penalty times standard deviation requires positive portfolio
volatility.

For any integrable loss and a level from one half up to but excluding one, the expectile
lies between the mean and expected shortfall. The stronger result
`expectile_sub_integral_le_expectedShortfall` proves the upper bound in Tadese and
Drapeau (2020), Proposition 3.1, with the mean subtracted. The expectile exceeds
the mean by at most `(2α − 1) / α` times the excess of expected shortfall over the
mean. The proof compares call payoffs at the expectile and the quantile, allowing
either ordering of the two strikes.

The step-spectrum result uses a different argument. A convex combination of expected
shortfalls inherits their coherence.

The growth-optimal portfolio of the two-state Kelly market prices the bond and the
bet through its reciprocal wealth. The sign of the stake depends on the physical and
pricing probabilities of a win. Across independent repetitions, the optimality result
compares fixed fractions with positive wealth in both states. It makes no comparison
against adaptive strategies. In continuous time with constant coefficients,
[Merton's fraction](../MathFinLib/Choice/Portfolio/MertonPortfolio.lean) is optimal among all
predictable strategies of finite energy, in one stock, whose wealth is never negative (and, for γ ≥
1, positive at the horizon), for the logarithm and for power utility. For exponential utility and
Gaussian wealth, the exact risk premium is the Arrow–Pratt coefficient times half the variance.

## Ruin at claim times and in continuous time

The bound for the walk is a case of the exponential ruin bound for any surplus
(`measure_exists_neg_le_exp`, [`Lundberg`](../MathFinLib/Insurance/Lundberg.lean)). When the claims are
given as a compound-Poisson process with right-continuous paths, the same bound applies to the surplus
in continuous time, without the walk and for claims of any sign (`claimsProcess_ruin_le`,
[`CompensatedClaims`](../MathFinLib/Insurance/CompensatedClaims.lean)).

The [Poisson application](../MathFinLib/Insurance/PoissonRuin.lean) takes a Poisson
count and an independent sequence of i.i.d. claims, of any sign. Independence of the
**two sequences** makes the aggregate claims a compound-Poisson process
(`IsPoissonProcess.jumpDiffusionProcess_compoundSum`), so the bound in continuous time
applies. Independence of each claim from its own waiting time alone would leave
open dependence across dates. The bound at the claim times follows, because a single
event of probability one identifies the claim count at every time.
[`CramerLundbergProcess`](../MathFinLib/Insurance/CramerLundbergProcess.lean) goes the
other way, from the walk to the process, by a pathwise argument for nonnegative waiting
times and claims.

## How the pricing inventory is checked

The [inventory](../tools/verify/trunk.toml) records claim values, alternate representations,
and the role of other definitions such as spot processes and quoted inputs. The compiled
index identifies public definitions using the price, value, premium and quote vocabulary.
A new matching name requires a classification. A separate representation must have a
theorem whose **statement** mentions both it and its target, and a path to a pricing
primitive independent of that representation. A cycle alone cannot meet this test.
For a specialization such as mortality's use of survival from intensity, the inventory
records the intermediate definition and the check verifies the dependency.

Run `python3 -m tools.verify.trunk_reach decl-index.json --list` on the current build.
These checks establish dependencies and statement occurrences. Reading the theorem is
still necessary to check the meaning of the connection, the model and its hypotheses.
Definitions outside the naming pattern still need review.

## The Black–Scholes call in the pricing and hedging tower

`bsCallPrice` is the value of the European call on the standard normal sample space.
Law invariance takes it to the physical market under the Girsanov measure, and
`bsCallPrice_eq_formula` evaluates it at positive spot, strike, volatility and maturity.
The payoff at expiry and the discounted forward payoff at zero volatility follow directly
from the contract. `bsPutPrice` is the corresponding canonical value for the put.

The entry `mf-bs-call-arbitrage-free-price` joins the market price, terminal
superreplication cost and terminal delta hedge. The market value holds under every pricing
measure on the stated Brownian filtration. The stock holding
class is square-integrable for the discounted stock's bracket measure. The Itô price
and discounted market asset agree almost surely at each date up to maturity. In this
holding class the canonical price funds the unique terminal replicating holding, which
equals the delta almost everywhere for the bracket measure. See
[`ArbitrageFreePrice.lean`](../MathFinLib/Models/BlackScholes/ArbitrageFreePrice.lean).

## Cashflow prices for trees, barriers and bonds

The CRR one-step value evaluates the two Arrow–Debreu state prices. The closed
formula still holds on real inputs, and `BinomialNoArb` gives the probability
reading. European, Bermudan and American tree prices build on that operation.
`zcbPrice` values the settlement-date unit bond in units of the quote-date unit
bond on a flat curve. Its signed-date formula is `zcbPrice_eq_formula`.

`HasCashflows.valueOf` values a claim selected at each outcome. The fixed-claim
value uses a constant selection. An American stopping rule selects its exercise
cashflow, and `Market.americanPrice` takes the supremum of the corresponding
values. The normalized Brownian American put uses this market price in both spot
and log spot. Its equality with the Brownian stopping problem transfers the
existing regularity and exercise-boundary results.

Cash and asset digitals have canonical values `bsCashDigitalPrice` and
`bsAssetDigitalPrice` in the Black–Scholes model. Their vegas, rhos and maturity
derivatives use the positive spot and strike hypotheses of the contract formula.
In the corpus, `mf-{cash,asset}-digital-{vega,rho,theta}` move to
`mf-{cash,asset}-digital-price-{vega,rho,theta}` with those hypotheses. The wider
analytic derivative theorems remain available under the `…DigitalFormula` names.
The flat-rate bond API uses `zcbPrice` in place of `zcbFormula`.

`mf-continuous-down-out-call` prices a continuous barrier claim with
`0 < H < S`, `H ≤ K`, positive maturity and volatility, and zero dividends and
rebate. Reflection gives the weighted vanilla value of the barrier-hit leg, and
in–out parity gives the contract value. `mf-binary-barrier-price` and
`mf-partial-time-barrier-price` remove these restrictions: a constant dividend yield, a down barrier
at or below the spot or an up barrier at or above it, any positive strike, knock-in and knock-out,
and a barrier watched until `t₁ ≤ T` only. The floating-strike lookback remains a separate frontier
problem. [Merton, §9, equation
(55)](https://finance.martinsewell.com/option-pricing/Merton1973.pdf#page=36)

`vasicekBondPrice` applies `Market.price` to a unit payment at maturity. At
positive maturity the value itself satisfies the Vasicek PDE by agreement with
the affine expression in a neighbourhood. The one-factor Schwartz delivery
value specializes the Schwartz–Smith market by fixing its equilibrium factor.
It uses zero as the delivery date for negative real maturity inputs.

## General European Monte Carlo pricing

`mf-monte-carlo-european-price` is a `full` result for an arbitrary measurable terminal payoff
in L2 under a pricing measure, with a money-market numeraire. Exact independent terminal draws
produce sample means converging almost surely to `Market.price`, and their scaled errors satisfy
the CLT with the discounted-payoff variance. `TerminalClaim` and existing `Contract` values use
one cashflow interpreter. The Black-Scholes normal simulation law is derived under the physical
market's Girsanov pricing measure, and the call and put are instances of the general theorem.
The CLT uses the true variance; no studentized interval or time-discretization bound is asserted.

To supply a payoff directly, construct `TerminalClaim.onAsset i T g hg`, where `hg` proves
`Measurable g`. Apply `hQ.monteCarlo_european` with the money-market hypothesis, payoff L2,
terminal simulation law and independence. The [checked API examples](../MathFinLibTest/TerminalClaim.lean)
include a sine payoff and a call estimator on the library's canonical normal sequence space.

## Heston characteristic function

A pair of continuous Brownian drivers forming a Brownian family is supplied on a common filtration
that contains the null sets at time zero, with joint future increments independent of its past. One
pair of processes solves the Heston equations on every horizon, and its log-spot law at each horizon
has an explicit characteristic function at every real frequency. The initial state is deterministic,
the initial variance, mean reversion and long-run variance are nonnegative, volatility of volatility
is positive, and both endpoint correlations are allowed.

| Entry | Mathematical scope |
| --- | --- |
| `mf-heston-characteristic-function` | Existence of a Heston state on all horizons and the characteristic function of its log-spot law at each of them. |
| `mf-heston-linear-flow-real-moment` | At zero terminal variance weight and real exponent strictly between 0 and 1, the constructed transform agrees with `hestonTransform` at carry `r - q`. |
| `sc-ito-two-state-two-drivers` | An Itô formula for a finite state driven by a Brownian family on the common filtration (two drivers is the family on two members), at a fixed finite horizon, with the stochastic terms given by the integral on the common filtration. The test function has bounded first and second derivatives and uniformly continuous Hessian. Drift and diffusion coefficients have almost surely continuous paths. |
| `sc-stochastic-integral-filtration-lift` | The continuous modification after lifting a natural-filtration kernel represents the same integrator for BrownianMotion's stochastic-integral characterization. |

The linear-flow construction and the explicit little-trap formula give the same characteristic
function. At nonzero frequency the principal square root has positive real part and the
logarithm argument stays in the slit plane for all nonnegative maturities. Riccati uniqueness
identifies both coefficients. At zero frequency both sides equal one. The one-driver
time-dependent two-factor Itô result has its own entry, `sc-thm-7.5.2`.

## Current Audit

### The follow-ups of the review, and the entries without a place on the tree (2026-12-25)

All `full`. Twenty entries that were a lemma of a stronger one are folded into it
([migration guide](migration-v4.md)); these are new.

- **Volterra equations with a singular kernel** (`sc-volterra-lipschitz-existence`,
  `sc-volterra-lipschitz-uniqueness`, `sc-volterra-fractional-constant-volatility`,
  `sc-volterra-pathwise-lipschitz`). Lipschitz coefficients, a kernel with Hölder increments in `L²`,
  such as `t^(H−1/2)`, and a continuous deterministic forcing give exactly one solution with
  continuous paths. For a constant volatility and no drift its law at each time is Gaussian with
  variance `σ² t^(2H)/(2H)`. Not covered: coefficients that are only Hölder in the state, as the square
  root of rough Heston, and a random forcing in the existence statement.
- **Control** (`sc-hjb-value-unique-viscosity`, `sc-perpetual-power-geometric-brownian`). When a
  control attains the maximum, a bounded `C²` solution of the stationary equation is its only bounded
  viscosity solution and the value of the problem. That the value function solves the equation without a `C²` solution is not proved.
- **Stopping** (`mf-dynkin-game-saddle-point`, `mf-dynkin-game-snell-envelope`,
  `mf-snell-first-contact-optimal-exercise-dates`). The backward recursion is the value of the stopping
  game of two players and gives the two optimal stopping times; discrete time, finite horizon.
- **Convex order** (`mf-convex-order-call-prices`, `mf-convex-payoff-two-laws-call-prices`). Two laws are
  in convex order exactly when their means agree and the calls are ordered at every strike, and then
  one martingale step joins them.
- **Black–Scholes** (`mf-bs-call-time-value-local-time`, `mf-bs-delta-hedge-stock-numeraire`,
  `mf-bs-pathwise-delta-along-the-flow`). The time value of a call is half the mean local time at the
  strike, at the rate zero. The delta hedge stays self-financing with the stock as numéraire. The
  delta of a call or a put is the mean of the derivative along the flow.
- **Jumps** (`mf-kou-esscher-parameter`, `sc-jump-intensity-compensator`, `sc-ito-levy-continuous-part`).
  Exactly one Esscher measure prices the stock in Kou's model. A random measure with an intensity has
  the predictable compensator it should have. No option price in Kou's model is proved.
- **Risk** (`mf-es-contribution-derivative-zero`). On finitely many states the risk contributions of
  expected shortfall have derivative zero at almost every portfolio.

### Stability of martingale optimal transport on the line (2026-12-26)

One `full` entry, `mf-martingale-transport-stability` in benchmarks/no_arbitrage.json. Modules
`Probability/Martingales/MartingaleTransportStability`, and `AbsPotential`, `ClampedKernel` and
`MartingaleCouplingApproximation` in `Probability/Laws`.

- If the two marginal laws converge weakly with their first absolute moments, the least cost of a
  martingale coupling converges, for a continuous cost of linear growth
  (`tendsto_martingaleTransportCost`). Limits of optimal couplings are optimal
  (`integral_eq_martingaleTransportCost_of_tendsto`). The value is the least price over the laws of
  the duality with two dates (`martingaleTransportCost_eq_sInf_martingaleLaws`), and the theorem for `-c` treats the greatest one. The costs
  may vary too, if they converge uniformly (`tendsto_martingaleTransportCost_of_tendstoUniformly`).
- The reason: every martingale coupling of the limit laws is a limit of martingale couplings of the
  approximating laws (`IsMartingaleCoupling.exists_tendsto`). Beiglböck, Jourdain, Margheriti and
  Pammer (2022, Theorem 2.6) prove this in the stronger adapted topology; here the limits are weak.

The stability was first shown by Backhoff-Veraguas and Pammer (2022), and independently by Wiesel
(2023). Their moments may also be higher than the first.

The [worked example](../MathFinLibExamples/Applications/StableStraddleBound.lean) starts from call
prices: if they converge at every strike and the means converge, the least price of a forward-start
straddle converges.

Not proved: rates, more than two dates, and costs that depend on the conditional law of the second
price. In dimension two and higher the theorem is false (Brückerhoff and Juillet, 2022).

### The Bass martingale (2026-12-26)

One `full` entry, `mf-bass-martingale` in benchmarks/stochastic_foundations.json. Modules
`Probability/Laws/WeakTransport/BassPlan` and `BassPlanShape`, `Probability/Brownian/BassMartingale`,
and `Probability/Analysis/ConvexSequences` for limits of convex functions.

Let `μ` be below `ν` in convex order, both with second moments, and let the pair be irreducible: an
interval of full `μ`-measure on which the potential of `μ` is below that of `ν`.

- Among the martingales `M₀ + ∫ σ dW` on `[0, 1]` from law `μ` to law `ν`, one has the greatest `E ∫ σ dt`. It is `E[f(B₁) | 𝓕ₜ]` for a nondecreasing `f` and a Brownian motion `B`
  with initial value `a(M₀)`. It exists on every filtered space with a Brownian motion and an initial
  value of law `μ`. The martingales with the same value are exactly those of the same form, and they
  have the same finite-dimensional laws on `[0, 1]` (`bass_martingale`).
- The problem has a static form. Among the laws of `(X, Y, Z)` with `X ~ μ`, `Y ~ ν`, `Z` standard
  normal and independent of `X`, and `E[Y | X] = X`, exactly one has the least `E (Y - Z)²`, and
  there `Y = f(a(X) + Z)` (`exists_isOptimalBassPlan`, `IsOptimalBassPlan.exists_monotone_eq`,
  `IsOptimalBassPlan.unique`).

The theorem is due to Backhoff-Veraguas, Beiglböck, Huesmann and Källblad (2020). The proof here is
different: the shape of the optimal plan comes from nearly optimal functions of the dual problem of
weak optimal transport, and uniqueness from the shape, since the mean of two optimal plans is
optimal.

Not proved: existence and uniqueness for pairs that are not irreducible and in higher dimensions
(Theorem 1.5 of the source), that every nondecreasing `f` and every law of `B₀` give an optimal
martingale (Theorem 1.10), and that the martingale is closest to Brownian motion in a transport
distance (Proposition 6.4). For the static plan without irreducibility only existence is proved.

The [worked example](../MathFinLibExamples/Applications/BinaryPayoffMartingale.lean) takes a claim
that pays 1 or -1 with probability one half each. Its price process has at most the mean exposure
`√(2/π)`, attained by `E[sign W₁ | 𝓕ₜ]`.

### The adapted Wasserstein distance (2026-12-26)

Two `full` entries: `mf-adapted-wasserstein-metric` in benchmarks/stochastic_foundations.json and
`mf-adapted-hedging-stability` in benchmarks/no_arbitrage.json. Modules
`Probability/Laws/AdaptedWasserstein` and `Models/ModelFree/AdaptedHedging`.

- A coupling of two laws of paths with finitely many dates is bicausal if neither path looks into the
  future of the other. The least mean of `∑ᵢ d(xᵢ, yᵢ)` over these couplings (`adaptedDist`) is a
  metric on the laws with first moments (`adaptedMetricSpace`). It is at least the Wasserstein
  distance for the same cost, and convergence in it implies weak convergence with the first moments.
- The hedging error of a model is the least mean shortfall of a hedge with given capital and holdings
  of norm at most `k` (`hedgingError`). For a claim that is `L`-Lipschitz in the path, the hedging
  errors of two models with first moments differ by at most `L + 2 k` times their adapted distance
  (`abs_hedgingError_sub_le`), for prices in any finite dimension.

The distance is the nested distance of Pflug (2009) and Pflug and Pichler (2012). Glanzer, Pflug and
Pichler used it before for prices in discrete time. The stability of hedging is Theorem 1.5 of
Backhoff-Veraguas, Bartl, Beiglböck and Eder (2020) for another adapted distance, which compares the
martingale parts by their quadratic variation and the other parts by their total variation. Its
bound has a constant that does not depend on the number of dates and holds in continuous time. The
cost here adds up the differences of the prices, so the bound becomes weaker with more dates.

Not proved: that an optimal bicausal coupling exists, and stability of a fixed strategy. The
distance of the source, for continuous semimartingales, is in the next section.

The [worked example](../MathFinLibExamples/Applications/InformationLeak.lean) has two models with
nearly the same prices. In one of them the first move announces the second, and the hedging errors
stay apart. The same models show that the metric is not complete: as `ε` tends to `0` the models
`leak ε` are a Cauchy sequence without a limit. This last remark is not formalised.

### The adapted distance between continuous semimartingales (2026-12-26)

Two `full` entries: `mf-semimartingale-distance-metric` in benchmarks/stochastic_foundations.json and
`mf-semimartingale-hedging-stability` in benchmarks/no_arbitrage.json. Modules: `Immersion` and
`Semimartingale/IntegralMoments` in `Probability/Martingales`, `CausalCoupling` and
`SemimartingaleWasserstein` in `Probability/Laws`, and `SemimartingaleHedging`, `HedgingComparison`
and `SemimartingaleHedgingStability` in `Models/ModelFree`.

- The distance between two laws of continuous semimartingales on `[0, T]` is the least mean of
  `|x₀ - y₀| + [Mˣ - Mʸ]_T^{1/2} + Var(Aˣ - Aʸ)` over the bicausal couplings (`semimartingaleDist`).
  It is a metric on the laws with finite `E(|x₀| + [M]_T^{1/2} + Var A)`
  (`semimartingaleMetricSpace`). The Wasserstein distance for the maximum norm is at most 16 times it.
- For a claim that is `L`-Lipschitz in the maximum norm, the least mean shortfalls of two models over
  predictable holdings of size at most `k` differ by at most `16 (L + k)` times their distance
  (`abs_pathHedgingError_sub_le`). The number 16 is the library's constant of the
  Burkholder–Davis–Gundy inequality for the first moment (`bdgConst 1`). The source has at most 6.
- If no trading is allowed (`k = 0`), the hedging error of the price at `T` with capital `K` is the
  undiscounted value of the European call with strike `K` (`pathHedgingError_terminal_zero`).
- For a continuous semimartingale with `E([M]_T^{1/2} + Var A)` finite on a complete filtration,
  simple strategies give the same least shortfall as predictable ones
  (`semimartingaleHedgingError_eq_simpleShortfall`).

The distance is that of Backhoff-Veraguas, Bartl, Beiglböck and Eder (2020) for the exponent 1,
with the same causality for right-continuous filtrations. The source has no term for the initial
prices; its proofs take the martingale parts from a common start. Here the mean of `|x₀ - y₀|` is
added. The theorem is their weak hedging inequality for the two infima. The proof transfers simple strategies by
conditional means at their finitely many trading dates, so it needs no predictable projection. A
bicausal coupling is used through one property: both paths are immersions, that is, the larger
filtration tells nothing new about the future of either (`IsImmersion`).

Not proved: exponents above one, jumps, that for each strategy in one model there is one in the other
that attains the bound (here it does up to any `ε > 0`), stability of a fixed Lipschitz strategy, and
the closed form of the distance between two diffusions.

The [worked example](../MathFinLibExamples/Applications/VolatilityMisspecification.lean) compares the
prices `σ₁ W` and `σ₂ W` for volatilities other than zero. Their distance is at most `|σ₁ - σ₂| √T`, so a wrong volatility changes the
hedging error of an `L`-Lipschitz claim by at most `16 (L + k) |σ₁ - σ₂| √T`.

### Weak optimal transport (2026-12-26)

Five `full` entries in benchmarks/stochastic_foundations.json: `mf-weak-transport-duality`,
`mf-weak-transport-semicontinuity`, `mf-kantorovich-duality`, `mf-weak-transport-monotonicity` and
`mf-brenier-strassen`. Modules `Probability/Laws/WeakTransport/` and
`Probability/Analysis/CyclicMonotonicity`.

- The cost `C x p` of a plan depends on the conditional law `p` of the target given the source. It
  is measurable, bounded below, and convex and lower semicontinuous in `p`. An optimal plan exists,
  and the least cost is the supremum of `∫ R_ψ dμ - ∫ ψ dν`
  (`isLeast_erealIntegral_isTransportPlan`). The laws of the target have a finite mean of a
  continuous weight `w ≥ 1`; the weight `1 + d(y₀, y)^t` gives a finite `t`-th moment.
- Transport plans and couplings are the same (`IsTransportPlan.compProd_kernel`,
  `exists_isTransportPlan_compProd_eq`).
- For a nonnegative cost that is lower semicontinuous in both variables and convex in the law, on
  Polish spaces, the least cost is lower semicontinuous in both laws
  (`lowerSemicontinuous_uncurry_weakTransportCost`). The cost of a coupling is lower semicontinuous
  when the couplings converge weakly and the mean of `w` under their targets converges
  (`lintegral_le_liminf_of_tendsto_compProd`).
- A cost `c x y` gives Kantorovich's duality with an optimal coupling
  (`isLeast_lintegral_coupling`).
- An optimal plan of finite cost is monotone if the cost is convex and lower semicontinuous in the
  law: on a set of full measure no exchange of mass between finitely many sources lowers the total
  cost (`isCostMonotone_of_lintegral_eq`). If the cost is Lipschitz in the law for the Wasserstein
  distance, a monotone plan is optimal (`lintegral_eq_of_isCostMonotone`). For such a cost that is
  also convex in the law, and a finite least cost, the two are equivalent
  (`isCostMonotone_iff_lintegral_eq`). For a convex cost an optimal plan of finite cost stays
  optimal on a part of the source
  (`IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le`).
- Let `μ` have a second and `ν` a first moment, in finite dimension. Of the laws below `ν` in convex
  order exactly one is closest to `μ` in the squared distance. It is the image of `μ` under a
  nonexpansive map that is the gradient of a convex function (`exists_gradient_map_convexOrder`, the
  Brenier–Strassen theorem).

The weak transport theorems are due to Backhoff-Veraguas, Beiglböck and Pammer (2019). In the last
one the closest law and its distance were known before: from Gozlan, Roberto, Samson, Shu and Tetali
on the line, and from Alfonsi, Corbetta and Jourdain in every dimension. Gozlan and Juillet (2020)
proved the rest, first for laws with compact support. The source asks for joint lower semicontinuity
of the cost and uses laws on the space of laws. The proof of existence and duality here takes convex
combinations of plans that converge at almost every source point, so it needs no topology on the
source. The other results follow from the duality: semicontinuity after a penalty that keeps the
laws in a compact set, and monotonicity from dual functions that are nearly optimal. That monotone
plans are optimal is shown with the law of large numbers, without convexity of the cost. The
gradient in the last theorem comes from the proximal map of a convex function, not from Brenier's
theorem.

Not proved: the version of the existence theorem for other sets of plans (Theorem 2.9 of the
source), attainment in the dual problem, and Lemma 6.1 of the source for convex functions other than
the squared norm.

The [worked example](../MathFinLibExamples/Applications/RepairedCallQuotes.lean) finds the law
closest to the quotes of the first date that is consistent with the quotes of the second.

### Martingale optimal transport: the duality (2026-12-26)

Two `full` entries in benchmarks/no_arbitrage.json: `mf-martingale-transport-duality` and
`mf-martingale-transport-duality-vector`. Modules `Probability/Martingales/MartingaleTransport`,
`Models/ModelFree/SemistaticDuality` and `Probability/Laws/LinearGrowth`,
`Probability/Laws/LinearGrowthApproximation`.

- The calls of the dates `0, …, n` give the laws of the prices at these dates. Let these laws have
  first moments and increase in convex order. For a path payoff that is lower semicontinuous and at
  least `-C (1 + ‖s‖)`, the least expectation over the martingale laws with these marginals is
  attained. It equals the supremum of the prices of static
  positions in cash, the asset and finitely many calls which, with a trading strategy, stay below
  the payoff on every path (`MartingaleTransport.isLeast_erealIntegral_callPortfolios`). The upper
  bound is the statement for superhedges, for payoffs that are upper semicontinuous and at most
  `C (1 + ‖s‖)` (`MartingaleTransport.isGreatest_erealIntegral_callPortfolios`).
- A pricing measure of a market with unit numéraire that gives the quoted calls their prices puts
  the payoff between the two bounds
  (`Market.IsPricingMeasure.erealIntegral_mem_Icc_of_price_europeanCall`).
- For prices in a finite-dimensional space the static claims are the continuous functions of linear
  growth, or any class of them that satisfies `MartingaleTransport.IsHedgingClass`.

The theorem is due to Beiglböck, Henry-Labordère and Penkner (2013) for one asset; Zaev (2015) has a
duality for transport under general linear constraints, martingales included. The proof here is
another one: M. Riesz's extension theorem along the hedges and the payoff, as in the proof of Strassen's theorem,
then compactness of the martingale laws. It uses no transport duality without the martingale
constraint.

Not proved: that a best hedge exists, the shape of an optimal law (the left-curtain
coupling, monotonicity), stability in the marginals for more than two dates, and payoffs of a path in continuous time.

The [worked example](../MathFinLibExamples/Applications/ForwardStartBounds.lean) bounds a
forward-start call when only the calls of two dates are quoted.

### Stochastic Volterra equations: the solution notion (2026-12-25)

Two new `full` entries in benchmarks/stochastic_calculus.json, from
[`VolterraEquation.lean`](../MathFinLib/Probability/Brownian/SDE/VolterraEquation.lean).
`IsVolterraSolution` is the notion of a solution of
`X_t = g_t + ∫₀ᵗ b(t, s, X_s) ds + ∫₀ᵗ σ(t, s, X_s) dB_s`: an adapted process with continuous paths
that satisfies the equation almost surely at each time, with the Itô integral taken for each `t` of
its own integrand. On every path the drift is integrable over `(0, t]` and the integrand of the
noise is square integrable; the integrand is also predictable.

- `sc-volterra-kernel-one`: for the convolution equation with the kernel `1` and a forcing that is
  constant in time, the solutions are those of the stochastic differential equation.
- `sc-volterra-square-integrable-kernel`: for a measurable kernel that is square integrable on
  `(0, T]` and coefficients that are jointly measurable and bounded on bounded sets of states, a
  solution is an adapted process with continuous paths that satisfies the equation. The
  integrability of the integrands need not be asked.

Existence and uniqueness for other kernels are the entries of the section above. Hölder continuity of
the paths is not proved. A solution whose paths are not continuous is not covered. The question MF-OP-001, on pathwise uniqueness
in the rough Heston variance equation, can now be stated with this notion; it stays open.

### Verification for the HJB equation on an infinite horizon (2026-12-25)

One `full` entry: `sc-hjb-verification-infinite-horizon` in benchmarks/stochastic_calculus.json. New
modules `Probability/Brownian/SDE/HJBVerificationInfinite` and
`Probability/Brownian/SDE/HJBVerificationDiscounted`.

Proved for a controlled diffusion that runs for ever or until its state leaves an open domain, with
rewards discounted at a rate `δ` of any sign. The reward is a number in `[-∞, ∞]`.

- If `v` is a classical supersolution of the stationary equation, a control has at most the expected
  reward `v x`, provided the negative part of `exp (-δ t) v (X_t)` satisfies a transversality
  condition along its path. A control with this reward attains the equation at almost all times
  (`IsStationarySupersolution.hamiltonian_ae_eq`).
- A control that attains the equation at almost all times, has `v` at most the payoff at its exit, a
  transversal positive part and a reward that is not `-∞` has at least the reward `v x`. So `v x` is
  the greatest reward over any class of controls with the first condition that contains it
  (`IsStationarySupersolution.isGreatest`).
- The lower bound needs no supersolution: the inequality has to hold along the path of the control
  only. With equality along the path, `v` equal to the payoff at the exit, both transversality
  conditions and a reward that is not `-∞`, they give the value of a control that is not optimal
  (`IsPerpetualControl.expectedReward_discount_eq`).
- For `δ > 0` and a bounded `v` the transversality conditions hold along every path
  (`IsStationarySupersolution.isGreatest_of_bounded`). For `v ≥ 0` the one of the upper bound does.

The same is proved for a value that depends on time and for any starting time
(`IsPerpetualSupersolution.isGreatest`).

Not proved: that a value function is smooth, that a maximiser exists, and the transversality
conditions for an unbounded `v`, apart from the one of the upper bound for `v ≥ 0`. They are
hypotheses.

The [worked example](../MathFinLibExamples/Applications/CappedDividends.lean) finds the best
dividends of a firm that is closed when its surplus is used up, if the cap on their rate is small
compared with the risk. It also has the value of every constant rate, and a firm for which the full
rate is not the best. The best policy for a large cap is not proved.

### The solution of the Feynman–Kac equation is constructed (2026-12-25)

Two new `full` entries in benchmarks/stochastic_calculus.json, `sc-feynman-kac-construction` and
`sc-feynman-kac-construction-scalar`. Modules:
[`FlowDependence`](../MathFinLib/Probability/Brownian/SDE/FlowDependence.lean),
[`SolutionMean`](../MathFinLib/Probability/Brownian/SDE/SolutionMean.lean),
[`KolmogorovBackward`](../MathFinLib/Probability/Brownian/SDE/KolmogorovBackward.lean),
[`TransitionRegularity`](../MathFinLib/Probability/Brownian/SDE/TransitionRegularity.lean),
[`FeynmanKacConstruction`](../MathFinLib/Probability/Brownian/SDE/FeynmanKacConstruction.lean) and
[`ScalarFeynmanKac`](../MathFinLib/Probability/Brownian/SDE/ScalarFeynmanKac.lean) for one real
state, with the limits in [`EveryLpLimit`](../MathFinLib/Probability/Analysis/EveryLpLimit.lean).
Blueprint: `thm:feynman-kac-variable-coefficient`, which was a frontier node.

Proved for `dX = b(t,X) dt + σ(t,X) dB` with finitely many states and Brownian motions, and
`u(t,x) = e^{−r(T−t)} E[g(X_T)]` for the solution that is at `x` at the time `t`, with a constant
rate `r`:

- If `b` and `σ` are continuous, with continuous derivatives in the state of the orders one and two
  that are bounded on bounded intervals of time, and `g` has bounded continuous derivatives of these
  orders, then `u` is of class `C^{1,2}` on `[0,T] × ℝⁿ` and solves
  `u_t + b·u_x + ½ tr(σσᵀu_xx) = ru`, `u(T,·) = g`
  (`MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasC12On_feynmanKacValue`). It is the
  only solution that is continuous and of polynomial growth
  (`MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff`). The matrix `σσᵀ`
  may be degenerate.
- For Lipschitz coefficients every classical solution of polynomial growth is the expectation of its
  terminal value, which may have a kink (`MathFinLib.eqOn_feynmanKacValue`).
- For Lipschitz coefficients and a continuous `g` of polynomial growth `u` is continuous in time and
  state up to the time `T` (`MathFinLib.continuous_feynmanKacValue`). If moreover `b`
  and `σ` are continuous in time and state, and the mean `E[g(X_T)]` has derivatives in the state of
  the orders one and two that are continuous, and bounded on `[0,T'] × ℝⁿ` for each `T' < T`, then
  `u` solves the equation before `T`
  (`MathFinLib.exists_hasC12On_feynmanKacValue_of_forall_lt`).
- For one real state the same existence and uniqueness are stated with ordinary derivatives
  (`MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue`,
  `MathFinLib.eq_feynmanKacValue_of_hasDerivAt`).

The example `PathwiseDelta` now also shows that in a local volatility model with smooth coefficients
the discounted mean of a smooth payoff solves the pricing equation, that a solution of polynomial
growth is that mean, and that at time zero it is `Market.price` of the claim under the measure for
which the asset solves the equation. That this measure is a pricing measure is not proved.

Not proved: that the expectation solves the equation for a payoff with a kink, such as that of a call
or a put (the usual argument takes derivatives of the transition law, for a diffusion matrix bounded
away from zero). Also not: a rate that depends on time and state, a source term, derivatives of `g`
that grow, and a domain with a boundary.

### The solution of an equation is differentiable in its starting point (2026-12-25)

Two new `full` entries in benchmarks/stochastic_calculus.json, `sc-sde-flow-derivative` and
`sc-sde-mean-derivative-start`. Modules:
[`ContinuousFlow`](../MathFinLib/Probability/Brownian/SDE/ContinuousFlow.lean),
[`FlowDerivative`](../MathFinLib/Probability/Brownian/SDE/FlowDerivative.lean),
[`FlowSecondDerivative`](../MathFinLib/Probability/Brownian/SDE/FlowSecondDerivative.lean) and
[`ScalarFlow`](../MathFinLib/Probability/Brownian/SDE/ScalarFlow.lean) for one real state, on the
moments in [`LpEstimate`](../MathFinLib/Probability/Brownian/SDE/LpEstimate.lean) and the calculus in
[`EveryLp`](../MathFinLib/Probability/Analysis/EveryLp.lean) and
[`FiniteDimensionalCalculus`](../MathFinLib/Probability/Analysis/FiniteDimensionalCalculus.lean).
Blueprint: `thm:sde-flow-derivative`, which was a frontier node.

Proved for `dX = b(t,X) dt + σ(t,X) dB` with finitely many states and a finite Brownian family with
continuous paths, the coefficients jointly measurable and bounded at `x = 0` on each `[0, T]`. Where
solutions are constructed, the filtration contains the null sets at time zero.

- If the coefficients are Lipschitz in the state, there are solutions `X^x` from all points `x` such
  that `x ↦ X^x` is continuous on every path
  (`MathFinLib.FilteredIto.IsLipschitzCoeff.exists_continuous_solutions`).
- If they are moreover differentiable in the state with Hölder continuous derivatives, `x ↦ X^x_t` is
  continuously differentiable on every path, and the derivative `Y^x` solves the linearised equation
  (`MathFinLib.FilteredIto.IsHolderDifferentiableCoeff.exists_isSDEFlow_hasFDerivAt`). Its moments of
  every order are bounded uniformly in `x`
  (`MathFinLib.FilteredIto.IsTangentFlow.exists_lintegral_runningSup_rpow_le`).
- If the derivatives of the coefficients are differentiable and Lipschitz, `x ↦ Y^x` is
  differentiable in every `Lᵖ`, uniformly on `[0, T]`, and the derivative solves the twice linearised
  equation
  (`MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow`).
  Bounded continuous derivatives of the orders one and two are enough
  (`MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_of_contDiff`).
- For Lipschitz coefficients that are differentiable in the state, and `g` differentiable and
  Lipschitz, the derivative of `x ↦ E g(X^x_T)` is `E g'(X^x_T) ∘ Y^x_T`
  (`MathFinLib.FilteredIto.IsTangentFlow.hasFDerivAt_integral_comp`). For one real state it is the
  number `E g'(X^x_T) Y^x_T` (`MathFinLib.FilteredIto.IsTangentFlow.hasDerivAt_integral_comp`).

The example `PathwiseDelta` gives the delta of a smooth payoff in a local volatility model without a
closed formula, as a mean along the same simulated paths as the price.

Not proved: that the second derivative exists on every path, the composition property of the flow in
two times, that the flow is invertible, the case of derivatives that are Hölder continuous only on
compact sets, and the delta of a payoff with a kink.

### Viscosity solutions and comparison (2026-12-25)

Three new `full` entries. `mf-ishii-theorem-on-sums`
([TheoremOnSums](../MathFinLib/Probability/Analysis/Viscosity/TheoremOnSums.lean)): for finitely
many upper semicontinuous functions on locally closed sets whose sum minus a function `φ`, `C²` at
the point, has a local maximum there, the closed superjets contain the components of the gradient of
`φ` together with operators bounded by the Hessian of `φ`. The proof takes sup-convolutions and uses
Jensen's lemma and Alexandrov's theorem. The case of two functions and the penalty `α‖x − y‖²/2` is
Ishii's lemma.

`mf-viscosity-stability-locally-uniform`
([ViscositySolution](../MathFinLib/Probability/Analysis/Viscosity/ViscositySolution.lean)): a
locally uniform limit of viscosity solutions solves the limit equation, without convergence of a
derivative. The module defines sub- and supersolutions of `F (x, u, Du, D²u) = 0` by `C²` test
functions, gives the form with jets, and shows that a `C²` function on an open set is a viscosity
solution of a degenerate elliptic equation exactly when it is a classical one.

`mf-viscosity-comparison-discounted-hjb`
([ViscosityComparison](../MathFinLib/Probability/Analysis/Viscosity/ViscosityComparison.lean)): for
`δu − sup_a (b_a·Du + ½ tr(σ_aσ_aᵀD²u) + f_a) = 0` on the whole space, with `δ > 0`, a
nonempty set of controls, drifts and volatilities that are Lipschitz with one constant and bounded
at `0` uniformly in the control, and running rewards `f_a` that are uniformly equicontinuous and
bounded above at every point, a subsolution bounded above lies below every supersolution bounded
below. So there is at most one bounded viscosity solution
(`IsViscositySolution.eq_of_hjbOperator`). The module has the comparison on open sets with boundary
values, for a discount rate that depends on state and control, and for operators that satisfy the
structure condition of the User's Guide. At the derivatives of a `C²` function, without discount and
reward, the operator of one diffusion is the generator that the library uses for the Zakai equation
and in Itô's formula (`diffusionOperator_eq_zakaiGenerator`).

The [worked example](../MathFinLibExamples/Applications/PriceLevelTarget.lean) is a contract on a
price index when only a bound on inflation is known. The largest cost has a kink at the target. It
is the only bounded viscosity solution of its equation, which has no bounded classical solution if
inflation can move, and has unbounded classical solutions if inflation can exceed the discount rate.
There is no noise in it, so the equation is of first order.

Not proved: the existence of a viscosity solution (Perron's method); equations with a finite
horizon; comparison without the bounds, for example for solutions of linear growth; that the value
function of a control problem with noise solves its equation; equations with jumps; boundary
conditions in the viscosity sense.

### Alexandrov's theorem and unique risk contributions (2026-12-25)

Three new `full` entries. `mf-alexandrov-second-order-expansion`
([AlexandrovTheorem](../MathFinLib/Probability/Analysis/AlexandrovTheorem.lean)): a convex function
on an open convex set of a finite-dimensional real inner product space has a second-order expansion
at almost every point of the set, with a positive semidefinite symmetric operator, and every choice
of subgradients is differentiable there with this derivative
(`ConvexOn.ae_exists_hasFDerivAt_subgradient`). The module has the case of a semiconvex function and
the comparison of two expansions at a local maximum of the difference.

`mf-coherent-risk-gradient-unique-scenario` and `mf-euler-contributions-ae-unique`
([ScenarioGradient](../MathFinLib/Risk/ScenarioGradient.lean)): on a finite state space a coherent
risk measure has a gradient at a loss exactly when the loss has only one worst-case scenario, and
the gradient is this scenario. At almost every vector of sizes all worst-case scenarios give the
lines of a firm the same contributions, which are the Euler allocation. The
[worked example](../MathFinLibExamples/Applications/TiedScenarios.lean) has two desks and four
equally likely scenarios. At equal sizes the charge of one desk can be anything from `4` to `6`,
next to them it is `4` or `6`, and with sizes from a law with a density it is determined with
probability one.

Not proved: a second derivative in a neighbourhood, or anything about the singular part of the
second derivative of a convex function; the contributions at a given vector of sizes; an infinite
state space; that the derivative of the contributions is `0` almost everywhere for expected
shortfall.

### The Itô–Lévy formula (2026-12-25)

Two new `full` entries in benchmarks/stochastic_calculus.json and one in
benchmarks/poisson_processes.json. Ten new modules: `MarkIntegral`, `JumpIntensity`, `JumpMeasure`,
`MarkedPointMeasure`, `PoissonRandomMeasureAtoms`, `ItoLevyFormula`, `ItoLevyGenerator` and
`PoissonItoLevy` in `Probability/Jumps`, `Probability/Analysis/NatValuedMeasure` and
`Models/Jumps/JumpDiffusionIto`.

- `sc-ito-levy-formula`: a jump-diffusion `X` has the drift `b`, the volatility `σ`, both adapted with
  continuous paths, and compound Poisson jumps of rate `Λ` and law `ν`. For every `f` of class `C²`,
  almost surely for all `t`, `f (X_t)` is given by Itô's formula with the sum of the jumps of `f (X)`
  (`JumpDiffusionDrivers.ito_levy_formula_jumps`). If `σ` and `f'` are bounded, and `f` is bounded or the
  jumps have a first moment, then `f (X_t) − f (X_0)` minus the time integral of
  `b f' + ½σ² f'' + Λ ∫ (f (x + y) − f (x)) ν(dy)` is a martingale
  (`JumpDiffusionDrivers.martingale_generator`). For unbounded coefficients it agrees almost
  surely, for all `t`, with a local martingale if `∫ |f (x + y) − f (x)| ν(dy)` is locally bounded in `x`
  (`JumpDiffusionDrivers.exists_isLocalMartingale_generator`).
- `sc-ito-levy-infinite-activity`: for every σ-finite `ν` with `∫ min(|y|, 1) ν(dy)` finite, also an
  infinite one, there is a process with constant drift and volatility whose jumps are the points of a
  Poisson random measure of intensity `dt ⊗ ν` (`exists_isItoLevyProcess_poissonRandomMeasure`), and it
  solves the martingale problem of its generator for `f` with `f` and `f'` bounded.
- `pp-poisson-random-measure-points`: for marks in a standard Borel space and a σ-finite `ν`, a
  Poisson random measure of intensity `dt ⊗ ν` is almost surely the counting measure of a countable
  set of points, with at most one point at each time
  (`IsPoissonRandomMeasure.ae_exists_eq_count_restrict`).

The general form is `IsItoLevyProcess.ito_levy_formula`. The coefficients are predictable, the jump is
a predictable field of the time and the mark, `f` is `C²` on an open set, and the random measure of
the jumps has the intensity `dt ⊗ ν` for the filtration (`HasJumpIntensity`), which does not ask for
independent increments. It rests on the compensation formula for predictable fields
(`HasJumpIntensity.aestronglyMeasurable_lintegral_and_eq`).

[`StochasticVolatilityJumpDrift`](../MathFinLibExamples/Applications/StochasticVolatilityJumpDrift.lean)
shows that the drift which compensates the jumps for a constant volatility makes the discounted price
a local martingale for every predictable, locally bounded volatility.

Not proved: the formula for compensated small jumps, `∫ ∫ γ (dN − dt ν(dy))` with only `∫ γ² dν`
finite, so that processes whose jumps have infinite variation are not covered; the formula for several
such processes at once with their generator; and the pricing equation of a jump-diffusion
([#133](https://github.com/formal-applied-math/mathfinlib/issues/133)).

### Local time (2026-12-25)

Three `full` entries: `sc-ito-tanaka-meyer` and `sc-stochastic-fubini-integrator` in
benchmarks/stochastic_calculus.json, `mf-call-time-value-local-time` in benchmarks/black_scholes.json.
Four new modules.

- For a finite measure and a complete filtration a semimartingale with continuous paths has a local
  time, unique at each level up to indistinguishability. It grows only while the process is at the
  level (`MathFinLib.IsSemimartingale.exists_isLocalTime`, `MathFinLib.IsLocalTime.ae_eq`).
- For a convex function on the line the Itô–Tanaka–Meyer formula has the left derivative in the
  stochastic integral and half the integral of the local time against the second derivative measure
  (`MathFinLib.IsLocalTime.ito_tanaka_meyer`). The occupation times formula holds for all times and
  all measurable `g ≥ 0` outside one null set (`MathFinLib.IsLocalTime.lintegral_pathMeasure_eq`).
- A stochastic Fubini theorem for every integrator, jumps included, and bounded integrands. The
  jointly measurable version of the integrals and the integrability of its positive part are
  hypotheses, and the equation is for one time (`MathFinLib.IsIntegralOperator.stochFubini`).
- The time value of a call is half the mean local time at the strike, for a price which is a
  continuous martingale (`MathFinLib.Dupire.callSurface_sub_eq_integral_localTime`) and in a market
  with unit numéraire
  (`MathFinLib.Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime`).

Not proved: regularity of the local time in the level, and the local time of a process with jumps.

The [worked example](../MathFinLibExamples/Applications/StopLossStartGain.lean) finds the error in a
hedge that holds the stock only above the strike: its mean shortfall is the time value of the call.

### Corollaries of put–call parity (2026-12-25)

One new `full` entry in benchmarks/contracts.json, `mf-parity-corollaries`, on two modules.

[`ParityBounds.lean`](../MathFinLib/Pricing/ParityBounds.lean) works in every model where the
discounted underlying at `T` is integrable with mean `S₀`. With a nonnegative discount factor the
call is worth at least `max (S₀ − K D(T)) 0` and the put at least `max (K D(T) − S₀) 0`
(`value_europeanCall_ge_of_integral`, `value_europeanPut_ge_of_integral`); with a dividend yield `q`
the same holds with `S₀ e^{−qT}` in place of `S₀` (`value_europeanCall_ge_of_yield_martingale`,
`value_europeanPut_ge_of_yield_martingale`). For `D(T) ≠ 0` the forward is worth zero exactly at
`F = K + (C(K) − P(K)) / D(T)` (`value_forward_eq_zero_iff_of_integral`), and two strikes give `D(T)`
(`discount_eq_of_two_strikes`). The lower bounds with discrete dividends in
[`DividendProcess.lean`](../MathFinLib/Models/BlackScholes/DividendProcess.lean) now follow from the
model-free ones, with unchanged statements.
[`Price.lean`](../MathFinLib/Models/BlackScholes/Price.lean) now imports `ParityBounds.lean`, and
`bsCallPrice_nonneg` and `bsCallPrice_ge_forward_lower_bound` follow from
`value_europeanCall_ge_of_integral`. `Market.price_butterfly_nonneg`
([`Spreads.lean`](../MathFinLib/Models/ModelFree/Spreads.lean)) now goes through
`Contract.value_nonneg`. The three statements are unchanged.

[`AmericanParity.lean`](../MathFinLib/Models/Binomial/AmericanParity.lean) proves
`S − K ≤ C − P ≤ S − K e^{−nr}` in the binomial tree without dividends, for `r ≥ 0` and `K ≥ 0`:
for the call and the put with the same early-exercise dates (`bermudanPrice_call_sub_put_mem_Icc`)
and in particular for American options (`americanPrice_call_sub_put_mem_Icc`).

Not proved: the American bounds outside the tree or with dividends, and a least-squares fit of the
forward and the discount factor to many quotes.

### Callable convertible bonds with default (2026-12-25)

One new `full` entry in benchmarks/credit.json, `mf-convertible-bond-tree`
([`ConvertibleBond.lean`](../MathFinLib/Models/Credit/ConvertibleBond.lean)).
In each step of the tree the stock moves up, moves down, or the issuer
defaults. The up and down probabilities are the survival probability times those of the default-free
tree at the rate `r + λ`, so the rollback is the default-free one at that rate plus a recovery leg,
for `u ≠ d` (`creditOnePeriodPrice_eq`). For `0 < d < e^{r+λ} < u` and `λ > 0`, and a physical law
of i.i.d. draws that gives all three moves positive probability, this law is a pricing measure of
the market of the stock and the money market (`isPricingMeasure_creditPathLaw`).

For `0 < d < e^{r+λ} < u` and `λ ≥ 0` the tree value `max (min Q₁ Q₂) Q₃` is the value of a
game: the holder picks a conversion time, the issuer a call time, and explicit stopping times form a
saddle point (`convertibleBondPrice_saddle`, `convertibleGameValue_optimal`). The bond for a pair of
stopping times is a contract with one payment, valued in the market.

For `0 < d < e^{r+λ} < u`, `λ ≥ 0`, a conversion ratio `κ > 0` and a recovery `R ≥ 0`, the bond is
worth at most the straight defaultable bond plus `κ` American calls struck at `F/κ`, whatever the
call price (`convertibleBondPrice_le_bond_add_americanCall`). It is worth exactly that when also
`r + λ ≥ 0`, the face `F` and the stock price are non-negative, and the call price is out of reach
before maturity (`convertibleBondPrice_eq_bond_add_americanCall`).
The [worked example](../MathFinLibExamples/Applications/ConvertibleForcedConversion.lean) treats
forced conversion: before maturity, once the shares are worth the call price, the bond is worth
exactly the shares and calling at once is optimal for the issuer. On a two-step tree the issuer's
call is worth 12, the difference between 102 and 90.

Not proved: coupons, dividends, a holder's put, a notice period, a default intensity that depends on
the stock price, the general Dynkin game for adapted payoff processes, and the limit in the step
length.

### Gap options and compound options (2026-12-25)

Two new `full` entries in benchmarks/exotic_options.json, `mf-gap-option-price` and
`mf-compound-option-geske`
([`CompoundOption.lean`](../MathFinLib/Models/BlackScholes/CompoundOption.lean)). Both hold in the
Black–Scholes market under every pricing measure, with a constant dividend yield.

The gap call and put are worth the Black–Scholes formula with `d₁` and `d₂` at the trigger and the
cash leg at the strike. The claims are the contracts `gapCall` and `gapPut`
(`price_gapCall_of_isPricingMeasure`, `price_gapPut_of_isPricingMeasure`). Both prices come from one
formula with a sign (`price_gapOption_of_isPricingMeasure`).

A compound option is a call or put on a European call or put. One formula with two signs prices the
four of them at a given critical price (`price_compoundOption_of_isPricingMeasure`). For a call on a
call the critical price is constructed, and the result is Geske's formula
(`price_callOnCall_of_isPricingMeasure`). The payoff at the first date contains the Black–Scholes
price of the underlying option. That price is its conditional value
(`condExp_max_eq_bsDivOptionFormula`), and without dividends it is `Market.priceAt` of the European
option (`compoundOption_payoff_ae_eq_priceAt`), under a pricing measure up to `T₂`.

The [instalment example](../MathFinLibExamples/Applications/InstalmentCall.lean) shows that a call
paid in two instalments, the second optional, has a first instalment plus discounted second
instalment never less than the price of the call: the excess is the price of the put on it.

An underlying put has exactly one critical price when the first strike is positive and below the
discounted second one (`existsUnique_criticalPrice_put`). Not proved: the identification with
`Market.priceAt` when there are dividends.

### The Student-t copula and its tail dependence (2026-12-25)

`mf-student-t-copula-tail-dependence` (`full`), in
[StudentTCopula](../MathFinLib/Probability/Dependence/StudentTCopula.lean), for `ρ² < 1` and `ν > 0`:

- The bivariate Student-t law, defined by its density, is the law of `(ρY + s(Y) W, Y)` for
  independent `Y ~ t_ν` and `W ~ t_{ν+1}`, with `s(y) = √((1 − ρ²)(ν + y²)/(ν + 1))`
  (`studentTPair_eq_map`). Its margins are `t_ν`.
- Its copula is a copula, has the joint law at the quantiles as its distribution function, and is
  unchanged by reflecting both coordinates (`isCopula_studentTCopula`, `studentTCopula_real_Iic`,
  `studentTCopula_map_one_sub`).
- Its upper and its lower tail dependence coefficients both equal
  `λ = 2 t_{ν+1}(−√((ν + 1)(1 − ρ)/(1 + ρ)))` (`tendsto_studentTCopula_upperTail`,
  `tendsto_studentTCopula_lowerTail`), and `λ > 0` (`studentTTailDependence_pos`). The coefficient of
  the Gaussian copula is `0` for a loading with `ρ² < 1`.

Not proved: a rate for the tail limits, the copula of more
than two names, the ends `ρ = ±1`, and the representation of the pair as a normal pair divided by a
common random scale.

In the [worked example](../MathFinLibExamples/Applications/JointDefaultStudentT.lean) two names
default with probability `p` each. For every `M` the joint default probability under a Student-t
copula is more than `M` times the one under a Gaussian copula once `p` is small enough, for every
Student-t correlation in `(−1, 1)` and every Gaussian correlation in `[0, 1)`.

### Two-date competitive storage (2026-12-25)

One new `full` entry in benchmarks/commodities.json, `mf-competitive-storage`
([`CompetitiveStorage.lean`](../MathFinLib/Models/Forwards/CompetitiveStorage.lean)). An inventory
that cannot be negative is carried from a supply `z` to a random harvest `H` at the unit cost `k`.
With inverse demand `D` the forward is `F(I) = E[D(H + I)]`, and in equilibrium
`F(I) ≤ D(z − I) + k`, with equality if `I > 0`.

The equilibrium exists and is unique (`existsUnique_isEquilibrium`). Its convenience yield is the
library's `convenienceYield` at the floor `Sbar = F(0) − k` (`IsEquilibrium.yield_eq`), and nothing
is stored exactly when `Sbar ≤ D(z)` (`IsEquilibrium.eq_zero_iff`). The spot is `storageSpotPrice`
at the floor `F(I) − k` (`IsEquilibrium.spot_eq`). With positive inventory the forward is below
`F(0)` and falls strictly as supply rises (`IsEquilibrium.forward_lt_forward_zero`,
`IsEquilibrium.forward_lt`). An equilibrium stores at most half the supply (`IsEquilibrium.le_half`).
The isoelastic demand, infinite at zero, is an instance (`existsUnique_isEquilibrium_isoelastic`).

The yield is the stockout component only, zero whenever something is stored. The Kaldor–Working
yield at positive stocks, from the service value of inventory, is not modelled.

Not proved: the infinite-horizon stationary equilibrium, interest, spoilage, and the case where
`E[D(H)]` is infinite.

### One Itô integral (2026-12-25)

The Itô integral is defined once, for a Brownian motion relative to a filtration
([`ItoIntegral.lean`](../MathFinLib/Probability/Brownian/Ito/Filtered/ItoIntegral.lean)); the
general construction is Granville Gu's. The second construction, for a Brownian motion on its own
filtration, is deleted, and that case is the instance `IsPreBrownianReal.isFilteredPreBrownian`. The
corpus entries on the integral, its brackets, Riemann sums, the characterisation of the stochastic
integral, stochastic Fubini and Girsanov's theorem hold for any such filtration. Entries that rest on
martingale representation keep the Brownian filtration, which they need. The HJM model and the
identification of the Wiener integral are still stated on the Brownian filtration.

`sc-ito-infinite-local-martingale` is now
[`ItoHalfLine.lean`](../MathFinLib/Probability/Brownian/Ito/Filtered/ItoHalfLine.lean): for a
square-integrable predictable integrand on the half-line, the integral has a version with every path
continuous, a martingale of the filtration completed by the null sets.

### One Itô formula (2026-12-24)

The corpus entries on Itô's formula are stated on the general theory: a Brownian motion, or a finite
family of independent ones, of a filtration. `sc-thm-7.1.1` is the textbook theorem for every `C²`
function, at all times up to the horizon at once, with the local Itô integral; `sc-thm-7.1.2` is the
time-dependent one. The formulas for one Brownian motion on its own filtration are deleted, with the
second construction of a localised Itô integral that they used. Removed entries and their
replacements are listed in [migration-v4.md](migration-v4.md). The dated sections below this one
record earlier states of the library and name declarations that no longer exist.

### The forward equation of the Ornstein–Uhlenbeck density (2026-12-25)

One new `full` entry in benchmarks/interest_rates.json, `mf-ou-forward-equation`
([`OUSemigroupForward.lean`](../MathFinLib/Probability/Brownian/SDE/OUSemigroupForward.lean)). The
transition density of `dX = −κX dt + σ dW` from a point is an explicit Gaussian (`ouDensity`). It
satisfies `∂_t p = −∂_y J[p]` with the flux `J[p] = −κy·p − ∂_y(½σ²p)` (`ouDensity_continuity_eq`),
which is the Fokker–Planck equation (`ouDensity_forward_eq`).

From any finite initial law `μ` the density is the mixture `p_t` (`ouMarginalDensity`). It is
nonnegative and keeps the mass of `μ`. For a bounded measurable payoff
`⟨f, p_t⟩ = ⟨P_t f, μ⟩` (`integral_mul_ouMarginalDensity`), and the same holds in the printed form
for an initial law with a density (`integral_mul_integral_ouDensity`). For a law with a finite first
moment and a `C²` test function bounded with its two derivatives,
`d/dt ⟨f, p_t⟩ = ⟨Lf, p_t⟩` (`hasDerivAt_integral_mul_ouMarginalDensity`). The proof moves both
pairings to `μ` and uses the backward equation there.

The [two-scenario example](../MathFinLibExamples/Applications/TwoRateScenarios.lean) checks every
hypothesis for `f = sin` and an initial law of two atoms, and reads the integral of the unbounded
`Lf` against `p_t` off a closed form.

Not proved: the pointwise equation for `p_t` from a general law, that `p_t` is the law of a solution
started from `μ`, and uniqueness for the forward equation.

### The exit of a Brownian motion from an interval (2026-12-25)

One `full` entry, `bm-exit-interval` in `benchmarks/brownian_motion.json`. The library had optional
stopping for stopping times bounded by a horizon. The new module
[OptionalStopping](../MathFinLib/Probability/Martingales/OptionalStopping.lean) proves
`E[X_τ] = E[X_0]` for a right-continuous martingale and an almost surely finite stopping time, which
may be unbounded, when the stopped process is uniformly integrable
(`Martingale.integral_stoppedValue_of_uniformIntegrable`), with the bounded stopped process as a
case (`Martingale.integral_stoppedValue_of_bounded`).

[ExitInterval](../MathFinLib/Probability/Brownian/ExitInterval.lean) applies it to the exit time `τ`
of a Brownian motion from `(lo, hi)` with `lo < 0 < hi`. The exit time is finite almost surely
(`IsBrownianReal.ae_hittingAfter_compl_Ioo_ne_top`). The path falls to `lo` before it first reaches
`hi` with probability `hi/(hi − lo)` (`IsBrownianReal.measureReal_exists_le_before_hittingAfter_Ici`),
and the mean exit time is `−lo·hi` (`IsBrownianReal.integral_exitTime_Ioo`). Not proved: the law of
`τ`, and optional stopping conditional on the information at an earlier stopping time.

In the [worked example](../MathFinLibExamples/Applications/StopLossTarget.lean) a position without
drift is closed at a loss of `L` or a gain of `G`. It gains with probability `L/(L + G)`, the bound
that the credit-line example proves for every strategy whose loss never exceeds `L`, on a finite
horizon, and its mean holding time is `L·G/σ²`.

### The density and the mode of the large-pool loss (2026-12-25)

One `full` entry, `mf-large-pool-density-mode` (`benchmarks/credit.json`), in
[VasicekLossDensity](../MathFinLib/Risk/Credit/VasicekLossDensity.lean). The large-pool loss of the
one-factor Gaussian model is `p(F) = oneFactorPD π ρ F`, and its distribution function is the
Vasicek curve `measureReal_oneFactorPD_le`. For `ρ ∈ (0, 1)`:

- The law of `p(F)` is Lebesgue measure on `(0, 1)` weighted by the density Vasicek (2002) prints
  after eq. (5) (`map_oneFactorPD_eq_withDensity`), and that density is the derivative of the
  distribution function (`hasDerivAt_measureReal_oneFactorPD_le`).
- The exponent is quadratic in `Φ⁻¹(x)`. For `ρ ≠ 1/2` its completed square
  (`largePoolLossDensity_eq_exp_sub_sq`) gives the shape he states: unimodal for `ρ < 1/2` with mode
  `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))` and U-shaped for `ρ > 1/2`. At `ρ = 1/2` the exponent is linear in
  `Φ⁻¹(x)` (`largePoolLossDensity_half`), and the sign of `Φ⁻¹(π)` decides: the density decreases
  for `π < 1/2` and increases for `π > 1/2`.

Not proved: a density for unequal loans or a random recovery. A finite pool has a discrete loss.

In the [worked example](../MathFinLibExamples/Applications/TypicalPoolLoss.lean) the most likely
default rate of a pool is below the median, and the median is below the expected rate, for `π` and
`ρ` below `1/2`.

### The Gaussian copula: tails, loading and Li's default times (2026-12-25)

Two `full` entries in `benchmarks/credit.json`, on the one-factor Gaussian copula `C_ρ` of
`gaussianFactorCopula`.

`mf-gaussian-copula-tail-loading`, in
[GaussianCopulaLimits](../MathFinLib/Probability/Dependence/GaussianCopulaLimits.lean):

- For `ρ² < 1` two names have no upper and no lower tail dependence. Both reduce to
  `N₂(t, t; r)/Φ(t) → 0` as `t → −∞` for `r² < 1`
  (`tendsto_bivariateNormalCDF_diag_div_Phi`), which also covers negative correlations.
- `ρ ↦ C_ρ(u)` is continuous on `[−1, 1]` at every `u`
  (`continuousOn_gaussianFactorCopula_real_Iic`). The limits are the independence copula at `0` and
  the comonotonicity copula at `1` and at `−1`.
- A standardized Gaussian vector with one common correlation `r ∈ [0, 1]` has the copula `C_√r`
  (`copulaOf_eq_gaussianFactorCopula`).

`mf-li-default-times-gaussian-copula`, in [LiModel](../MathFinLib/Models/Credit/LiModel.lean):
Li's default time is the Cox default time driven by the clock `−log(1 − Φ(X))`. For
`ρ ∈ [−1, 1]` each name keeps its own credit curve (`measure_lt_liDefaultTime_gaussianFactorVec`),
the default times have the copula `C_ρ`, and their joint distribution function is `C_ρ` at the
names' default probabilities. The proofs read `coxDefaultTime` through `coxDefaultTime_le_iff` and
`cumHazard_coxDefaultTime`, now public in [Cox](../MathFinLib/Models/Credit/Cox.lean).

Not proved: a rate for the tail limits, convergence in `ρ` uniformly in `u`, equicorrelated vectors
with a negative correlation, and default times under a general correlation matrix.

In the [worked example](../MathFinLibExamples/Applications/JointDefaultGaussian.lean) two names
default by the horizon with probability `p` each. Every joint default probability in `[p², p]` is
attained at some loading in `[0, 1]`. For `ρ² < 1` the probability of the second default given the
first tends to `0` as the horizon shrinks.

### The law of the iterated logarithm for Brownian motion (2026-12-25)

`bm-thm-5.3.5` moves from `reduced_core` to `full` (#50). The structure that had the limsup as a
field is gone. The new module
[IteratedLogarithm](../MathFinLib/Probability/Brownian/IteratedLogarithm.lean) proves, for every
`IsBrownianReal` process `B`, that almost surely `limsup B_t / √(2t log log t) = 1` as `t → ∞`
(`IsBrownianReal.ae_limsup_div_sqrt_log_log`). The limsup is a real one, and Lean gives the value
`0` to the limsup of a function that is not eventually bounded above, so the value `1` contains the
upper bound.

The new `full` entry `bm-iterated-logarithm-cluster-set` adds the set of cluster points of the
quotient: it is `[−1, 1]`, also as `t → 0` with `log log (1/t)`. The module also has the liminf, the
crossings of every continuous boundary `g` with `|g(t)| ≤ c √(2t log log t)`, `c < 1`, at
arbitrarily large times, those of `c √t` at large and at small times, and the laws at small times
for the increments after an almost surely finite stopping time.

The upper bound uses the reflection principle and the Chernoff bound, the lower bound the
independent increments and the lower Mills bound `x/(1 + x²) · φ(x) < Φ(−x)`. That bound,
`Φ(−x) ~ φ(x)/x` and `log Φ(−x)/x² → −1/2` are new in
[NormalMillsRatio](../MathFinLib/Probability/Gaussian/NormalMillsRatio.lean).

In the [worked example](../MathFinLibExamples/Applications/SquareRootStop.lean) the price of a
Black–Scholes stock is at or below a stop at the distance `c √t` from its median path with the
probability `Φ(−c/σ)` at each single date `t > 0`. Almost surely the stop is met at once and again
at arbitrarily late dates, whatever `c` is.

Not proved: whether the path exceeds the boundary `√(2t log log t)` itself at arbitrarily large
times, and the integral test which decides such questions; Strassen's functional law; the law for
random walks, for Brownian motion in several dimensions and for continuous local martingales.

### The premium-included delta of FX options (2026-12-25)

One new `full` entry, `mf-fx-premium-included-delta`, in benchmarks/volatility_smile.json; module
[`FxPremiumIncludedDelta`](../MathFinLib/Markets/FxPremiumIncludedDelta.lean). The source is
Bossens, Rayée, Skantzos and Deelstra, §3.1–§3.2 and Appendix B, with Reiswich and Wystup, eq. (9),
for the definition, §1.4, Table 3, for the at-the-money strikes and deltas and §1.5 for the strikes
of a given delta.

- `fxPremiumIncludedDelta V S = V' S − V S / S` is the delta net of a premium paid in the foreign
  currency. For the Garman–Kohlhagen call and put it is `(K/S) e^{−r_d τ} Φ(d₂)` and
  `−(K/S) e^{−r_d τ} Φ(−d₂)`, derived from the contract values `bsDivCallPrice` and `bsDivPutPrice`.
- The delta-neutral straddle has strike `F e^{σ²τ/2}` for the Black–Scholes delta
  (`deriv_bsDivStraddle_eq_zero_iff`) and `F e^{−σ²τ/2}` for the premium-included delta
  (`fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff`).
- A premium-included call delta below the at-the-money one has a strike on each side of the
  at-the-money strike (`exists_two_strikes_fxPremiumIncludedDelta_call`), and a put delta has exactly
  one strike (`existsUnique_strike_fxPremiumIncludedDelta_put`).

The [application](../MathFinLibExamples/Applications/UsdJpyAtTheMoney.lean) reads the paper's
dollar–yen quote: its at-the-money strike is between 92.5 and 92.6 yen, against 94.6 to 94.7 with
the Black–Scholes delta.

Not proved: a volatility that depends on the strike, that a call level has exactly two strikes, and
the strike at which the premium-included call delta is largest.

### The Burkholder–Davis–Gundy inequalities and the moments of Itô integrals (2026-12-25)

Three new `full` entries: `sc-burkholder-davis-gundy` and `sc-ito-integral-moments` in
benchmarks/stochastic_calculus.json and `cm-doob-llogl` in benchmarks/continuous_martingales.json.
Modules: [`BurkholderDavisGundy`](../MathFinLib/Probability/Martingales/BurkholderDavisGundy.lean),
[`ItoMoments`](../MathFinLib/Probability/Brownian/Ito/Filtered/ItoMoments.lean) and
[`DoobLLogL`](../MathFinLib/Probability/Martingales/DoobLLogL.lean). Blueprint:
`thm:burkholder-davis-gundy` and `thm:ito-integral-moments`.

Proved, with all moments as integrals in `[0, ∞]`:

- For an adapted continuous local martingale `M` from zero with bracket `A` and every `p > 0`, the
  moments `E sup_{t ≤ T} |M_t|^p` and `E A_T^{p/2}` are at most `2^{p(p+5)/2+1}` times each other
  (`MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le`,
  `MathFinLib.IsLocalBracket.lintegral_rpow_le`). The same holds over all times
  (`MathFinLib.IsLocalBracket.lintegral_iSup_rpow_le_and`).
- For a process `dM = ∑ⱼ φⱼ dBʲ` on `[0, T]` and every `p > 0`, the maximum has a finite `p`-th moment
  exactly when `|M_0|` and the root of the energy, `(∫₀ᵀ ∑ⱼ φⱼ² ds)^{1/2}`, have one
  (`MathFinLib.HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff`).
- Predictable integrands for which the root of the energy has a finite mean, and an integrable start
  known at time zero, give a true martingale with continuous paths for the filtration with the null
  sets added (`MathFinLib.HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top`). The Itô
  isometry asks for a finite mean of the energy itself.
- `E sup_{t ≤ T} ‖X_t‖ ≤ e/(e−1) (1 + E ‖X_T‖ log⁺ ‖X_T‖)` for martingales with right-continuous paths
  in a Banach space, under a probability measure
  (`MeasureTheory.Martingale.lintegral_iSup_le_posLog_le`).

The example `LargestLoss` applies the inequalities at `p = 1` to a self-financing portfolio without a
credit limit, with an integrable cost and a finite mean root of its integrated squared exposure: its
mean gain is zero, and the mean of its largest loss is at most 16 times that mean root.

Not proved: the inequalities for martingales with jumps, the best constants, and a converse of the
bound at exponent one.

### The American put of the binomial tree converges (2026-12-25)

`thm:crr-american-put-limit` leaves the frontier
([`AmericanLimit.lean`](../MathFinLib/Models/Binomial/AmericanLimit.lean)). For positive spot,
volatility and maturity and any real strike and rate, the American put prices of the
Cox–Ross–Rubinstein markets converge to the American put price of the Black–Scholes market, whose
Brownian motion has continuous paths (`tendsto_americanPrice_crrMarket_europeanPutPayoff`). Both are
`Market.americanPrice`, the supremum over stopping rules, under any pricing measures of the market
and of the trees with many steps. The same holds for every payoff of the spot that is bounded and
uniformly continuous in the log price. For a positive strike the premium for early exercise of the
put converges (`tendsto_americanPrice_sub_price_crrMarket_put`). The Bellman prices of the tree
converge uniformly in the spot.

The limit theorem behind it speaks of no market. Let the reward be bounded and uniformly continuous,
and the horizon finite. The values of stopping random walks converge to the value of stopping a
process with stationary independent increments, jumps allowed, if the characteristic functions of the
increments do
([`IndependentIncrements.lean`](../MathFinLib/Models/BlackScholes/American/Stopping/Bermudan/IndependentIncrements.lean)).
The walks are stopped on a coarse grid of dates, the values on one grid converge by weak convergence
of the increments, and the grid is refined.

Three `full` entries in `american_options.json`: `mf-crr-american-put-limit`,
`mf-crr-american-put-premium-limit` and `mf-random-walk-stopping-values-limit`. Existing theorems
became more general: the American price of the binomial market for any payoff of the spot
(`americanPrice_market_coinFlipMeasure`) and under every pricing measure; the American put price of
the Black–Scholes market under every pricing measure and for any real strike and rate, now for
`σ > 0` where it asked `σ ≠ 0`; and the convergence of Bermudan values for any positive mesh that
tends to `0` and any bounded reward that is right-continuous in time
(`tendsto_stoppingValue_exerciseGrid`).

Not proved: a rate of convergence, American claims that are unbounded in the spot or jump (the call
with dividends, digitals), dividends in the tree, several assets, and the limits of the exercise
boundary and of the hedge of the tree.

### Donsker's invariance principle and the path of the binomial tree (2026-12-25)

Three `full` entries, `bm-donsker-invariance` in benchmarks/brownian_motion.json and
`mf-crr-path-limit` and `mf-crr-one-touch-limit` in benchmarks/binomial.json, for the frontier node
`thm:donsker-invariance` (issue #978).

* [`Donsker.lean`](../MathFinLib/Probability/Brownian/Donsker.lean): for each `n` let `n` steps be
  independent with mean 0 and variance 1, and let their squares be uniformly integrable. The walks,
  divided by `√n` and linearly interpolated, converge in law in `C([0, 1])` to Brownian motion. The
  laws of the steps in a row may differ. The general theorems are for rows of real steps or of random
  vectors under the condition of Lindeberg, on `[0, ∞)`, and the limit is a continuous Gaussian
  process with independent increments, given as a random path.
* [`DonskerMaximum.lean`](../MathFinLib/Probability/Brownian/DonskerMaximum.lean): the probability
  that the walk reaches `a√n` within `n` steps converges to `2 P(N ≥ a)` for `a > 0`.
* [`LindebergCLT.lean`](../MathFinLib/Probability/Laws/LindebergCLT.lean) proves Lindeberg's central
  limit theorem for rows, [`OttavianiInequality.lean`](../MathFinLib/Probability/Discrete/OttavianiInequality.lean)
  the maximal inequality, and
  [`PathSpaceConvergence.lean`](../MathFinLib/Probability/Laws/PathSpaceConvergence.lean) a criterion
  for convergence in law of continuous paths.
* [`CRRInvariance.lean`](../MathFinLib/Models/Binomial/CRRInvariance.lean): the log-spot of the
  Cox–Ross–Rubinstein tree converges in law as a path to `σ W_t + (r − σ²/2) t`, for any real `r`. For
  the tree of two assets the correlation of the moves becomes the correlation of the Brownian motions.
  The market prices of a one-touch in the trees, with the barrier watched at the dates of the tree,
  converge to its market price in the Black–Scholes market, with the barrier watched at all times.

The value of the one-touch and of the no-touch in the Black–Scholes market is in
[`BarrierClaimPrice.lean`](../MathFinLib/Models/BlackScholes/BarrierClaimPrice.lean)
(`value_oneTouch`, `value_noTouch`, `price_exDividend_oneTouch_of_isPricingMeasure`).
[`OneTouchOnTree.lean`](../MathFinLibExamples/Applications/OneTouchOnTree.lean) gives the limit for a
sample contract, and shows that a one-touch is worth two digital calls when `r = σ²/2`.

Not proved: a rate of convergence, and the limit of other barrier contracts in the trees.

### Poisson processes from waiting times, and Poisson random measures (2026-12-25)

Four new `full` entries in benchmarks/poisson_processes.json, and two which now speak of processes.
Modules in `Probability/Jumps`: `PoissonWaitingTimes`, `PoissonMarks`, `PoissonRandomMeasureLaplace`,
`PoissonRandomMeasureExistence` and `PoissonRandomMeasureCounts`, all new, with `PoissonSuperposition`
and `PoissonThinning`.

- `pp-poisson-process-from-waiting-times`: a process counts the arrivals of some i.i.d. `Exp(r)`
  waiting times if and only if it is almost surely equal, for all times at once, to a Poisson process
  of rate `r > 0` (`exists_isArrivalCount_iff`). The converse of `pp-prop-3.3.6` is one half of it.
  Such waiting times always have a count, and so do all i.i.d. nonnegative ones with a finite positive
  mean (`isArrivalCount_arrivalCount_of_iid`).
- `pp-thm-3.3.9` and `pp-thm-3.3.10`: the sum of two independent Poisson processes is a Poisson
  process (`IsPoissonProcess.add`), and i.i.d. marks, independent of its path, split one into two
  independent ones (`IsPoissonProcess.thinned_streams`). Both entries stated the laws at one time
  before.
- `pp-poisson-random-measure-exists`: there is a Poisson random measure for every σ-finite intensity
  (`exists_isPoissonRandomMeasure`), so the hypothesis of the `sc-levy-*` entries can be met for every
  σ-finite `ν` (`exists_poissonRandomMeasure`). The definition is equivalent to the one with
  independent counts of finitely many disjoint sets (`isPoissonRandomMeasure_iff_iIndepFun_count`).
- `pp-poisson-random-measure-laplace`: `E[exp(−∫ f dN)] = exp(−∫ (1 − exp(−f)) dm)` for every measurable
  `f ≥ 0` and every intensity `m` (`IsPoissonRandomMeasure.lintegral_exp_neg_lintegral`).
- `pp-poisson-random-measure-counts`: the numbers of jumps with marks in pairwise disjoint sets of
  finite intensity are independent Poisson processes
  (`PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess`), and almost surely no two jumps share an
  instant (`PoissonRandomMeasure.ae_count_instant`).

[`WrittenDownBond`](../MathFinLibExamples/Applications/WrittenDownBond.lean) prices a bond that loses
a fraction of its claim at every credit event, and
[`OrderFlow`](../MathFinLibExamples/Applications/OrderFlow.lean) asks how long a market maker waits on
each side.

Not proved: that the law of a Poisson random measure is determined by the Laplace functional, and the
enumeration of its jumps as a sequence of times and marks. That it is almost surely a sum of point
masses, for the time axis with standard Borel marks, is in the section above.

### Rho from the payoff (2026-12-25)

One new `full` entry in benchmarks/black_scholes.json, `mf-bs-pathwise-rho-lipschitz`
([`PathwiseRho.lean`](../MathFinLib/Models/BlackScholes/PathwiseRho.lean)). For a payoff `f` that is
Lipschitz in the terminal price, and positive spot, volatility and maturity, the discounted expected
payoff has rate derivative `e^{−rτ} τ E[f'(S_T) S_T − f(S_T)]`
(`hasDerivAt_discounted_integral_bsTerminal_r`). The payoff need not be differentiable: it is so at
almost every terminal price (`ae_differentiableAt_bsTerminal`), and the difference quotients have an
integrable bound. For the call the formula has the value `K τ e^{−rτ} Φ(d₂)` of the closed form
(`pathwiseRho_call`).

In [`PayoffFlow.lean`](../MathFinLib/Models/BlackScholes/PayoffFlow.lean) one lemma,
`sum_mul_price_nonneg_of_payoff`, takes a linear inequality between integrable payoffs to the same
inequality between prices. The monotone, antitone and convex cases for integrable payoffs follow
from it, and the six call and put
theorems in the spot and the strike are their instances, with unchanged statements.

Not proved: the derivative in the maturity from the payoff, and a rho for payoffs that are not
Lipschitz, such as digitals.

### The Malliavin derivative on Brownian paths (2026-12-25)

Three new `full` entries. `sc-malliavin-derivative`
([`MalliavinDerivative.lean`](../MathFinLib/Probability/Gaussian/MalliavinDerivative.lean)): for an
isonormal Gaussian process `W`, the derivative `D f(W h₁, …, W hₙ) = ∑ᵢ ∂ᵢf(W h₁, …, W hₙ) hᵢ`, for
`f` of class C¹ with exponential growth, is closable in L² (`isClosable_smoothMalliavinGraph`). Its
closure is `malliavinDeriv`, and `D φ(F) = φ'(F) DF` for a Lipschitz `φ` of one variable
(`HasMalliavinDeriv.comp_lipschitz`). `sc-malliavin-ito-duality`
([`BrownianDerivative.lean`](../MathFinLib/Probability/Brownian/Malliavin/BrownianDerivative.lean)):
the Wiener integral of finitely many independent Brownian motions up to `T` is such a process
(`isIsonormal_wienerIsometry`), the derivative has a jointly measurable version, and
`E[F ∑ⱼ ∫₀ᵀ φʲ dBʲ] = ∑ⱼ E[∫₀ᵀ Dʲ_t F φʲ_t dt]` for predictable square-integrable `φʲ`.
`mf-bs-delta-lipschitz-weight`
([`MalliavinDelta.lean`](../MathFinLib/Models/BlackScholes/MalliavinDelta.lean)): the stock price
has the derivative `D_s S_t = σ S_t` for `s ≤ t` (`hasMalliavinDeriv_gbmValue`), and in the
Black–Scholes model the delta of a Lipschitz payoff `φ` is `E[e^{−rT} φ(S_T) B_T/(S₀σT)]`
(`hasDerivAt_integral_discounted_pathAssets`).

The modules also have a density criterion (`HasMalliavinDeriv.map_absolutelyContinuous`), the case
of a call payoff (`HasMalliavinDeriv.setIntegral_inner_eq_integral_posPart_mul`) and a chain rule
for Lipschitz functions of several variables with coefficients that exist and are not identified.
`measurePreserving_fst_trimMeasure` now holds for every filtration; it was stated for the natural
one.

The smooth functions of compact support give the same closure as the class used
(`graph_malliavinDeriv_eq_closure_hasCompactSupport`), so this is the operator of the textbooks.

Not proved: a product rule on the domain of the closure, derivatives of higher order, the adjoint
(the Skorokhod integral), and a comparison of the derivatives for two horizons. Payoffs with a jump,
such as digitals, are not covered.

### The vanna-volga price and the broker strangle (2026-12-25)

Two new `full` entries, `mf-vanna-volga` and `mf-broker-strangle`, in benchmarks/volatility_smile.json;
module [`FxVannaVolga`](../MathFinLib/Markets/FxVannaVolga.lean). The source is Bossens, Rayée,
Skantzos and Deelstra, §3.3 and §4.1.

- The three hedging strategies (half an at-the-money straddle, a risk reversal, a butterfly) have a
  matrix of vega, vanna and volga whose determinant is `−2 S² T φ(0) φ(d)² d³ / σ²` at strikes with
  `d₁ = 0, d, −d` (`det_greekMatrix`). The strikes of delta `±Δ ≠ ±1/2` are such
  (`isDeltaStrikes_flat`). So exactly one portfolio has given Greeks (`hasVolGreeks_portfolio_iff`).
- The vanna-volga price has the two forms of eq. (19) (`price_eq`, `price_eq_marketPrices`), and a
  portfolio of the three strategies gets its market price (`price_strategies`).
- One volatility gives a call and a put, together, their smile value; it is unique and lies between
  the two smile volatilities, for any strikes (`exists_brokerStrangleVol`).
- The vega-weighted volatility solves eq. (12) read as an equality, and is the mean of the wing
  volatilities at strikes with opposite `d₁`.

The [application](../MathFinLibExamples/Applications/VannaVolgaWings.lean) takes a quoted smile,
assumes that its wing volatilities hold at the strikes of delta ±1/4 at the at-the-money volatility
(the hedge strikes of §4; the quotes belong to strikes with delta ±1/4 at their own volatility,
premium included, with a foreign rate), and shows that the method returns the prices of that
call and put at those volatilities.

Not proved: any no-arbitrage or replication statement about the method, the attenuation factors of
eq. (21), a foreign interest rate, the premium-included delta, and the broker strangle with strikes
that move with its volatility.

### The SVI slice-crossing quartic (2026-12-24)

`mf-svi-crossing-quartic` (module `MathFinLib/Models/ModelFree/SVI/Market/SliceCrossing.lean`)
formalises Gatheral–Jacquier's crossing reduction (Quantitative Finance 14(1) (2014), §3.4,
Lemma 3.3). With the paper's coefficients `crossingAlpha` and `crossingBeta`, leaving
`√((k − m₁)² + σ₁²)` on one side and squaring the slice equality twice shows that every
log-strike where the two raw SVI total variances agree is a real root of the explicit quartic
`crossingQuartic` (`eval_crossingQuartic_of_variance_eq`). The quartic has degree at most four
(`natDegree_crossingQuartic_le`), so two slices whose quartic is not the zero polynomial cross
in at most four points (`crossing_encard_le_four`, bounded through
`Polynomial.ncard_rootSet_le`). When the quartic has no real root the slices never meet, the
continuous variance difference keeps one strict sign, and a dominance witness at a single
log-strike fixes it everywhere (`variance_lt_of_eval_crossingQuartic_ne`, by the intermediate value
theorem). The strict order lifts to the SVI-smiled call price at a positive strike `K` when the
lower slice's total variance is positive at `log K` (`bsSmile_lt_of_eval_crossingQuartic_ne`).
For butterfly-free slices — the slices the market realisation realises — it lifts to the
realised markets: the two slices are realised by markets with unit numéraire and forward one,
and at every positive strike the call at maturity one is worth strictly more in the second
(`exists_market_call_lt_of_eval_crossingQuartic_ne`), through
`SVI.exists_market_of_butterflyFreeFormula` and the strict monotonicity of the total-variance
call.

The no-root condition is sufficient and not necessary (the paper's Remark 3.1).
`MathFinLibExamples/Applications/RaisedSmile.lean` lifts a slice with `b > 0` and `σ > 0` by a
constant `c > 0`: the two slices never meet, and the quartic has a real root exactly when
`c ≥ 2bσ`. The same file proves the smiles `a + √(k² + 1)` free of butterfly arbitrage for `a ≥ 4`
and applies the market form to `a = 4` and `a = 5` with nothing assumed
(`exists_markets_unitSmile`).

Not proved: butterfly-freeness of general slices, which the market form assumes; the polynomial-sign
engine that would decide the no-root condition on given parameters is not wired in. One `full`
entry is added to `volatility_smile.json`.

### The filter of a hidden regime (2026-12-24)

One `full` entry, `mf-regime-filter` (`benchmarks/quantitative_risk_management.json`), in
`MathFinLib/Probability/Discrete/RegimeFilter.lean`. A regime moves as a finite Markov chain and
emits an observation in a countable set. The filter updates the law of the regime at time 0 by
Bayes' rule with the first observation; at each later date it predicts by the switching
probabilities and then updates. `RegimeFilter.posterior_eq_cond` proves that its weights are the
conditional probabilities of the regime given the observations so far, under the path law
`markovPathMeasure` of the pair (regime, observation). `RegimeFilter.cond_next_observation` gives
the conditional law of the next observation as a mixture over the regimes. Neither needs a positivity
hypothesis. `RegimeFilter.isStationary_transitionMatrix_iff` proves that the prediction step fixes
exactly the laws that are `FiniteMarkov.IsStationary` for the transition matrix, and
`RegimeFilter.predict_eq_self_iff` computes the stationary law of two regimes from their switching
probabilities.

`MathFinLibExamples/Applications/RegimeAlarm.lean` applies the filter to days with a large loss. In
its two-regime market one such day raises the probability of another on the next day from 1/40 to
323/5000.

Not covered: observation laws with densities, the estimation of the switching probabilities, and
the detection delay `ln(1/α)/D` of the source.

### The normalized price is a mean plus a covariance (2026-12-25)

One `full` entry, `mf-market-pricing-kernel-covariance`, in
`MathFinLib/Choice/Portfolio/MarketSDF.lean` (corpus counts 1549 to 1550, full 1510 to 1511). The
kernel is `Market.sdf Q T`, the density of `Q` against `P` on the events known at `T` times the
deflator `N 0 / N T`. For a payoff `X` known at `T`, with `X` and the kernel square integrable
under `P`, `IsPricingMeasure.price_eq_expectation_add_cov` proves
`E_Q[(N 0 / N T) X] = E_P[sdf] E_P[X] + Cov_P(sdf, X)`, and
`IsPricingMeasure.price_div_sdf_eq_expectation_add_cov` divides by the mean of the kernel, which
gives the right side `E_P[X] + Cov_P(sdf, X) / E_P[sdf]` (Bagaria, ch. 6, eq. (6.18)).
`IsPricingMeasure.integral_sdf_pos` proves that mean positive. With `u'(W) = μ sdf` and `μ ≠ 0` as
a hypothesis, `IsPricingMeasure.price_div_sdf_eq_expectation_add_cov_of_marginalUtility` states
the shift as `Cov_P(u'(W), X) / E_P[u'(W)]`.

Not proved: the source calls the ratio a forward price, and no forward contract is constructed.
`Inflation.KernelGap.forwardMeasure_mean_eq_add_cov` has the same shape for a forward measure
defined by a numéraire, over any probability measure. Here the kernel is built from a pricing
measure (`IsPricingMeasure`), and its positive mean is proved rather than assumed.

Worked example: [CompleteLogMarket](../MathFinLibExamples/Applications/CompleteLogMarket.lean).

### The Clayton copula is a copula (2026-12-24)

One `full` entry, `qrm-clayton-copula` in `benchmarks/quantitative_risk_management.json`. The
library had the Clayton function `C_θ(u, v) = (u^(−θ) + v^(−θ) − 1)^(−1/θ)` and its limits. The new
module [ClaytonCopula](../MathFinLib/Probability/Dependence/ClaytonCopula.lean) builds the measure
`claytonCopula θ` for `θ > 0` as the law of `![x, t(x, y)]`, where `x` and `y` are independent
uniforms on `(0, 1)` and `t(x, ·)` inverts the conditional distribution function
`G(x, w) = x^(−θ−1) (x^(−θ) + w^(−θ) − 1)^(−1−1/θ)`. It proves that this law is a copula
(`isCopula_claytonCopula`) and that its distribution function is `C_θ` for `u, v ∈ (0, 1]`
(`claytonCopula_real_Iic`). The mass of a rectangle is `∫₀^u G(x, w) dx = C_θ(u, w)`, and the
second margin is the case `u = 1`.

At `(0, v)` with `0 < v < 1` the closed form in real powers is positive
(`claytonCopulaFun_zero_coord`) while a copula gives `0`, so the agreement leaves the zero
coordinates out. Not proved: the range
`θ ≤ 0`, dimensions above two, and the Archimedean-generator and gamma-frailty constructions.

In the [worked example](../MathFinLibExamples/Applications/JointDefaultClayton.lean) two loans
default together under this copula. The probability of the second default given the first tends to
`2^(−1/θ)` as the names get safer, and to `0` under independence.

### The bond yield under the forward measure, and the cash-settled swaption (2026-12-25)

Two `full` entries, `mf-contract-bond-yield-convexity-adjustment` and
`mf-contract-cash-settled-swaption`, from `MathFinLib/Models/Rates/ConvexityAdjustment.lean`.

- The yield per period `discYield n x = x^(-1/n) - 1` is convex in the price of the bond, so the
  yield at the forward price is at most the mean yield under the `T₀`-forward measure
  (`HasBondPrice.discYield_forward_le_integral`), and the contract which pays the yield at `T₀` is
  worth at least the discounted forward yield (`HasBondPrice.discYield_forward_le_value`; Hull,
  lecture slides, ch. 30, slides 2–4). The bond price is positive, and the discounted yield is
  integrable. No model of the short rate is assumed.
- The cash-settled payer swaption pays `annCash n δ S · (S - K)⁺`, with the annuity of a flat curve
  at the swap rate `S` (Bagaria, §15.4). With `K ≥ 0` it is worth at most the physically settled
  swaption if the last bond yields at least the swap rate whenever the option is exercised
  (`SwapModel.value_cashSettledPayerSwaption_le`), and at least the physically settled one if the
  last bond yields at most the swap rate then (`SwapModel.le_value_cashSettledPayerSwaption`).

Not proved: the size of the yield adjustment, the case of a curve which rises in some exercised
states and falls in others, and the growth of the difference between the settlements with the
volatility. Bagaria's exercise claims the first inequality at the forward strike without a condition
on the curve. In the example
[CashOrPhysicalSettlement](../MathFinLibExamples/Applications/CashOrPhysicalSettlement.lean) the
curve falls and the inequality is reversed. The example does not impose Bagaria's on-average
agreement of the two annuities; a variant that does, checked numerically and not in Lean, keeps the
ratio 36/35.

### The explicit finite-difference step as a trinomial tree step (2026-12-25)

One `full` entry, `mf-explicit-finite-differences`, in `benchmarks/binomial.json`. The module is
[`ExplicitFiniteDifferences`](../MathFinLib/Models/Binomial/ExplicitFiniteDifferences.lean).

- One step of the explicit scheme on a log-price grid combines three neighbouring values with the
  weights of the trinomial tree of mean `ν Δt` and variance `σ² Δt − (ν Δt)²`
  (`fdExplicitStep_eq_trinomialProb`). Where they are non-negative, the step is a discounted mean
  under `trinomialLaw` (`fdExplicitStep_eq_integral_trinomialLaw`).
- The weights are non-negative, and the step keeps the order of grid functions, exactly when
  `|ν| dx ≤ σ²` and `σ² Δt ≤ dx²` (`trinomialWeights_fdExplicitStep_nonneg_iff`,
  `monotone_fdExplicitStep_iff`). The step then takes values bounded by `s` to values bounded by
  `D s` (`abs_fdExplicitStep_le`).
- Let the discount factor `D` of a step have `D(0) = 1` and `D'(0) = −r`. As `Δt` and `dx` tend to
  zero, the rate of change of a twice differentiable function in one step tends to
  `(σ²/2) u'' + ν u' − r u` (`tendsto_fdExplicitStep_sub_div`). From the Black–Scholes
  call prices, one step therefore makes an error of `o(Δt)` (`tendsto_fdExplicitStep_bsCallPrice`).

The [application](../MathFinLibExamples/Applications/GridTimeSteps.lean) finds the number of time
steps a year that a grid with 2.5% spacing needs at 20% volatility, 64, and bounds the effect of an
error in the grid values over one year.

Not proved: convergence over a fixed maturity, a rate, a grid with a boundary, and the implicit and
Crank–Nicolson schemes, which the frontier node `thm:finite-difference-scheme` asks for.

### One theory of stochastic differential equations and one Feynman–Kac formula (2026-12-24)

Three new `full` entries, `sc-sde-holder-diffusion-exists-unique`, `sc-exponential-affine-transform`
and `sc-heston-existence-uniqueness-in-law`, in benchmarks/stochastic_calculus.json. Twelve entries
are restated on the common theory, most of them with fewer hypotheses, and five that had become cases
of others are removed ([list](migration-v4.md#corpus-entries-that-were-removed)). Modules in
`Probability/Brownian/SDE/`: `ItoSolution`, `PicardIteration`, `Pasting`, `ScalarSolution`,
`ScalarComparison`, `HolderSolution`, `LinearEquation`, `SquareRootDiffusion`, `FeynmanKac`,
`ExponentialAffine`; and `Models/StochVol/Heston/State` and `PricingEquation`.

The library had several notions of solution and several Feynman–Kac formulas. Now a solution of
`dX = b(t, X) dt + σ(t, X) dB` is `IsSDESolution`, for finitely many coordinates and Brownian motions
on any filtration. For coefficients that are integrable along continuous paths, a solution is the
same as a continuous adapted process with the start and the Itô differential of the equation
(`isSDESolution_iff_hasItoDifferential`).

Proved:

- Existence and uniqueness for Lipschitz coefficients on a filtration that contains the null sets at
  time zero, in the form of the textbooks for one Brownian motion (`sc-thm-8.2.5`).
- For a real state, a Lipschitz drift and `∑ⱼ (σⱼ(t, x) − σⱼ(t, z))² ≤ A (|x − z| + |x − z|²)`:
  existence on `[0, ∞)`, uniqueness, and comparison of two solutions
  (`IsHolderCoeff.exists_unique_solvesSDE`, `HolderCoeff.ae_forall_le`). Lipschitz coefficients are a
  case (`HolderCoeff.of_lipschitzWith`), so the comparison theorem holds for them. The square-root
  diffusion is another case, for all signs of `κ` and `θ` (`exists_isSquareRootDiffusion`). From a
  nonnegative start it stays nonnegative when `κθ ≥ 0` (`IsSquareRootDiffusion.ae_forall_nonneg`).
- The Feynman–Kac formula for an Itô process, a rate that is a process, and a solution of the pricing
  equation that is smooth before the horizon only, adapted along the process, tends to its terminal
  value and is dominated by an integrable variable, as a conditional expectation at every time
  (`HasItoDifferential.condExp_discounted_eq`). The formula for
  a diffusion with a killing rate, for the Heston model and for the Cox–Ingersoll–Ross bond are cases.
- The exponential-affine transform with complex coefficients
  (`HasItoDifferential.condExp_affineExp`), from which come the Heston characteristic function and the
  Cox–Ingersoll–Ross bond price.
- The Heston equation, for all parameters: a solution on `[0, ∞)` from every start known at time zero,
  on a filtration that contains the null sets at time zero (`Heston.exists_solvesSDE`), pathwise
  uniqueness (`Heston.sdePathwiseUnique`), and exactly one law of the solution for each law of the
  start (`Heston.existsUnique_isWeakSolutionLaw`, `sc-heston-existence-uniqueness-in-law`).
- The reflected equation on each `[0, T]`, on a filtration that contains the null sets at time zero,
  with several Brownian motions, Lipschitz coefficients that depend on time and a square-integrable
  random start `y ≥ 0` known at time zero (`ReflectedSDE.exists_isReflectedSDESolution`).

The proof for the Hölder case keeps the argument of Granville Gu's earlier files for the
Cox–Ingersoll–Ross equation: the functions of Yamada and Watanabe, here for the positive part, and
Lipschitz approximations of the diffusion coefficient, here its averages over short intervals.

Not proved: a general modulus of continuity of Yamada and Watanabe, locally Lipschitz coefficients,
that the conditional expectation of a payoff solves the equation
(proved since for smooth data, `sc-feynman-kac-construction`), and existence for general Riccati
systems. The rate of convergence `(2 (T L_b² + L_σ²) T)ⁿ / n!` of the Picard iterates was in the
earlier theory and is not in the library any more.

### Martingale representation without a second moment (2026-12-25)

Three `full` entries: `gir-mrt-local` and `gir-mrt-integrable-claim` in
benchmarks/girsanov_finance.json, `mf-integrable-claim-hedge` in benchmarks/no_arbitrage.json.
Modules `PredictableRepresentation` and `LocalMartingaleRepresentation` in `Probability/Brownian`,
`Probability/Brownian/Ito/Filtered/ItoDifferentialLocalisation` and
`Pricing/IntegrableClaimCompleteness`. Blueprint: `thm:martingale-representation-l1`, until now on
the frontier, is tagged.

- Every local martingale of the filtration generated by finitely many independent Brownian motions
  with continuous paths is almost surely its initial value plus stochastic integrals against them
  (`MathFinLib.FilteredIto.exists_hasItoDifferential_jointNatFiltration`). The integrands are
  predictable for this filtration, and their squares are integrable in time on almost every path. The
  null sets are used only to define the integral. Nothing is asked of the jumps or the moments of the
  local martingale. Conversely, an adapted process with continuous paths that is such an integral is a
  local martingale.
- An integrable variable known at `T` is its mean plus such integrals, and the integrals up to `t` give
  its conditional means (`MathFinLib.FilteredIto.exists_ae_eq_integral_add_sum_localItoMod`).
- Both have a form on every filtration with the predictable representation property: at every horizon
  for local martingales, up to `T` for claims, with `E[F | ℱ₀]` in place of the mean. The property
  itself is equivalent to the representation of the conditional means of all integrable variables
  (`MathFinLib.FilteredIto.hasPredictableRepresentation_iff_forall_integrable`).
- In a market without drift, with as many assets as Brownian motions and an invertible loading matrix,
  every integrable claim is the value at `T` of a self-financing portfolio whose value is a martingale
  (`MathFinLib.exists_isSelfFinancingPortfolio_of_integrable`). The holdings are unique among those
  with a martingale value (`MathFinLib.exists_replicating_holdings_of_integrable`). Its cost is not
  shown to be the least cost over all self-financing portfolios.

Not proved: bounds on the integrands of a martingale with an integrable maximum (the `H¹`
refinement), and a formula for the integrands (Clark–Ocone, `thm:clark-ocone` on the blueprint
frontier).

### Backward stochastic differential equations and recursive utility (2026-12-24)

Three `full` entries: `sc-bsde-lipschitz` and `sc-bsde-comparison` in
benchmarks/stochastic_calculus.json, `mf-stochastic-differential-utility` in
benchmarks/portfolio_and_performance.json. Modules `ItoExpectation`, `BackwardEquation` and
`BackwardComparison` in `Probability/Brownian/SDE`, and
`Choice/Utility/StochasticDifferentialUtility`.

- A backward equation with a square-integrable terminal value and a Lipschitz driver has exactly one
  square-integrable solution on the Brownian filtration with the null sets
  (`MathFinLib.FilteredIto.exists_unique_isBSDESolution_jointNatFiltration`). `Y` may be a vector.
  The filtration enters through its null sets and the predictable representation property only.
- For scalar equations a larger terminal value and a larger driver give a larger solution, on every
  filtration for which the noise is a Brownian family with continuous paths
  (`MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le`). Only one driver has to be Lipschitz. If
  both are Lipschitz drivers (`IsLipschitzDriver`) and both terminal values are square integrable,
  then on the event `{Y_t = Y'_t}` the solutions agree on `[t, T]`, the terminal values agree, and
  `Z = Z'` and `f = f'` along `(Y', Z')` almost everywhere on `(t, T]`
  (`IsScalarBSDESolution.ae_eq_of_eq`).
- The utility process of Duffie and Epstein for a Lipschitz aggregator is the solution of such an
  equation. It exists, is unique, increases with consumption if the aggregator does, and is concave
  if the aggregator is, when the aggregator is a Lipschitz driver along each consumption rate
  involved (`MathFinLib.IsStochasticDifferentialUtility`).

The Lipschitz condition holds at every outcome, where the sources ask it almost everywhere. Not
proved: the Epstein–Zin aggregator, infinite horizons, equations with reflection, and the link with
partial differential equations for Markovian data. Drivers with quadratic growth are in the next
section.

The example [TwoInterestRates](../MathFinLibExamples/Applications/TwoInterestRates.lean) uses
existence and comparison for the cost of a hedge when borrowing costs more than lending earns.

### Backward equations with quadratic growth and trading constraints (2026-12-24)

Five `full` entries: `sc-kazamaki-bmo`, `sc-bmo-exponential-moments` and `sc-bsde-quadratic` in
benchmarks/stochastic_calculus.json, `mf-exponential-utility-constraints` and
`mf-merton-exponential-constraints` in benchmarks/portfolio_and_performance.json. Modules `ClassD`
and `BMOMartingale` in `Probability/Martingales`, `QuadraticEstimates`, `QuadraticComparison`,
`QuadraticBackwardEquation` and `ItoSubmartingale` in `Probability/Brownian/SDE`, and
`Choice/Utility/ConstrainedExponentialUtility`.

- If the bracket of a continuous local martingale `M` that is still to come has a bounded
  conditional mean on `[0, T]`, `exp (M - ⟨M⟩/2)` is a martingale there, and its values at the
  stopping times are uniformly integrable
  (`MathFinLib.IsLocalBracket.martingale_exp_of_condMeanLE`).
- Let `A` be a continuous increasing process, and let `A_T - A_t` have a conditional mean of at most
  `K` for all `t ≤ T`. Then its `n`-th power has a conditional mean of at most `n! Kⁿ`, and
  `exp (l (A_T - A_t))` one of at most `1/(1 - l K)` for `0 ≤ l < 1/K`
  (`MathFinLib.condMeanLE_pow`, `MathFinLib.condMeanLE_exp`).
- A scalar backward equation with a bounded terminal value and a driver that is Lipschitz in `y` and
  locally Lipschitz in `z`, with a constant that grows linearly in `z`, has exactly one solution with
  a bounded `Y` on the Brownian filtration with the null sets
  (`MathFinLib.FilteredIto.IsQuadraticDriver.exists_unique_isScalarBSDESolution_jointNatFiltration`).
  Bounded solutions increase with the data, on every filtration for which the noise is a Brownian
  family with continuous paths.
- An investor with exponential utility holds amounts in a closed set, convex or not, and owes a
  bounded payment. The largest expected utility is that of the wealth minus the starting value of
  such an equation, and the optimal strategies are the projections named by Hu, Imkeller and Müller
  (`MathFinLib.IsEllipticMarket.exists_isGreatest_integral_caraUtility`). The strategies need no
  moment of the exposure, and every bounded predictable one is admissible. Without a payment and
  with deterministic coefficients the value is explicit.

Not proved: Kazamaki's theorem on an infinite horizon, the reverse Hölder inequality, drivers which
are only continuous in `z` (Kobylanski's existence theorem), unbounded terminal values, and power or
logarithmic utility under constraints.

The example [ShortSaleBan](../MathFinLibExamples/Applications/ShortSaleBan.lean) computes what a ban
on short sales and a cap on a position cost, names the best amounts, and shows that the ban does not
lower the seller's price of a claim if the stock has a nonnegative drift.

### Utility maximisation by duality in incomplete markets (2026-12-24)

Six `full` entries: `mf-inada-conjugate`, `mf-abstract-utility-duality`, `mf-kramkov-schachermayer`
and `mf-robust-utility-duality` in benchmarks/portfolio_and_performance.json, `mf-bipolar-l0` in
benchmarks/stochastic_foundations.json, `mf-superhedging-polar` in benchmarks/no_arbitrage.json.
Modules `Choice/Utility/InadaUtility`, `UtilityDuality`, `UtilityDualityOptimisers`,
`MarketUtilityDuality`, `RobustUtilityDuality`, `RobustUtilityMinimax` and `RobustMarketUtility`,
`Pricing/FTAP/SuperhedgingPolar`, `Probability/Analysis/BipolarL0`.

- The bipolar theorem of Brannath and Schachermayer holds for σ-finite measures
  (`MathFinLib.isLeast_polarL0_polarL0`). The space splits into a part where the set is bounded in
  measure and a part where it is hereditarily unbounded.
- A set of gains and a set of laws with superhedging duality for nonnegative claims are a
  superhedging pair (`MathFinLib.IsSuperhedgingPair`). Three markets are cases: finitely many dates,
  continuous prices with localized gains, and locally bounded prices with jumps. Utility duality is
  proved once, for any such pair.
- For a dual pair of sets and an Inada utility the two values are conjugate. If the primal value is
  finite at one positive wealth, it is finite and continuously differentiable at all, and a finite
  dual value has a unique optimiser. If the dual value is finite everywhere, both optimisers exist
  and are unique, and the optimal wealth is `I(y h)` for the dual optimiser `h`
  (`MathFinLib.IsUtilityDualPair.exists_optimisers`). Asymptotic elasticity below one is used only
  to show that the dual value is finite.
- The dual set is the smallest convex, solid and closed set which contains the densities of the
  local martingale laws.
- For a convex set of priors with densities closed in probability, one of which is equivalent to the
  reference measure, a least favourable prior exists: the robust value is the ordinary value under
  it (`MathFinLib.IsPriorSet.exists_robustUtilityValue_eq`). For any dual pair of sets the robust
  value and the infimum of the dual values over all priors are conjugate, with no finiteness assumed
  (`MathFinLib.IsPriorSet.robustDualValue_eq_iSup`,
  `MathFinLib.IsPriorSet.robustUtilityValue_eq_iInf`). For the markets above, if the value under one
  prior equivalent to the reference measure is finite somewhere, the robust value `u` is finite and
  `u(x) = inf (v(y) + x y)` for the infimum `v` of the dual values over the equivalent priors, and
  `v(y) = sup (u(x) - x y)` where `v(y)` is finite, so everywhere if the asymptotic elasticity is
  below one (`MathFinLib.robust_duality_localizedGains`). The assumptions of Schied and Wu on the
  priors are the same (`MathFinLib.isPriorSet_iff`).

Not proved, from the paper of Schied and Wu: `v(y) = sup (u(x) - x y)` where `v(y)` is infinite,
that some wealth attains the robust value and its description by the dual optimiser, the uniqueness
of the dual optimiser, and the derivatives of the two value functions with their limits. Not proved,
from the theorems of Kramkov and Schachermayer: that the dual set consists of the final values of
supermartingale deflators, the dual optimiser as a process and the martingale property of its
product with the optimal wealth, the dual value as an infimum over the densities themselves, and the
bound for the asymptotic elasticity of the primal value. Of the utilities on the whole line only the
exponential one is covered, also with a claim to pay (see the section on exponential hedging).
Consumption is not covered.

The [market comparison](../MathFinLibExamples/Applications/MarketComparison.lean) and the [growth
benchmark](../MathFinLibExamples/Applications/GrowthBenchmark.lean) use the bipolar theorem and the
utility duality. [TwoModels](../MathFinLibExamples/Applications/TwoModels.lean) uses the robust one.

### Exponential hedging and relative entropy (2026-12-24)

Six `full` entries: `mf-exponential-entropy-duality`, `mf-exponential-seller-price-entropy` and
`mf-seller-price-superhedging-limit` in benchmarks/risk_measures.json,
`mf-minimal-entropy-martingale-measure` in benchmarks/no_arbitrage.json,
`sc-martingale-integrals-closed` in benchmarks/stochastic_calculus.json and
`mf-entropy-projection-log-density` in benchmarks/stochastic_foundations.json. Modules
`Probability/Laws/Entropy/LogDensityClosure`,
`Probability/Martingales/Semimartingale/MartingaleGains`,
`Pricing/FTAP/Continuous/MinimalEntropyMeasure` and `Risk/ExponentialEntropyDuality`.

- For finitely many locally bounded prices, jumps included, with an equivalent local martingale law
  of finite entropy, exactly one local martingale law has the least entropy. Its density is
  proportional to the exponential of a gain from trade
  (`MathFinLib.isMinEntropy_finiteEntropyMartingaleLaws_iff`).
- The least `E[exp (γ (H - k))]` over the gains `k` which are martingales under all local martingale
  laws of finite entropy is `exp v`, where `v` is the greatest value of `γ E_Q[H] - H(Q|P)` over
  these laws (`MathFinLib.exists_isLeast_isGreatest_exponentialHedge`). Both are attained, each by
  one optimizer. The claim needs exponential moments of an order above `γ` and of some negative
  order. Bounded gains and admissible gains have the same infimum.
- The seller's indifference price is the greatest value of `E_Q[H] - H(Q|Q₀)/γ`, with `Q₀` the law
  of least entropy. It grows with `γ`. For a claim with exponential moments of both signs under `P`
  and `Q₀` it tends to `E_{Q₀}[H]` for `γ → 0`. For continuous prices and bounded claims it tends to
  the superhedging price for `γ → ∞`.

Not proved: the duality at later times, prices which are not locally bounded, and, for prices with
jumps, that the limit for `γ → ∞` is the superhedging price. This would follow from the density of
the laws of finite entropy (Kabanov and Stricker 2001). There is no criterion for the hypothesis
that a law of finite entropy exists.

In the example [UnlistedClaim](../MathFinLibExamples/Applications/UnlistedClaim.lean) a payment
depends on an unlisted company and is hedged with a listed share which jumps on news. The news is
priced with the quoted probability, the rest with the seller's certainty equivalent.

### Fundamental theorems and superhedging through stochastic integrals (2026-12-24)

Seven `full` entries in benchmarks/no_arbitrage.json: `mf-ansel-stricker`,
`mf-admissible-claims-fatou-closed`, `mf-wealth-processes-emery-convergence`,
`mf-delbaen-schachermayer`, `mf-jump-superhedging`, `mf-optional-decomposition-continuous`,
`mf-second-ftap-integral`. New modules in `Pricing/FTAP/Continuous`: `GeneralGains`, `FatouClosed`,
`WealthClosed`, `DelbaenSchachermayer`, `JumpSuperhedging`, `OptionalDecomposition`,
`IntegralCompleteness`; in `Probability/Martingales/Semimartingale`: `SigmaMartingale`,
`WealthProcesses`.

- Strategies are predictable vectors integrable against the price vector, with a gain bounded below.
  For finitely many prices which are integrators and locally bounded, jumps included, there is an
  equivalent local martingale law if and only if there is no free lunch with vanishing risk
  (`MathFinLib.localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk`). Without local
  boundedness the laws are those under which every admissible gain has a mean of at most zero.
- The superhedgeable claims are Fatou closed (`MathFinLib.isFatouClosed_admissibleGains`). Wealth
  processes whose final values approach a maximal one converge in the semimartingale topology. This
  convergence is due to Cuchiero and Teichmann (Theorem 3.3), who refer to Delbaen and Schachermayer
  for the step from final values to uniform convergence. The proof here switches between two wealth
  processes at finitely many dates.
- A claim bounded below is superhedged from the capital `a` if and only if its mean is at most `a`
  under every equivalent local martingale law (`MathFinLib.exists_le_add_admissibleGain_iff`). If
  some capital is enough, there is a least one, also without local boundedness
  (`MathFinLib.exists_isLeast_superhedge_admissibleGains`).
- For continuous prices that are integrators the notion of a free lunch with vanishing risk is the
  one of the earlier theorems with localized gains, and prices without such a free lunch in the
  earlier sense are integrators. For continuous prices a bounded replicating gain is one vector
  stochastic integral, and a process bounded below which is a supermartingale under all local
  pricing laws has an optional decomposition
  (`MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition`). Its increasing
  process is adapted; that it is predictable is not claimed.

Not proved: that prices without such free lunches for simple strategies are semimartingales, and the
optional decomposition for infinitely many continuous prices. The second theorem and the optional
decomposition for prices with jumps are in a section below.

Worked examples: [CheapestSuperhedge](../MathFinLibExamples/Applications/CheapestSuperhedge.lean),
[CoveredCallFinancing](../MathFinLibExamples/Applications/CoveredCallFinancing.lean),
[CreditLineTarget](../MathFinLibExamples/Applications/CreditLineTarget.lean),
[QuotedClaim](../MathFinLibExamples/Applications/QuotedClaim.lean) and
[SameTargetSameWealth](../MathFinLibExamples/Applications/SameTargetSameWealth.lean).


### Predictable projections and brackets; the Galtchouk–Kunita–Watanabe decomposition (2026-12-24)

Six `full` entries: `sc-predictable-section`, `sc-predictable-projection`,
`sc-predictable-projection-local-martingale`, `sc-predictable-bracket` and
`sc-galtchouk-kunita-watanabe` in benchmarks/stochastic_calculus.json,
`mf-variance-optimal-hedge-jumps` in benchmarks/no_arbitrage.json. New modules:
`PredictableSection`, `PredictableProjection`, `PredictableBracket`, `PredictableBracketIntegral`
and `KunitaWatanabe` in `Probability/Martingales/Semimartingale`, `QuadraticHedge` in
`Pricing/FTAP/Continuous`. The theorems are classical. The measure is finite (a probability measure
for the hedge) and the filtration satisfies the usual conditions.

- A predictable set contains the graph of a predictable time up to a small probability of its
  projection (`MathFinLib.exists_isPredictableTime_section`), so predictable processes are
  determined by their values at predictable times.
- Every measurable process with values in `[0, ∞]` has a predictable projection
  (`MathFinLib.exists_isPredictableLProjection`). A real process has a projection with finite values
  if and only if the projection of its absolute value is finite. The projection of a local
  martingale is the process of its left limits.
- A local martingale `M` with jumps has a predictable bracket `⟨M⟩` if and only if it is locally
  square integrable (`MathFinLib.exists_isPredictableBracket_self_iff`); it is the compensator of
  `[M, M]`. The initial value need not be square integrable, because the bracket compensates
  `M² - M₀²`. If `M` is continuous, `⟨M, N⟩` exists for every local martingale `N` and is `[M, N]`
  (`MathFinLib.exists_isPredictableBracket_covariation_ae_eq`). A predictable `K` has a locally square-integrable integral against `M` if and only if
  `∫ K² d⟨M⟩` is finite on bounded intervals, and `E(∫K dM)² = E∫K² d⟨M⟩` if the integral is a
  martingale. The inequality of Kunita and Watanabe holds for both brackets.
- A square-integrable martingale is its initial value plus an integral against finitely many locally
  square-integrable local martingales plus an orthogonal martingale, and the two parts are unique
  (`MathFinLib.exists_isKunitaWatanabeDecomposition`).
- When prices jump and are locally square-integrable martingales, the hedge with the smallest mean
  square error exists and is unique as a gain (`MathFinLib.exists_forall_isVarianceOptimal_iff`). For one price it holds
  `d⟨V, S⟩ / d⟨S⟩` shares.

Not proved: the optional projection, agreement with `predQuadVariation` of BrownianMotion, risk
minimisation at each time, local risk minimisation for prices with a drift, and that the gains of
`BrownianHedge` are square-integrable gains in the sense of `QuadraticHedge`.

Worked example: [JumpRiskHedge](../MathFinLibExamples/Applications/JumpRiskHedge.lean).

### Change of measure for processes with jumps (2026-12-24)

Five `full` entries: `sc-density-process` and `sc-girsanov-meyer` in
benchmarks/stochastic_calculus.json, `gir-market-price-of-risk-jumps` and
`gir-brownian-density-process` in benchmarks/girsanov_finance.json and
`mf-jump-diffusion-pricing-measures` in benchmarks/jumps_and_variance_swaps.json. Modules `DensityProcess`, `OptionalIntegral`,
`GirsanovMeyer` and `PredictableDensity` in `Probability/Martingales/Semimartingale`,
`Probability/Brownian/Girsanov/GirsanovDensityProcess`, `Pricing/MarketPriceOfRisk` and
`Models/Jumps/JumpDiffusionMeasureChange`. The theorems are classical. The measures are finite and
the filtration satisfies the usual conditions; for the jump-diffusion completeness is enough.

- The density process `Z` of `Q ≪ P` exists and is unique, and an adapted càdlàg `X` is a local
  martingale for an equivalent `Q` if and only if `X Z` is one for `P`
  (`MathFinLib.exists_isDensityProcess`, `MathFinLib.IsDensityProcess.isLocalMartingale_iff`).
- The theorem of Girsanov and Meyer: `M − ∫ Z⁻¹ d[M, Z]` is a local martingale for an equivalent
  `Q`. For `Q ≪ P` there is a correction `C` for a jump of `Z` to zero, in the form of Lenglart:
  every adapted càdlàg process equal to `M − ∫ Z⁻¹ d[M, Z] + C` for `Q`-almost every path is a local
  martingale for `Q` (`MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add`),
  and the process itself is one if `1/Z` is bounded on bounded time intervals along `P`-almost every
  path (`MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_add`).
- For `Z = Z₀ ℰ(L)` the drift of a special semimartingale changes by the compensator of `[M, L]`, if
  there is one (`MathFinLib.IsDensityProcess.isCanonicalDecomposition_of_isCompensator`). For a
  Brownian motion this is Girsanov's theorem, for a filtration under the usual conditions and a
  locally bounded predictable drift. That the density has a mean of at least one is a hypothesis
  there (`MathFinLib.isFilteredPreBrownian_withDensity_contDoleansExp`). The library's version under
  Novikov's condition holds for any filtration relative to which the process is a Brownian motion,
  and proves the mean; neither theorem contains the other.
- A price is a local martingale for `Q` exactly if its drift is `−⟨M, L⟩`
  (`MathFinLib.IsDensityProcess.isLocalMartingale_iff_ae_eq_neg`). A continuous price with an
  equivalent local martingale measure has a predictable market price of risk `H` with
  `A = ∫ H d[M, M]` and `∫₀ᵀ H² d[M, M] < ∞`
  (`MathFinLib.exists_eq_integral_of_isLocalMartingale_of_continuous`). The density process of a
  change of numéraire is the ratio of the numéraires
  (`MathFinLib.Market.isDensityProcess_numeraireMeasure`).
- A predictable process of finite variation has a predictable density with respect to a predictable
  increasing one if and only if it is absolutely continuous path by path
  (`MathFinLib.IsCadlagFiniteVariation.absolutelyContinuous_iff_exists_density`).
- Pricing measures of a jump-diffusion: with a price `θ` of diffusion risk and a function `φ` of the
  jump size, the excess return is `σθ − Λ ∫ (eˣ − 1) φ dν`
  (`MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff`). For `σ ≠ 0` and `S₀ ≠ 0` every
  measurable `φ > −1` with `∫ |φ| dν` and `∫ eˣ (1 + φ) dν` finite belongs to a pricing measure up
  to each `T > 0`, under which jumps come with the intensity `Λ (1 + φ) dν`
  (`MathFinLib.JumpDiffusionDrivers.exists_isPricingMeasure`).

Not proved: that an adapted càdlàg version of `M − ∫ Z⁻¹ d[M, Z] + C` exists when `Z` can reach zero
continuously; the form in semimartingale characteristics; when a stochastic exponential with jumps
is a martingale; prices of jump risk which depend on time or on the state; the market price of risk
for several assets at once; that the one-date law of Merton in `Models/Jumps/Market` is the law of
the log-return under such a measure of the process (it would be `φ = 0`). For the law of Esscher see
the next section.

Worked example: [CrashInsurance](../MathFinLibExamples/Applications/CrashInsurance.lean).

### The Esscher measure of a jump-diffusion process (2026-12-25)

Three `full` entries in benchmarks/jumps_and_variance_swaps.json: `mf-esscher-path-law`,
`mf-esscher-pricing-measure-unique` and `mf-jump-diffusion-pricing-measure-iff`. Modules
`JumpDiffusionEsscherParameter` and `JumpDiffusionEsscherProcess` in `Models/Jumps`,
`Probability/Jumps/EsscherIncrements` and `Probability/Dependence/PathLaw`. The transform is due to
Gerber and Shiu (1994). `X` is a jump-diffusion process with drift `b`, volatility `σ`, jump rate `Λ`
and jump law `ν`, and `κ` is its Laplace exponent.

- If `∫ e^{θx} dν < ∞`, the law of the path on `[0, T]`, tilted by `e^{θ x_T}`, is the law of the
  path of a jump-diffusion with drift `b + θσ²`, volatility `σ`, jump rate `Λ ∫ e^{θx} dν` and the
  jump law `ν` tilted by `e^{θx}` (`MathFinLib.JumpDiffusionProcess.map_path_tilted`). The tilted
  increments are treated for every process with independent increments
  (`MathFinLib.indep_increment_tilted`), and the laws of independent increments determine the law of
  the path, also without stationarity (`MathFinLib.map_path_eq_of_hasIndepIncrements`).
- If also `∫ e^{(1+θ)x} dν < ∞`, `P` tilted by `e^{θ X_T}` is a pricing measure up to `T > 0` for the
  stock `S₀e^{X_t}`, `S₀ ≠ 0`, if and only if `κ(1 + θ) − κ(θ) = r`
  (`MathFinLib.JumpDiffusionProcess.isPricingMeasure_tilted_iff`).
- For jumps with exponential moments of every order, every rate has exactly one such `θ` if and only
  if `σ ≠ 0` or there are jumps of both signs (`MathFinLib.forall_existsUnique_esscher_iff`). For one
  rate `r` there are criteria for one parameter and for exactly one
  (`MathFinLib.exists_esscher_iff`, `MathFinLib.existsUnique_esscher_iff`). For `σ ≠ 0`, `Λ > 0` and
  `∫ e^{ux} dν` finite on `(α, β)`, `β − α > 1`, with the limit `+∞` at both ends, there is exactly
  one such `θ` in `(α, β − 1)` (`MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted_of_steep`).
- For jumps with exponential moments of every order, the market has a pricing measure if and only if
  one of the Esscher measures is one
  (`MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted`), and the condition is
  given in `b`, `σ`, `Λ`, `ν` and `r` (`MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff`).
- For a process built from its drivers the Esscher measure is the measure of Girsanov and Meyer with
  the price `−θσ` of diffusion risk and `φ x = e^{θx} − 1`
  (`MathFinLib.JumpDiffusionDrivers.tilted_eq_withDensity`).

The one-date results below now hold at every `θ` with `∫ e^{θx} dν < ∞`.

Not proved: a statement on the times after `T`; when there is a parameter for jumps without
exponential moments of every order and `σ = 0`; the law of the process under the other measures of
Girsanov and Meyer; that the Esscher measure is optimal in any sense; jumps with infinite activity.

Worked example: [TickPriceEsscher](../MathFinLibExamples/Applications/TickPriceEsscher.lean).

### The fundamental theorem for prices with unbounded jumps (2026-12-24)

Three `full` entries in benchmarks/no_arbitrage.json: `mf-delbaen-schachermayer-sigma`,
`mf-sigma-martingale-laws-dense` and `mf-superhedging-unbounded-jumps`. Modules
`SigmaMartingaleLaw` in `Pricing/FTAP/Continuous`, `Pricing/FTAP/OnePeriodDrift`, `JumpWeight` and
`ProgressiveDensity` in `Probability/Martingales/Semimartingale`, and
`Probability/Analysis/DominatedMeasure`. The theorems are due to Delbaen and Schachermayer (1998).
The horizon is finite, and the filtration is complete.

- For finitely many integrators as prices, with jumps of any size, there is an equivalent law which
  makes the prices stopped at `T` σ-martingales if and only if there is no free lunch with vanishing
  risk (`MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk`).
- Next to each law under which admissible gains have a mean of at most zero there is a σ-martingale
  law, as near in `L¹` as one likes (`MathFinLib.exists_mem_sigmaMartingaleLaws_near`). Its
  density is known at `T` if the filtration is right-continuous, and otherwise at each time after
  `T` (`MathFinLib.exists_mem_sigmaMartingaleLaws_near_rightCont`). The proof
  treats all big jumps at once, as a one-period market whose scenarios are the pairs of a time and a
  scenario. It differs from the one of Delbaen and Schachermayer.
- A claim bounded below is superhedged from the capital `a` if and only if its mean is at most `a`
  under every equivalent σ-martingale law
  (`MathFinLib.exists_le_add_admissibleGain_iff_sigmaMartingaleLaws`).

Not proved: an infinite horizon, and strategies and claims bounded below by a random weight instead
of a constant (Theorem 5.5 of the source).

Worked example: [OutageNews](../MathFinLibExamples/Applications/OutageNews.lean).

### Optional decomposition and completeness for prices with jumps (2026-12-24)

Four `full` entries in benchmarks/no_arbitrage.json: `mf-optional-decomposition-jumps`,
`mf-seller-price-process`, `mf-second-ftap-jumps` and `mf-pricing-law-representation`. Modules
`OptionalDecompositionJumps`, `SellerPriceProcess` and `CompletenessJumps` in
`Pricing/FTAP/Continuous`, and `CommonSupermartingale`, `MaximalSupermartingale` and
`RightContinuousFiltration` in `Probability/Martingales/Semimartingale`. The prices are finitely
many integrators with jumps of any size, the horizon is finite, and the filtration is complete.

- A right-continuous process bounded below is a supermartingale under every equivalent σ-martingale
  law if and only if it has a mean at the time 0 under each of them and is its initial value, plus
  the gain of one strategy, less an increasing process
  (`MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition`). The
  theorem is due to Kramkov (1996) for locally bounded prices and to Föllmer and Kabanov (1998)
  without boundedness. The proof here goes through Kramkov's plan: a maximal supermartingale above
  the given one, hedges on finite sets of times, and the Émery topology.
- For a right-continuous filtration, the essential suprema of the conditional means of a claim
  bounded below are the values of one càdlàg process, if the means are bounded above. Its
  decomposition is the dynamic superhedge
  (`MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws`).
- There is exactly one equivalent σ-martingale law, on a chosen set of events, if and only if there
  is no free lunch with vanishing risk and all bounded claims on these events are replicated
  (`MathFinLib.existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral`). For one law
  this is the same as being an extreme point (`MathFinLib.tfae_sigmaMartingaleLaws`), and, for a
  right-continuous filtration and the events known at `T`, the same as the representation of all
  local martingales (`MathFinLib.forall_trim_eq_iff_forall_isLocalMartingale`).
- A complete filtration and its right-continuous version have the same integrals against adapted
  right-continuous prices and the same σ-martingales
  (`MathFinLib.exists_isVectorIntegral_rightCont_iff`,
  `MathFinLib.isSigmaMartingale_rightCont_iff`).

Not proved: an infinite horizon, lower bounds by a random weight, and that the decomposition is not
unique when prices jump.

In the example [DefaultSwap](../MathFinLibExamples/Applications/DefaultSwap.lean) the premium of a
credit default swap bounds the probability of a default, for a loss known only up to an interval,
and the seller of default cover has a dynamic superhedge.

### Equations driven by semimartingales (2026-12-24)

Two `full` entries in benchmarks/stochastic_calculus.json: `sc-semimartingale-equation` and
`sc-semimartingale-equation-stability`. Modules `SemimartingaleGronwall`, `SemimartingaleEquation`
and `SemimartingaleEquationStability` in `Probability/Martingales/Semimartingale`. The theorems are
classical. The measure is finite and the filtration complete for it.

- `X = J + ∑ₖ ∫ Fₖ(X)₋ dZₖ` has exactly one adapted càdlàg solution on `[0, ∞)`, for finitely many
  components, finitely many semimartingales `Zₖ` with jumps, an adapted càdlàg `J`, and coefficients
  which may depend on the past of `X` and are Lipschitz with a random constant
  (`MathFinLib.exists_isSemimartingaleEquationSolution`,
  `MathFinLib.IsSemimartingaleEquationSolution.ae_eq`). A component of `X` is an integrator if and
  only if that of `J` is.
- Cases: coefficients `f(t, ω, X_t)`, linear equations with adapted càdlàg coefficients, the
  stochastic exponential.
- The solution depends continuously on `J`, on the drivers in the semimartingale topology, and on
  the coefficients along the solution
  (`MathFinLib.IsSemimartingaleEquationSolution.tendstoUcp`,
  `MathFinLib.IsSemimartingaleEquationSolution.tendstoEmery`).

Not proved: locally Lipschitz coefficients and explosion, a rate in the stability theorem, an
explicit solution of the inhomogeneous linear equation, and that the library's equation for a
Brownian family is a case.

Worked example: [PortfolioInsurance](../MathFinLibExamples/Applications/PortfolioInsurance.lean).

### General integrands, integrators and compensators (2026-12-24)

Eight `full` entries in benchmarks/stochastic_calculus.json: `sc-emery-complete`,
`sc-vector-integral`, `sc-integrability-continuous`, `sc-vector-integral-closed`,
`sc-bichteler-dellacherie`, `sc-compensator-exists-iff`, `sc-special-semimartingale-iff`,
`sc-sigma-martingale-not-local`. New modules in `Probability/Martingales/Semimartingale`:
`EmeryTopology`, `VectorIntegral`, `VectorIntegralRules`, `VectorIntegralCriteria`,
`VectorIntegralClosed`, `BichtelerDellacherie`, `Compensator`, `Special`, `SigmaMartingale` and
their auxiliary modules.

- The integrals of the truncated integrands define the vector integral if they converge in the
  semimartingale topology (`MathFinLib.IsVectorIntegral`). The components need not be integrable one
  by one. For one continuous semimartingale the integrands are the classical ones
  (`MathFinLib.IsSemimartingaleDecomposition.isVectorIntegrable_iff`).
- The integrators are complete in this topology and the integrals against a vector of integrators
  are closed in it. Chou, Meyer and Stricker credit Mémin with this theorem for one integrator and
  Jacod with the one for vectors. The proof is not compared with Mémin's paper, which was not read.
- For a finite measure and the usual conditions an adapted càdlàg process is a semimartingale if and
  only if its elementary integrals, with deterministic times, are bounded in probability. So the
  integrators are the semimartingales (`MathFinLib.isIntegrator_iff_isSemimartingale`).
- For a finite measure and the usual conditions an adapted càdlàg process of finite variation from
  `0` has a predictable compensator if and only if it is locally dominated, and a semimartingale is
  special if and only if its jumps are. The Doob–Meyer theorem is BrownianMotion's.
- A σ-martingale need not be a local martingale
  (`MathFinLib.exists_isSigmaMartingale_not_isLocalMartingale`). The theorem of Ansel and Stricker
  is in the section on the fundamental theorems.

Not proved: the equivalence of the vector integral with Jacod's definition by decompositions, and
optional projections of general processes. The predictable projection and the predictable bracket
are in the section on the Galtchouk–Kunita–Watanabe decomposition.

Worked examples: [DriftAndNoise](../MathFinLibExamples/Applications/DriftAndNoise.lean),
[DefaultCompensator](../MathFinLibExamples/Applications/DefaultCompensator.lean),
[LimitsOfPortfolios](../MathFinLibExamples/Applications/LimitsOfPortfolios.lean),
[ModelErrorHedge](../MathFinLibExamples/Applications/ModelErrorHedge.lean) and
[VarianceBudget](../MathFinLibExamples/Applications/VarianceBudget.lean).

### The cost-of-carry remainders (2026-12-19)

`mf-cost-of-carry-remainders` (`MathFinLib/Models/Forwards/ContangoBackwardation.lean`, extending
the contango/backwardation module) states, on the deterministic closed form `fxForward S r δ T`
= `S·e^{(r−δ)T}` of `FxForwardParity.lean`, the three statements Hull keeps beside the forward
formula. `consumptionForwardBound` and `consumptionForwardBound_additive` are the
consumption-asset bounds of Hull ch. 5 eqs. 5.11–5.12: in a finite-state market whose
zero-value forward strike `F` prices a stored commodity whose holding claim — the terminal
spot shrunk by a continuous storage proportion `u`, or less the delivery-date amount `U e^{rT}`
of a present-value cost — is worth at most the spot, `F ≤ fxForward S₀ r (−u) T = S₀e^{(r+u)T}`
and `F ≤ fxForward (S₀+U) r 0 T = (S₀+U)e^{rT}`; equality holds exactly when the holding
inequality is an equality (a remark, not a theorem of the entry). `expectedSpot_eq_carryForward`,
`expectedSpot_lt_fxForward_iff`, `fxForward_lt_expectedSpot_iff` and
`expectedSpot_eq_fxForward_iff` are Hull eq. 5.20: an asset whose expected terminal spot is
`S₀e^{kT}` satisfies `fxForward S₀ r (r−k) T = E[S_T]`, and the no-income forward sits below,
above or at the expected spot exactly as `k` is above, below or at `r` (positive, negative or
zero systematic risk). `hedgeNetReceived_eq_lockedIn_add_basis` and
`hedgeNetPaid_eq_lockedIn_add_basis` are Hull ch. 3's hedge decomposition: a short hedger's
net receipt and a long hedger's net payment equal the locked-in forward plus the basis
`fxForwardBasis S r δ τ = S − F(τ)` at the remaining maturity, over the second-maturity object
`fxForward S_t r δ (T−t)`. Corpus counts: 1546 → 1547 entries (1507 → 1508 full). Not proved:
the derivation of the expected return `k` from a model (it enters as the hypothesis
`E[S_T] = S₀e^{kT}`), the futures–forward convexity adjustment, and Hull eq. 5.20's exponential
printed form itself, which is an equation image on the slide — the identity is derived from the
hypothesis by algebra, and the slides' case table is the source-checked form.

### The noncentral chi-squared law (2026-12-24)

Two `full` entries in `benchmarks/distributions.json`: `dist-noncentral-chi-squared-laplace` and
`dist-noncentral-chi-squared-sum-of-squares` (`Probability/Laws/NoncentralChiSquared`).
`noncentralChiSquaredMeasure δ λ` is the `Poisson(λ/2)` mixture of the gamma laws of shape
`δ/2 + n` and rate `1/2`. For every real `δ > 0` it is a probability measure with Laplace transform
`(1 + 2s)^(−δ/2) exp(−λs/(1 + 2s))` at every `s > −1/2`. A sum of squares of finitely many, at
least one, independent `N(mᵢ, 1)` variables has this law with `δ` the number of summands and
`λ = ∑ mᵢ²`. The new Gaussian ingredient is the moment-generating function of the square of an
`N(m, v)` variable (`mgf_sq_gaussianReal`). No density or distribution function of the law is
derived there. The CEV call price below is written with its distribution function.

### The CEV European call (2026-12-25)

One `full` entry in `benchmarks/volatility_smile.json`: `mf-cev-european-call` (modules
`Models/LocalVol/CEV/`: `Model`, `TransitionLaw`, `CallPrice`). It delivers `thm:cev-call`.

Proved, for `dS = rS dt + σS^β dW` with `0 ≤ β < 1`, `σ ≠ 0`, `S₀ > 0`, absorbed at zero:

- The process exists on every filtration that carries a Brownian motion with every path continuous
  and whose σ-algebra at time zero contains the null sets (`exists_isAbsorbedCEV`), and some space
  carries one (`exists_space_isAbsorbedCEV`). The proof is the one for the SABR forward, now stated
  for any continuous adapted volatility (`PowerDiffusion.exists_absorbed_of_version`).
- `P(S_T > K)` is a noncentral chi-squared probability for every `K ≥ 0`
  (`IsAbsorbedCEV.measure_gt`). The derivation starts from the stochastic equation and uses no
  transition density. `E[S_T] = S₀e^{rT}` follows (`IsAbsorbedCEV.integral_eq`).
- The given measure is a pricing measure of the market of `S` and `e^{rt}` up to the horizon `T`
  (`isPricingMeasure_market`), and the call has the printed closed form
  (`price_europeanCall_of_rate_ne_zero`; `price_europeanCall` includes the rate zero).

New ingredient: Schroder's identity between the noncentral chi-squared laws with `2ν + 2` and `2ν`
degrees of freedom (`lintegral_Ioi_rpow_noncentralChiSquaredMeasure`). A measure on `ℝ` is
determined by finite values of its Laplace transform on `(0, 2)`
(`measure_eq_of_lintegral_exp_neg`, `Probability/Laws/LaplaceUniqueness`). The incomplete gamma
recursion in `Probability/Jumps/PoissonCounting` now holds for every real shape.

Not proved: the Markov property and the joint law at several dates, uniqueness of the pricing
measure, and the case `β ≥ 1`.

### Pathwise uniqueness for diffusions in the unit ball (2026-12-24)

Five `full` entries in benchmarks/stochastic_calculus.json: `sc-sde-unit-ball-pathwise-uniqueness`,
which solves MF-OP-019, `sc-sde-unit-ball-lipschitz-drift`, `sc-sde-unit-ball-law-solution-map`,
`sc-dynkin-bounded-ito-process` and `sc-osgood-lemma`. Modules `Probability/Brownian/SDE/`
(`UnitBallLyapunov`, `UnitBallUniqueness`), `Probability/Brownian/Ito/Filtered/BoundedDynkin` and
`Probability/Analysis/Osgood`.

Proved, for solutions whose paths stay in the closed unit ball, in every finite dimension:

- `dX = -c X dt + √(2(1 - |X|²)) dB` has pathwise uniqueness for every real `c`
  (`sdePathwiseUniqueOn_unitBall_neg_mul`). For `c < 0` and `n ≥ 1` no solution stays in the ball
  (`SolvesSDE.not_ae_forall_sum_sq_le_one`, no corpus entry), so the content is `c ≥ 0`. For `n ≥ 2` and `0 < c ≤ 2(√2 - 1)` this was the first
  open question of DeBlassie (2004, Section 5). That paper has the theorem for `c > 2(√2 - 1)`. As
  restated there, Swart (2002) has it for `c ≥ 1`, and standard methods suffice for `c = 0`. The
  statement was pinned in #972 before the proof (`Catedra/MF_OP_019/`).
- The same for `dX = b(t, X) dt + γ(t) √(1 - |X|²) dB`, if on each `[0, T]` the drift is Lipschitz on
  the ball uniformly in time, and `b(t, 0)` and `γ(t)` are bounded (`sdePathwiseUniqueOn_unitBall`).
- For the linear drift, by the theorem of Yamada and Watanabe: the law of the start determines the
  law of the path (`sdeUniqueInLawOn_unitBall_neg_mul`; known for `c ≥ 0`), and the path is one
  measurable function of the start and the noise (`exists_solutionMap_unitBall_neg_mul`).

The noise of `X - X'` is not bounded by a multiple of `r = |X - X'|`, so the estimate for Lipschitz
coefficients fails. A function `F ≥ r` of the two solutions has a drift of at most `C r (5 - 2 log r)`
up to errors that vanish (`exists_generator_lyapunov_le`). Dynkin's formula, Jensen's inequality and
Osgood's lemma then give `E r = 0`.

General results used on the way: Osgood's lemma
(`eq_zero_of_le_integral_of_not_integrableOn_inv`), of which Grönwall's lemma with the initial value
zero is a case; Dynkin's formula for a
bounded Itô process with coefficients that depend on the past
(`IsItoProcessUntil.integral_comp_eq`); and the rules `HasIto.sub`, `HasIto.sum`,
`HasIto.sqrt_comp` and `HasIto.log_comp` for the drift and the noise of a function of the state.

Not proved: that a solution stays in the ball, or that there is one that does; other domains; a
factor of the noise that depends on the state, which DeBlassie allows; and the tangential noise of
the equation of Larsson and Pulido (2017, Section 4.2).

In the [worked example](../MathFinLibExamples/Applications/SharedNoiseWeights.lean) two managers run
one model of the weights of a long-only fund in three sectors, with `c = 1/2`. On one noise they see
the same weights at all times.

### The horizon migration loss quantile (2026-12-09)

One `full` entry. `mf-migration-loss-horizon-quantile` (`benchmarks/credit.json`) states
Vasicek's market-value extension of the one-factor loss law: a portfolio of loans with
remaining life `T`, marked at a shorter horizon `H ≤ T`, loses market value when a
borrower's asset return falls below its migration trigger. The new module
`MathFinLib/Risk/Credit/MigrationLoss.lean` defines the horizon correlation
`ρ·H/T` (`MathFinLib.horizonCorrelation`), proves the law of the large-pool horizon loss
`a·p(F)` — the Vasicek family evaluated at the scaled level `x/a`
(`MathFinLib.measureReal_migrationLoss_le`, for `ρ·H/T ∈ (0, 1)`, `x ∈ (0, a)`) — and proves
its quantile: the `α`-quantile of the horizon migration loss is
`a·asrfQuantile π (ρ·H/T) α` (`MathFinLib.valueAtRisk_migrationLoss`), the IRB worst-case
migration rate at the shifted correlation, scaled by the loss given migration. The loss
family is derived from the one-factor conditional profile of `Risk/Credit/BernoulliMixture.lean`,
not transcribed. Not proved: the large-pool loss is the delivered object, so the finite-pool
Bernoulli mixture and the conditional-LLN reduction from Vasicek's model to it are not
modelled; the shifted probability `π` and the scale `a` enter as parameters (the
risk-premium adjustment of the trigger is not transcribed — Vasicek's paper was consulted
through a secondary source's transcription). Every migration carries the same loss `a`: a
per-state value schedule over the credit states at `T` is not modelled — one trigger, one
severity. At `H = T` with `a = 1` the quantile reduces to
the default-loss quantile `valueAtRisk_oneFactorPD` of `Risk/Credit/VasicekIRB.lean`. Corpus
delta from this section's entry: +1 entry, +1 `full` (the corpus's absolute counts move with
every merge of main and are read from README at HEAD, so they are not pinned here).
Axiom-clean.

### Geometric Brownian motion is the strong solution of its equation (2026-12-23)

One `full` entry, `mf-bs-path-strong-solution` in `benchmarks/contracts.json`
(`pathAssets_strong_solution` in `Models/BlackScholes/BlackScholesSDE`). For a Brownian motion `B`
with continuous paths, a horizon `T` and any reals `S₀`, `r`, `σ`, the Black–Scholes path
`S₀ exp((r − σ²/2)t + σB_t)` solves `dX = rX dt + σX dB`, `X₀ = S₀`, and every process with that Itô
differential and that start is indistinguishable from it on `[0, T]`. The filtration is any one for
which `B` is a Brownian motion, and no moment is asked of the other process (since 2026-12-24; the
first version was on the natural filtration, among square-integrable processes). The entry that stated
only that the path solves the equation is gone, because this one contains it.

### Continuous local martingales given by their brackets (2026-12-23)

Four `full` entries: `sc-levy-characterization-family`, `sc-brackets-iff-ito-integrals` and
`sc-doob-representation-extension` in benchmarks/stochastic_calculus.json, and
`mf-basket-call-from-covariance` in benchmarks/black_scholes.json. Six modules. The probability is
known mathematics.

- Lévy's characterization for a family of any size, as an equivalence
  (`isBrownianFamily_iff_isLocalMartingale`; Karatzas and Shreve, Theorem 3.3.16). The library had it
  for one process.
- Doob's representation. Countably many continuous local martingales with brackets `∫ σσᵀ ds` are
  Itô integrals of the rows of `σ` against one Brownian family: on the given space if `σ` is
  injective at almost every time and outcome, with the converse
  (`FilteredIto.hasMatrixBracket_iff_exists_brownianFamily`), and for every `σ` on an extension of
  the space (`FilteredIto.HasMatrixBracket.exists_extension`; Karatzas and Shreve, Theorem 3.4.2;
  Ikeda and Watanabe, Theorem II.7.1'; Revuz and Yor, Theorem V.3.9).
- A market with countably many assets whose deflated prices are known, under a pricing measure,
  through their covariance rates is driven by Brownian motions with any volatility matrix that has
  these rates (`Market.HasCovarianceRate.exists_brownianFamily`). With constant rates a call on a
  basket or a spread has the Bachelier price at the variance `wᵀC₀w T`
  (`Market.HasCovarianceRate.price_basketCall`). The constant rates of markets are the positive
  semidefinite matrices (`Market.HasCovarianceRate.posSemidef`, `Market.exists_hasCovarianceRate`).

The integrands are square integrable at every outcome, not at almost every one, and there are
finitely many columns. The paths are continuous and start at zero at every outcome. On the given
space the filtration contains the null sets. That Itô integrals on an extension have the brackets
`∫ σσᵀ ds` on the original space is not proved. The pricing formula is for constant covariance rates.

### The Markov property of Lipschitz equations, and prices as functions of the state (2026-12-23)

Five `full` entries. In benchmarks/stochastic_calculus.json: `sc-sde-lipschitz-l2-dependence-start`,
`sc-sde-lipschitz-solution-map`, `sc-sde-lipschitz-markov` and
`sc-sde-lipschitz-transition-kernels`. In benchmarks/no_arbitrage.json: `mf-markov-state-price`.
Modules `Probability/Brownian/SDE/LipschitzSolutionMap`, `Probability/Brownian/SDE/LipschitzMarkov`
and `Pricing/MarkovMarket`.

These are textbook theorems. The equation is `dX = b(t, X) dt + σ(t, X) dB` for a state in `ι → ℝ`
with `ι` finite and a finite Brownian family; the coefficients may depend on time, are jointly
measurable and, on each `[0, T]`, Lipschitz in the state and bounded at the origin. Proved:

- After a time `s` a solution solves the equation moved by `s`, for the increments of the driver
  after `s` (`SolvesSDE.restart`). This needs no condition on the coefficients.
- One measurable `F` has `X = F (X₀, B)` for every solution, from every start
  (`IsLipschitzCoeff.exists_solutionMap`).
- For two solutions for one driver on one filtration,
  `E sup_{t ≤ T} ‖X t - Y t‖² ≤ C E ‖X 0 - Y 0‖²` (`IsSDESolution.lintegral_iSup_sub_sq_le`, proved
  with the Lipschitz case; its corpus entry is new).
- For `s ≤ t` the conditional law of `X t` given `ℱ s` is `transitionKernel hc s t (X s)`, the law
  of the solution started at `X s` and run for `t - s` with the coefficients moved by `s`
  (`SolvesSDE.condExp_eq`), also for the whole path after `s` (`SolvesSDE.condExp_pathAfter`). It is
  the conditional law given `X s` as well (`SolvesSDE.hasCondDistrib`), and a solution is an
  `IsMarkovProcess`.
- The kernels satisfy the Chapman–Kolmogorov equation (`transitionKernel_comp`). If the coefficients
  do not depend on time, they are functions of `t - s` (`transitionKernel_eq_of_const`). The law of
  the path, and so of `X t`, depends continuously on the starting point
  (`continuous_integral_solutionKernel`, `continuous_integral_transitionKernel`).
- In a market whose numéraire is a bank account at a rate `ρ(t, X t)` and whose assets are functions
  `a i t (X t)`, the price at `s` of a contract with fixed dates from `s` on and integrable
  deflated cash flows is a function of `X s`
  (`Market.priceAt_ae_eq_value_of_bankAccount`).

Null sets: none of these asks for null sets in `ℱ 0`. Only the existence of a solution on a given
space does (`IsLipschitzCoeff.exists_solvesSDE`), and the solution in part (2) of
`sc-sde-lipschitz-solution-map` is on the filtration with the null sets added.

Not proved: the strong Markov property, local Lipschitz conditions, so CIR and Heston are not
covered by it, and that the price function solves the backward equation
(proved since for smooth data, `sc-feynman-kac-construction`).

### The Yamada–Watanabe theorem, and prices in a diffusion model (2026-12-23)

Four `full` entries. In benchmarks/stochastic_calculus.json: `sc-yamada-watanabe-uniqueness-in-law`,
`sc-yamada-watanabe-strong-solution` and `sc-sde-lipschitz-unique-law`. In
benchmarks/no_arbitrage.json: `mf-weak-solution-price-invariance`. Modules
`Probability/Brownian/Ito/Filtered/LocalItoTransport`, `Probability/Brownian/PathFiltration`,
`Probability/Dependence/Compatible`, `Probability/Dependence/PathwiseUniqueness`,
`Probability/Brownian/DrivenLaw`, `Probability/Brownian/SDE/YamadaWatanabe` and
`Pricing/DiffusionMarket`.

These are textbook theorems, and the proof is that of Kurtz (2014). For the equation
`dX = b(t, X) dt + σ(t, X) dB` with jointly measurable coefficients such that along every continuous
path `b` is integrable and `σ` square integrable in time on bounded intervals
(`IsPathIntegrableCoeff`), and among the solutions with paths in a Borel set `𝒞`:

- Pathwise uniqueness implies uniqueness in law (`SDEPathwiseUniqueOn.sdeUniqueInLawOn`).
- Pathwise uniqueness holds if and only if, for each law of the start, one measurable `F` gives
  `X = F (X₀, B)` for every solution whose start has that law (`sdePathwiseUniqueOn_iff`). The map is
  adapted up to null sets (`SDEPathwiseUniqueOn.exists_solutionMap`).
- With pathwise uniqueness, a solution on some space gives one on every filtered space that has the
  null sets at time zero (`SDEPathwiseUniqueOn.exists_solvesSDE`).
- With pathwise uniqueness, two solutions for one `B` agree also when each is adapted to a filtration
  of its own (`SDEPathwiseUniqueOn.ae_eq_of_filtrations`), which is the uniqueness of Karatzas and
  Shreve, Definition 5.3.2.

For Lipschitz coefficients each law of the start gives exactly one law of the solution
(`IsLipschitzCoeff.existsUnique_isWeakSolutionLaw`). In a market whose assets and numéraire are
functions of a state that solves an equation with uniqueness in law, the price of a contract that
pays at fixed dates does not depend on the space or on the driver
(`Market.price_eq_of_sdeUniqueInLawOn`).

Difference from the usual statement: that one
asks for the integrability of the coefficients along the solutions only; here it is asked along every
continuous path. Coefficients that are bounded on bounded sets of times and states satisfy the
condition used here (`IsPathIntegrableCoeff.of_locallyBounded`). Not proved in these entries: one
solution map for all starts at once and the Markov property, for which see the section above. Not
proved: the martingale problem. Equations with a Hölder diffusion coefficient in dimension one and the
Heston equation have one law of the solution for each law of the start too
(`IsHolderCoeff.existsUnique_isWeakSolutionLaw`, `Heston.existsUnique_isWeakSolutionLaw`).

### Solutions of stochastic equations on a filtered space, and the Lipschitz case (2026-12-23)

One `full` entry in benchmarks/stochastic_calculus.json, `sc-sde-lipschitz-filtered-exists-unique`.
The weak solution for each law of the start was an entry of its own and is now the existence half of
`sc-sde-lipschitz-unique-law`. Modules `Probability/Brownian/SDE/`
(`WeakSolution`, `LipschitzEstimate`, `PicardIteration`, `Pasting`, `LipschitzSolution`) and
`Probability/Brownian/Ito/Filtered/LocalItoMaximal`.

The library had strong solutions of a scalar equation with coefficients that do not depend on time,
from a constant, on the natural filtration of one Brownian motion. `SolvesSDE` is a solution of
`dX = b(t, X) dt + σ(t, X) dB` for a state with finitely many coordinates and a finite Brownian
family on any filtration. `IsWeakSolutionLaw` is the law of its path on some space. `SDEUniqueInLawOn`
and `SDEPathwiseUniqueOn` are uniqueness in law and pathwise uniqueness among the solutions with
paths in a given set.

Proved, for coefficients that are jointly measurable and, on each `[0, T]`, Lipschitz in the state
and bounded at the origin:

- Pathwise uniqueness on every filtration and from every start, from
  `E sup ‖X - Y‖² ≤ C E ‖X₀ - Y₀‖²` (`IsSDESolution.lintegral_iSup_sub_sq_le`). Of the coefficients
  this needs the Lipschitz bounds only (`sdePathwiseUnique_of_lipschitzWith`).
- Existence on `[0, ∞)`, on a filtration that contains the null sets at time zero, for every start
  that is measurable at time zero, with no moment (`IsLipschitzCoeff.exists_solvesSDE`).
- For each probability measure on the state space, a weak solution whose start has that law
  (`IsLipschitzCoeff.exists_isWeakSolutionLaw`).

Differences from Karatzas and Shreve, Definition 5.3.1: the filtration need not satisfy the usual
conditions, the integrands are admissible on every path and not almost surely, and all paths of the
drivers are continuous. Pathwise uniqueness is for two solutions on one filtration, as in Revuz and
Yor; Definition 5.3.2 of Karatzas and Shreve allows two.

Not proved in these entries: uniqueness in law and the Markov property, for which see the two
sections of the same date above. Not proved: local Lipschitz conditions. Existence uses the null
sets; whether it can fail without them is not treated.

### One exponential ruin bound (2026-12-23)

Two `full` entries in benchmarks/actuarial.json, `mf-exponential-ruin-bound` and
`mf-jump-diffusion-ruin-bound`. Modules `Probability/Martingales/SupermartingaleMaximal` (new),
`Insurance/Lundberg` and `Insurance/CompensatedClaims`.

- If a surplus `X` starts at `u`, has right-continuous paths, and `e^(-γX)` is a supermartingale for
  some `γ ≥ 0`, then `P(∃ t, X_t < 0) ≤ e^(-γu)` (`measure_exists_neg_le_exp`), in discrete and in
  continuous time. The proof is the maximal inequality for a nonnegative right-continuous
  supermartingale over all times (`Supermartingale.measure_exists_le_le`).
- Lundberg's inequality for i.i.d. gains is the case of the times `ℕ`. The two bounds for Poisson claims
  were that case for the walk at the claim times. Since 2026-12-24 they come from the bound in continuous
  time, hold for claims of any sign, and need `0 ≤ c` and `0 ≤ R` only.
- For claims given as a compound-Poisson process, and for a jump-diffusion surplus whose Laplace
  exponent is nonpositive at `-γ`, the bound is applied in continuous time (`claimsProcess_ruin_le`,
  `JumpDiffusionProcess.measure_exists_nonpos_le_exp`). With a Brownian term and exponential claims the
  exponent is explicit (`perturbed_ruin_le`).

Differences from Spielmann (arXiv 1709.10295), Theorem 1 (B) and (D) and Proposition 1: the paper treats
Lévy processes, and `JumpDiffusionProcess` has finitely many jumps in bounded time. It fixes the laws of
the increments and not the paths, so right-continuity is a hypothesis. Not proved: the exact value
of the ruin probability, that ruin is certain or impossible in the remaining cases, a surplus whose
population changes with time, interest and reinsurance, and that a sum built from a Poisson process is
a `JumpDiffusionProcess`.

### The call price by Fourier inversion (2026-12-23)

Two `full` entries: `mf-carr-madan-call-price` in benchmarks/volatility_smile.json and
`mf-merton-series-eq-fourier-price` in benchmarks/jumps_and_variance_swaps.json. Modules
`Probability/Fourier/ShiftedKernelInversion` (new), `Pricing/Fourier/FourierCallPrice` (new) and
`Models/Jumps/JumpDiffusionMerton`.

- If `E[e^((1+a)X)] < ∞` for some `a > 0`, the undiscounted call `E[(e^X - e^k)⁺]` is the Carr–Madan
  integral of `E[e^((1+a+iv)X)]` for every `k` (`integral_max_exp_sub_exp_eq_fourierCallPrice`). The law
  may have atoms. The integrand is always integrable (`integrable_carrMadanIntegrand`), so this is not
  a hypothesis.
- The same for a terminal price that may be zero with positive probability, and for the market price
  of the call contract under a money-market numéraire (`Market.price_europeanCall_eq_fourierCallPrice`).
- For the jump-diffusion the transform at a complex argument is explicit
  (`complexMGF_jumpDiffusionIncrementLaw`). The Poisson mixture of Black–Scholes prices equals the
  Fourier price for every jump law with the moment, and Merton's series does for every `a > 0`
  (`mertonCallFormula_eq_fourierCallPrice`).

Carr and Madan (1999, Section 3.1) assume a density of the log price, which is not used here, and print
the half-line integral without the real part, which is needed. Not proved: the error of a numerical
evaluation, and the call price in the Heston and Bates models. The library has their
characteristic functions at real frequencies only, and the formula needs a moment of order `1 + a`
and the transform on the line `Re z = 1 + a`.

### Uniqueness for the Zakai equation with a singular control (2026-12-23)

Two `full` entries in benchmarks/stochastic_calculus.json, `mf-zakai-uniqueness-singular-control`
and `mf-zakai-density-bound`. New folder `Probability/Filtering` (`SmoothedEnergy`,
`KernelEstimate`, `EnergyIdentity`, `ZakaiEquation`, `ZakaiUniqueness`), with
`Analysis/FiniteMeasureFamily`, `Analysis/MovingFrame` and `Gaussian/GaussianKernel` that it uses.
The stochastic calculus is that of the section on integration by parts below. The first entry
answers the question of MF-OP-012, which is uniqueness when the jump times of the control
accumulate.

A signal is moved by a control with paths of finite variation, such as dividends or interventions,
and is seen only through a noisy observation. Its unnormalised conditional law solves the Zakai
equation. Calvia and Ferrari (2022) derive the equation and prove that the filter is its only
solution when the jump times of the control do not accumulate. They leave accumulating jump times
open. The first public written account of a proof in that case is Zhouding Liu's (preprint dated 19
December 2026, on GitHub since 18 December UTC). We did not check it. The Lean proof is by axknxla,
later and independent.

Proved, for every adapted right-continuous control with paths of finite variation, coefficients that
are jointly measurable, adapted and bounded, with drift and volatility Lipschitz in space, and an
initial law with a square integrable density:

- Two solutions with values in the finite measures agree almost surely at all times of `[0, T]`
  (`MathFinLib.ae_forall_eq_of_isZakaiSolution`).
- At each time a solution has almost surely a density, and the expected squared `L²` norm of the
  density is at most `‖p₀‖² exp(M t)` with an explicit `M`
  (`MathFinLib.density_of_isZakaiSolution`).

The equation, the setting and the density argument are those of Calvia and Ferrari. The smoothing
estimate is that of Kurtz and Xiong (1999), as used by Calvia and Ferrari in Proposition 4.4. The
step for accumulating jump times is short, and it is in Liu's preprint: a jump of the control
translates the solution, a translation does not change the `L²` norm, and so the control drops out
of the energy identity. In Lean the control is removed at one frequency at a time by the factor
`exp(-i⟨l, ν_t⟩)` (`MathFinLib.movingFrame`), and the energy identity is integrated over the
frequencies.

The definition of a solution assumes that the integrands `ζ_{s-}(φ g_j)` are predictable with square
integrable paths. This holds when `g` does not depend on the outcome
(`MathFinLib.pathwiseSquareIntegrable_integral_leftLimit`).

Xiong, Xu and Yang (2026, Theorem 3.6) prove uniqueness when the coefficients depend on the path of
the observation. After moving a solution back by the control their theorem would ask for bounded
derivatives in space of the coefficients up to order `⌊d/2⌋ + 4` and a locally bounded moment of
order `d + 4`. They do not mention singular controls.

In dimension one, a finite law moved by a right-continuous path of finite variation solves the
equation without drift, volatility and observation
(`MathFinLib.integral_shift_eq_add_zakaiControl`), so the definition has solutions when the jump
times accumulate.

Not proved: that the unnormalised filter solves the equation, which is Theorem 3.4 of the source.
The filter is not defined, so `def:zakai-equation` stays on the frontier. Not proved either: that
the densities form a right-continuous process with left limits in `L²`, which the source states and
Theorem 1.1 of Liu's preprint states for every control, and uniqueness without a square integrable
initial density.

The [worked example](../MathFinLibExamples/Applications/AccumulatingPayouts.lean) is a lender's view
of the unseen cash of a firm whose payout dates pile up at the end of the year. Two desks that solve
the equation agree. Without business risk and without reports the only solution is the first
estimate moved down by the amount paid.

### Integration by parts for an Itô process and a path of finite variation (2026-12-23)

One `full` entry in benchmarks/stochastic_calculus.json, `mf-ito-by-parts-finite-variation`. Modules
`Probability/Analysis/` (`VectorMeasurePrimitive`, `BoundedVariationPath`) and
`Probability/Brownian/Ito/Filtered/` (`ItoHorizon`, `FiniteMeanEnergy`, `ItoSecondMoment`,
`IntegrationByParts`, `ItoProcess`).

The integrator is a right-continuous path `v` of finite variation on the half-line. It may jump, and
the jump times may accumulate. The integral is Mathlib's, against the Stieltjes vector measure of the
path. For a predictable integrand with locally bounded paths it is the pathwise integral of
`FiniteVariationIntegral` (`IsCadlagFiniteVariation.setIntegral_vectorMeasure_eq`).

The result is classical. Karatzas and Shreve (§3.3) have it for continuous semimartingales, Jacod
and Shiryaev for semimartingales with jumps.

Proved:

- Integration by parts. For an Itô process `X` with drift and integrands of finite mean energy and
  an adapted `v` that is bounded by a constant, `v_t X_t - ∫ X dv` is an Itô process with drift `v
  α` and integrands `v_{s-} γⱼ` (`isItoProcess_mul_sub_integral`).
- The chain rule for a function of such a path, for the path and for its measure
  (`setIntegral_differenceQuotient`, `vectorMeasure_comp_eq_withDensity`), and the splitting of an
  integral into the jumps and the rest (`hasSum_leftJumpSet`).
- The mean and the second moment of an Itô process with a deterministic initial value
  (`IsItoProcess.integral_eq`, `IsItoProcess.integral_sq`).

Not covered: integrators of locally finite variation that are not of finite variation on the whole
half-line, unbounded `v`, and semimartingales `X` with jumps. The equality holds almost surely at
each time, not at all times at once.

The [worked example](../MathFinLibExamples/Applications/BlockTradeExecution.lean) sells a block
under permanent linear price impact. The price without the order has no drift and integrands of
finite mean energy. Then every bounded, adapted, right-continuous schedule of finite variation from
`q` to `0`, blocks included, has the expected proceeds `q c - κ q² / 2`. A block is paid the average
of the price before and after it. The schedule sets the variance.

### One Snell envelope for a nondominated family of laws (2026-12-23)

Five `full` entries: `mf-robust-snell-aggregation`, `mf-snell-envelope-irregular-reward`,
`mf-snell-envelope-one-law-discrete` and `mf-snell-envelope-all-martingale-laws` in
benchmarks/stochastic_foundations.json, and `mf-robust-american-price` in
benchmarks/american_options.json. Eleven modules, most of them in
`Probability/Martingales/RobustSnell`.

- For a nonempty family of laws with conditional laws on a standard Borel space, a filtration of
  countably generated σ-algebras, and a reward that is optional for `𝓕₊`, integrable at each
  stopping time under each law and bounded above in expectation, one process is the Snell envelope
  under every law (`MathFinLib.exists_isSnellEnvelope`). No law need dominate the others, and the
  paths of the reward need no regularity. Rodrigues (arXiv 2506.14553, Theorem 2.3) has this for
  càdlàg rewards on the space of càdlàg paths. For rewards that are optional for `𝓕₊` the first
  public written account is Zhouding Liu's (preprint of December 2026, Theorem 1.1), on the same
  space; we did not check its proof. The Lean proof is by axknxla, later and independent. It is
  stated for any standard Borel space. That it contains Liu's theorem is not proved. For
  right-continuous rewards the envelope is càdlàg (`exists_isSnellEnvelope_isCadlag`).
- All martingale laws of countably many nonnegative right-continuous prices are such a family
  (`ConditionalLaws.ofMartingale`). These are true martingale laws, not local ones, and the prices at
  time zero are not fixed.
- The two special cases: one law (`exists_isSnellEnvelope_of_measure`), and one law in discrete
  time, where the envelope is the library's `snellEnvelope` (`isSnellEnvelope_snellEnvelope`).
- In a market the supremum over the laws of the expected initial envelope is the supremum of the
  American prices (`Market.exists_isSnellEnvelope_exerciseValue`).

The reward is optional for the raw right-continuous filtration `𝓕₊`, and the envelope is optional
for the completed filtration `𝓖₊`. The theorem does not cover rewards that are optional for `𝓖₊`
only. For those a second preprint of Liu (22 December 2026, Theorem 1.1) states a counterexample. The
horizon is finite. The conditions on the family are hypotheses. They are proved for one law, for all
martingale laws, and for shifted laws on a space with a concatenation and a shift that satisfy five
rules. The space of the continuous paths that start at zero satisfies them
(`Concatenation.startedPath`). They are not checked for the Skorokhod space, and the family of the
semimartingale laws with prescribed characteristics (a volatility between two bounds) is not
constructed.

This is the aggregation half of MF-OP-010. The superhedging duality is not in Lean. Liu's first
preprint states it for saturated families of σ-martingale measures with dominating diffusion
(Theorem 1.2), so the record of the problem is `resolution_reported`.

### Analytic selection and one step of a robust dynamic programme (2026-12-23)

Two `full` entries in benchmarks/stochastic_foundations.json: `mf-analytic-selection` and
`mf-robust-dynamic-programming-step`. Four modules in `Probability/Analysis`.

- An analytic subset of `X × Y`, for any measurable space `X` and a standard Borel space `Y`,
  contains the graph of a universally measurable map over its projection
  (`MeasureTheory.IsMeasurableAnalytic.exists_selection`). The library had the case of a Borel map
  between standard Borel spaces, and BrownianMotion has a selection outside a null set of one law.
- Upper semianalytic functions, their integrals against a law that varies, and the upper expectation
  over an analytic set of laws, with an `ε`-optimal universally measurable choice of laws
  (`MeasureTheory.exists_selection_upperExpectation`).
- The probability laws on a standard Borel space form a standard Borel space for the σ-algebra of
  the evaluations (`MeasureTheory.standardBorelSpace_probabilityMeasure`). That this is the Borel
  σ-algebra of the weak topology is not proved.

The mathematics is in Bertsekas and Shreve (1978), chapter 7. In Proposition 7.49 and in the
`ε`-optimal part of Proposition 7.50 their selections are measurable for the σ-algebra generated by
the analytic sets, which is more than universal measurability. The integral of a function that is only universally measurable is not treated, and choices made at
several dates are not composed into one law.

### Schrödinger potentials for joint SPX/VIX calibration (2026-12-23)

Seven `full` entries: `mf-spx-vix-integrable-potentials`, `mf-spx-vix-small-spread`,
`mf-spx-vix-integrable-potentials-given-law`, `mf-spx-vix-potentials-characterisation`,
`mf-spx-vix-no-potentials` and `mf-spx-vix-potentials-not-integrable` in
benchmarks/volatility_smile.json, `mf-schrodinger-potentials-optimal-hedge` in
benchmarks/risk_measures.json. New folders `Pricing/Calibration` and `Models/ModelFree/SpxVix`, and
four modules in `Probability/Analysis`.

The smiles of an index at two dates and of its volatility index at the first date fix three laws.
Among the joint laws that fit them, with the two conditional means that the martingale property and
the definition of the VIX ask for, take the one of least entropy relative to a reference law `R`.
Guyon uses this law for the joint calibration. Nutz and Wiesel (2024) write that it remains open
whether its density is the exponential of the payoff of a portfolio of options, index and log
contracts, with integrable parts (MF-OP-004).

The first public written account of an answer is Zhouding Liu's preprint, public since 21 December
2026. We did not check its proofs. The Lean proof is by axknxla, later and independent. Not in the
preprint are the Lean proof, more reference laws in the theorems
on integrability (finite entropy of the product relative to `R`, where Liu asks from Proposition 2.2
on for a density between two positive constants, up to integrable factors of the marginals), a
theorem for a given calibrated law (`SpxVix.integrable_potentials`) that does not ask that the
conditional mean stays in a compact set inside the convex hull, the setting of any finite-dimensional space, and the two examples. Where both apply,
the theorems of Liu state more: the potentials are bounded except for `h`, which grows at most like
`1 + y + |log y|`, and each gain is integrable.

- **A test on the smiles.** The mean of `X` must be the mean of `Y`, and the mean of `V²` the price
  of the variance swap. This is necessary for calibration. Suppose also that two bounded functions
  `ψ₁(Y)`, `ψ₂(Y)` with prescribed first moments make an explicit density at least `δ > 0`
  (`MathFinLib.SpxVix.IsCalibratingWeight`). If the product of the three smiles has finite entropy
  relative to `R`, and `R` has the null sets of a product measure, then the law of least entropy
  exists and has potentials, the option payoffs are integrable, the gain from trading at the first
  date is integrable with conditional mean zero, and the potentials solve the dual problem if `R` is
  equivalent to the product (`MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials`). No
  hypothesis asks for a joint law. The test is the general form of Theorem 1.1 of Liu, which has
  `ψ(y) = Σ⁻¹ (T(y) - b)` for compact smiles.
- **The test can be passed.** For every law of `Y > 0` that no two points carry, with means of `Y`
  and `log Y`, all `X` and `V` with the right means and a small enough spread pass it
  (`MathFinLib.SpxVix.exists_isCalibratingWeight`). How small is not computed. Liu has the example
  of a uniform law on `[1, 4]`.
- **When there are potentials.** Let `R` have the null sets of a product measure. Then there are
  potentials exactly if some calibrated law of finite entropy charges every event that the product
  of the three smiles charges (`MathFinLib.SpxVix.potentials_tfae`). It does not say when there is
  such a law, and the parts of its proof are known. Liu (Lemma 2.1) has the step from such a law to
  potentials for `R` equivalent to the product. The converse is immediate.
- **Integrable without a small spread.** Let such a law be given, and let the product of the three
  smiles have finite entropy relative to `R`. Let the smiles of `X` and `V` have no atoms and live
  on compact intervals of positive numbers, and let `Y` exceed with positive probability a level
  that `X` does not exceed. Then the potentials are integrable in the same sense
  (`MathFinLib.SpxVix.integrable_potentials`). That such a law exists is a hypothesis on a joint
  law. It is the analogue of Assumption 2.1 of Nutz and Wiesel, and it is necessary.
- **What can go wrong.** There are smiles with densities on compact intervals without any potentials
  (`MathFinLib.SpxVix.exists_isMinEntropy_without_potentials`). The obstruction is the reducibility
  of Beiglböck and Juillet, which Nutz and Wiesel (Remark 2.2) use for two marginals; the constraint
  on the VIX does not remove it. For these smiles Theorem 3.1 of Liu excludes an equivalent
  calibrated law and potentials with bounded parts; that there are no measurable potentials is
  proved here. And there are smiles with an index that is unbounded at both dates and a VIX away
  from zero, for which potentials exist and the option payoff `h(Y)` is never integrable
  (`MathFinLib.SpxVix.exists_potentials_not_integrable`). That the gain from `Δ` and the gain from
  `Γ` can fail to be integrable one by one is another failure, and it is due to Liu (Theorem 6.1).
- **What they are for.** `-1/γ` times the potentials is the best portfolio of an investor with the
  view `R` and exponential utility, and it is worth the least entropy divided by `γ`
  (`MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk`). For a martingale with one
  quoted law this duality is due to Nutz, Wiesel and Zhao (2023).

The characterisation, the test and the integrability are proved for three marginals and a
conditional mean in a finite-dimensional space (`MathFinLib.CalibrationProblem`); the joint
calibration is the case of the curve `y ↦ (y, -(2/τ) log y)` in the plane.

Two general results that the proofs use have no entry yet. Limits almost everywhere of sums
`f(x) + g(v) + h(y) + p(x, v) (T(y) - s₁(x) - s₂(v))` are of this form, if no non-zero affine
function vanishes almost everywhere along `T`
(`MathFinLib.exists_change_tendsto_measurable`). And for a compact set in the interior of the
convex hull of the support of a law, every point of the set is the mean of a law with a bounded
density that depends measurably on the point (`MathFinLib.exists_bounded_density`).

Not proved in Lean, and treated by Liu under further assumptions: an exact criterion on the smiles
(Theorems 3.1 and 4.1), a VIX that may approach zero (Theorem 5.1), and when the gain from the index
and the gain from the log contracts are integrable one by one (Theorem 6.1, for laws of `X` and `Y`
with densities: under every calibrated law of finite entropy exactly if `1/V` has a mean; the
positions of the optimiser exactly if `1/V²` has one).

Not proved: anything for an index with unbounded support at the first date beyond the example; that
the dual supremum of the second example is not attained. The smiles of both examples charge disjoint
intervals.

The [worked example](../MathFinLibExamples/Applications/SmileView.lean) is an investor with a view
of the joint law who trades the three smiles. The view is worth something exactly if it is not
calibrated.

### Laws of least relative entropy (2026-12-23)

Three `full` entries: `mf-entropy-projection` and `mf-entropy-moment-constraints` in
benchmarks/stochastic_foundations.json, `mf-exponential-hedge-finitely-many-instruments` in
benchmarks/risk_measures.json. New folder `Probability/Laws/Entropy` with three modules.

- A convex set of laws that is closed under `L¹` limits of densities with bounded entropy, and that
  contains a law of finite entropy, has exactly one law of least entropy
  (`MathFinLib.existsUnique_isMinEntropy_of_isEntropyClosed`). It satisfies Csiszár's inequality
  (`MathFinLib.IsMinEntropy.klDiv_add_klDiv_le`), so it charges every event that some law of finite
  entropy in the set charges. The results are Csiszár's (1975).
- Under countably many moment constraints with exponential moments the law of least entropy is the
  limit of exponential laws fitted to finitely many of them
  (`MathFinLib.exists_isEntropyFit_tendsto`). The coefficients of the fitted laws are not studied.
- With finitely many hedging instruments on any probability space the entropic risk of the residual
  loss attains its minimum, if there is an equivalent pricing law of finite entropy under which the
  liability is integrable (`MathFinLib.exists_isMinOn_entropicHedge`). Before, attainment was proved
  on finite state spaces and was a hypothesis elsewhere. The finite theorem is now a corollary.
  Every residual loss must have an exponential moment. The gains form a linear space, so for a
  bounded liability each gain has all of them, and a stock with a lognormal price is excluded. That
  the absence of arbitrage gives such a pricing law is not proved.

### Default with a random intensity, and the CIR bond price (2026-12-23)

Three `full` entries: `mf-cox-default-time-random-intensity` and `mf-cir-intensity-survival` in
benchmarks/credit.json, `mf-cir-bond-expectation` in benchmarks/interest_rates.json. New modules
`Models/Credit/CoxConstruction`, `Models/Credit/CIRIntensity`, `Models/Rates/CIRBondPrice` and
`Probability/Brownian/SDE/FeynmanKac`.

Proved for the default time `τ`, the first time a cumulative hazard `Λ` reaches a unit exponential
clock (`Cox.defaultTime`). `Λ` is adapted and almost surely nonnegative, nondecreasing and
right-continuous; the integral of a progressive nonnegative intensity, finite at every date, is one.

- `P(τ > t | 𝓕_t) = e^{−Λ_t}` if the clock is independent of `𝓕_t`
  (`IsHazardProcess.condExp_lt_defaultTime`). Given also the default history up to `s ≤ t` it is
  `1{τ > s} e^{−(Λ_t − Λ_s)}` (`IsHazardProcess.condExp_lt_sup_defaultHistory`).
- If the clock is independent of `𝓕_T`, the short rate is progressive and almost surely integrable
  up to `T`, and the assets are known at `T`, a terminal claim paid if `τ > T` is worth the claim
  discounted at the short rate plus the intensity (`IsIntensity.value_defaultable`).
- The mixed survival probability of the constructed time is `measure_lt_defaultTime_prod`.

Proved for the solution `V` of `dV = κ(θ − V) dt + ξ√V dB` with `κθ ≥ 0`, `V_0 ≥ 0` and `ξ ≠ 0`,
without the Feller condition: `𝔼[exp(−∫₀ᵀ V)]` is `cirBondFormula` at `V_0` (`cirBondPrice_eq`), with
its conditional form at `t ≤ T` (`cirBondPrice_condExp`), and it is the price of the zero-coupon bond
in the market of the CIR short rate (`price_zeroCouponBond_cir`). The tool is the
exponential-affine transform of an Itô process, with the state as the discount rate
(`HasItoDifferential.condExp_exp_affine`). With `V` as the intensity, `P(τ > t)` is the same formula
(`cir_survival_prod`).

Not proved: the value of a payment at the default time for a random intensity, and a joint model of a
CIR short rate and a correlated CIR intensity. The
[worked example](../MathFinLibExamples/Applications/DefaultableBondCIR.lean) has a constant short
rate; the spread of a corporate zero-coupon bond is then affine in the current intensity.

### Optimal portfolios and no arbitrage in one period (2026-12-23)

Two `full` entries in benchmarks/no_arbitrage.json, `mf-one-period-optimal-portfolio-iff-no-arbitrage`
and `mf-one-period-marginal-utility-emm`. Module `Pricing/FTAP/OnePeriodUtility.lean`; the one-period
fundamental theorem `ftap_one_period_vector` now takes its measure from it.

Proved, for finitely many assets on any probability space, with a discounted excess return `Y` that
need not be integrable and with redundant assets allowed. For a concave, strictly increasing utility
on the real line, bounded above, an optimal portfolio exists from every capital exactly when there is
no arbitrage (`exists_isOptimalPortfolio_iff_noArbitrage`). For a strictly concave one, two optimal
portfolios differ by one with almost surely zero gain (`IsOptimalPortfolio.iff_sub_mem_gainsKernel`).
If `u` is concave, strictly increasing and differentiable and every portfolio near `θ` has finite
expected utility, `θ` is optimal exactly when `u'(w + ⟪θ, Y⟫)`, normalised, is the density of an
equivalent martingale measure (`isOptimalPortfolio_iff_isCentringMeasure`). For the exponential
utility that measure is an exponential tilt.

The source is Spreij's lecture notes *Portfolio Theory*, Theorems 6.5 and 6.6 and Proposition 6.7,
which follow Föllmer and Schied, *Stochastic Finance*, §3.1. Theorem 6.6 assumes finite expected
utility for every portfolio and concludes that marginal utility is integrable against the prices.
The frontier entry took this integrability as the hypothesis, which is not sufficient. The
[worked example](../MathFinLibExamples/Applications/HeavyTailedClaims.lean) has an exponential
utility and one asset with gain `3 - ω²`, `ω` standard exponential, for which holding nothing is
optimal, marginal utility is constant, and the mean gain is `1` (`square_claim`).

Not proved here: a utility on a half-line, such as the logarithm or a power, a constraint on the
portfolios, a random endowment, consumption at the first date, and more than one period.

### Convex risk measures with the least penalty (2026-12-23)

Two `full` entries in benchmarks/risk_measures.json, `mf-convex-risk-representation` and
`mf-entropic-risk-least-penalty`. New modules `Risk/ConvexRepresentation` and
`Probability/Laws/DonskerVaradhan`.

Proved, on any probability space, for real-valued functions `ρ` of the essentially bounded losses:

- If `ρ` is monotone, cash additive and convex and has the Fatou property, it is the supremum of
  `E_Q[X] - α(Q)` over the probability measures `Q ≪ P` with `α(Q) = sup_X (E_Q[X] - ρ(X))`
  (`convexRisk_representation`). Every penalty that represents `ρ` is at least `α` at these measures
  (`IsRepresentedByPenalty.leastPenalty_le`).
- Some penalty represents `ρ` if and only if `ρ` has these four properties
  (`isConvexOnBoundedLosses_and_hasFatouProperty_iff`). Six conditions equivalent to the Fatou
  property of a convex risk measure are in `tfae_hasFatouProperty_of_convex`.
- The least penalty of a coherent `ρ` is `0` or `∞` (`IsCoherentOnBoundedLosses.leastPenalty_eq`).
  `delbaen_representation` keeps its statement and is now this case.
- The least penalty of the entropic risk measure at `Q ≪ P` is `H(Q | P)/γ`
  (`leastPenalty_entropicRisk`). It rests on the Donsker–Varadhan formula for two arbitrary
  probability measures (`isLUB_klDiv_donskerVaradhan`).

Penalties have values in the extended reals. They can be negative, because `ρ(0) = 0` is not assumed,
and `-∞` cannot occur at a probability measure `Q ≪ P` (`IsRepresentedByPenalty.ne_bot`).

The weak-star closure of the acceptance set was proved for cones. It now holds for convex sets: the
Krein–Šmulian theorem is extended from cones to convex sets
(`WeakBilin.isClosed_iff_closure_inter_closedBall_subset`), and a convex set of bounded random
variables is weak-star closed exactly when it is closed under bounded almost sure convergence.

Not proved: when the supremum is attained, and anything for losses that are not bounded.

### Verification for the HJB equation, and Merton's portfolio problem (2026-12-23)

Three `full` entries: `sc-hjb-verification` in benchmarks/stochastic_calculus.json, and
`mf-merton-fraction` and `mf-merton-adapted-strategies` in benchmarks/portfolio_and_performance.json.
New modules `Probability/Brownian/SDE/HJBVerification` and `Choice/Portfolio/MertonPortfolio`.

Proved for a controlled diffusion with measurable coefficients on a finite horizon, stopped when its
state leaves an open domain:

- If `V` is a classical supersolution of the Hamilton–Jacobi–Bellman equation, a control along which
  `V` plus the collected rewards has an integrable lower bound has at most the expected reward
  `V (t₀, x)`. What the expression in the equation falls short of zero along the control, integrated
  over time, has at most the difference as its expectation (`IsSupersolution.lintegral_gap_le`).
- A control along which the expression in the equation is zero, which collects `V` at its end and
  makes the stochastic integral a martingale, attains `V (t₀, x)`, so this is the greatest expected
  reward (`IsSupersolution.isGreatest`). Only this control needs the martingale condition.

Proved for one stock with constant coefficients and a bank account, for power utility and the
logarithm:

- Among the constant fractions of the wealth in the stock, `(m - r) / (γ σ²)` is the only best one,
  with the certainty equivalent of each fraction.
- It is optimal among all predictable strategies of finite energy with a wealth that is never
  negative, and every optimal strategy holds it at almost all times. For `γ ≥ 1` the terminal wealth
  has to be positive.
- For `0 < γ < 1` and wealth that stays positive this is `IsSupersolution.isGreatest` applied to the
  value function (`isGreatest_integral_reward_crraUtility`). For `γ ≥ 1` the value function is not
  bounded below. There, and for wealth that may reach zero, the upper bound is
  `IsSupersolution.lintegral_gap_le` for the wealth plus a small bank deposit, and attainment is
  computed from the lognormal law.
- A self-financing portfolio (`IsSelfFinancingPortfolio`) with a nonnegative value is such a strategy.

Not proved: that a value function is smooth or that a maximiser exists, the dynamic programming
principle, consumption, several stocks, constraints on the position, and that every strategy is a
self-financing portfolio.

### Self-financing does not depend on the numéraire (2026-12-23)

Two `full` entries: `mf-self-financing-numeraire-invariance` in benchmarks/no_arbitrage.json and
`sc-ito-formula-predictable-coefficients` in benchmarks/stochastic_calculus.json. New modules
`Pricing/SelfFinancingNumeraire` and, in `Probability/Brownian/Ito/Filtered/`,
`PredictableItoFormula` and `ItoDifferential`.

Proved, for finitely many Itô prices `Sⁱ` of a finite Brownian family with continuous paths, with the
null sets in the initial information, on `[0, T]`:

- Predictable holdings are self-financing in the prices `Sⁱ` if and only if they are in the prices
  `Sⁱ/N`, for every Itô process `N` without zeros (`isSelfFinancingPortfolio_div_iff`). The
  integrability of the gain is not assumed in the other unit; it carries over in both directions.
- With holdings in the numéraire itself, or in a bank account `dN = r N dt`, the wealth in
  units of `N` moves only through the other assets (`isSelfFinancingPortfolio_option_iff`,
  `isSelfFinancingPortfolio_bank_iff`).
- For the same processes, functions of class C², products and quotients have Itô differentials again,
  and the coefficients are unique (`HasItoDifferential.comp`, `mul`, `div`, `unique`).

These rules come from Itô's formula for predictable coefficients (`ito_formula_predictable`), for
functions of class C^{1,2} on an open set of times and states and up to a stopping time. It does not
need the null sets in the initial information.

`IsSelfFinancingPortfolio` asks for the integrability of the gain of the whole portfolio, not of each
asset. Since 2026-12-24 it is the only notion of the library: `IsSelfFinancing`, for a market with a
numéraire, is its case for the prices of the numéraire and the assets. The earlier notion for one stock
and a bank account, which asked for each gain separately, is gone, and so are the comparison theorems.
The [worked example](../MathFinLibExamples/Applications/NumeraireChange.lean) has self-financing
holdings with an interest that is not integrable on its own. It also measures a call hedge in shares.

Not proved: jumps, dividends, consumption, and an infinite horizon. Admissibility is not treated.

### Superhedging and the optional decomposition in discrete time (2026-12-23)

Three `full` entries in benchmarks/risk_measures.json, `mf-discrete-superhedging-duality`,
`mf-discrete-superhedging-initial-information` and `mf-discrete-optional-decomposition`. New modules
`Pricing/FTAP/GeneralSuperhedging` and `Probability/Analysis/ConvexCombinationLimit`; the
decomposition is in `Risk/OptionalDecomposition`.

Proved, for finitely many assets and dates on any probability space without arbitrage, with prices
that need not be integrable and assets that may be redundant:

- A number superhedges a measurable claim if and only if no equivalent martingale measure that
  integrates the claim prices it higher (`predictablySuperhedges_const_iff_forall_integral_le`). For
  a nonnegative claim the infimum of these numbers is the supremum of the prices in `[0, ∞]`
  (`iInf_superhedgingCapital_eq_iSup_lintegral`). A finite supremum is attained by a hedge
  (`isLeast_superhedgingCapital_iSup_lintegral`). If it is infinite, no constant capital superhedges
  the claim.
- The initial σ-algebra is arbitrary. A capital known at time zero superhedges a measurable claim if
  and only if it dominates the conditional price under every equivalent martingale measure that
  integrates the claim (`predictablySuperhedges_iff_forall_condExp_le`). If some such capital
  superhedges, there is an almost surely least one (`exists_least_superhedgingCapital`).
- An adapted process is a supermartingale up to the horizon under every equivalent martingale
  measure if and only if each of them integrates it at every date and it is, almost surely, its
  initial value plus predictable gains less one adapted increasing process
  (`forall_isEMM_supermartingale_iff_exists_optionalDecomposition`).
- Terminal gains are closed under almost sure limits (`predictablyReplicates_zero_of_tendsto`), and
  so are the claims superhedged from zero capital (`predictablySuperhedges_zero_of_tendsto`).

The library's proof of the Dalang–Morton–Willinger theorem uses no closedness, so closedness is
deduced here from the attainability criterion. The finite-state theorems
`dynamicSuperhedgingPrice_isLUB_emmPriceRange`, `exists_dynamicSuperhedge_at_price` and
`exists_optionalDecomposition` keep their statements and are derived from the general ones.
`dynamicSuperhedgingPrice_isLUB_martingale`, over all martingale laws of a finite state space, is
not an instance and keeps its proof.

Not proved: superhedging of American claims, and a criterion for the existence of a superhedging
capital known at time zero.

### The stochastic exponential with jumps, and a jump-diffusion with paths (2026-12-23)

Seven `full` entries: `sc-stochastic-exponential-jumps`, `sc-yor-product-formula`,
`sc-stochastic-logarithm` and `sc-stochastic-exponential-local-martingale` in
benchmarks/stochastic_calculus.json, `mf-jump-diffusion-paths`, `mf-jump-diffusion-price-equation`
and `mf-jump-ruin-probability` in benchmarks/jumps_and_variance_swaps.json. Four new modules, three
in `Probability/Martingales/Semimartingale` and one in `Models/Jumps`. The mathematics is in the
textbooks. Unless said otherwise, the measure is finite and the filtration complete for it.

- `ℰ(X)_t = exp(X_t − X₀ − [X, X]ᶜ_t / 2) ∏_{s ≤ t} (1 + ΔX_s) e^{−ΔX_s}` for an adapted càdlàg `X`
  with an integral. Up to indistinguishability `Z₀ ℰ(X)` is the only adapted càdlàg solution of
  `Z = Z₀ + ∫ Z₋ dX` (`MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp`), for every size of the
  jumps.
- Yor's formula `ℰ(X) ℰ(Y) = ℰ(X + Y + [X, Y])`; the inverse `1 / ℰ(X)` when no jump is `−1`; `ℰ(X)`
  is positive if and only if every jump is greater than `−1`; the adapted càdlàg version of `ℰ(X)`
  is a local martingale if `X` is one. The filtration need not be right-continuous.
- The stochastic logarithm `∫ dS / S₋` inverts the exponential if neither the paths nor their left
  limits vanish (`MathFinLib.eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog`).
- `MathFinLib.contDoleansExp`, the density process of the Girsanov theorems, is the case of a
  continuous local martingale with bracket `∫ θ² ds`
  (`MathFinLib.IsLocalBracket.stochasticExp_ae_eq_contDoleansExp`).
- `[∫ H dX, ∫ K dY] = ∫ H K d[X, Y]` for processes with jumps
  (`MathFinLib.covariation_integral_ae_eq`).
- Poisson processes with right-continuous paths exist for every rate
  (`MathFinLib.exists_isPoissonProcess`), and so do the drivers of a jump-diffusion for every jump
  rate and jump law (`MathFinLib.exists_jumpDiffusionDrivers`). One set of drivers gives both of the
  library's notions: a `JumpDiffusionProcess` and, at each maturity, a `JumpDiffusionHyp`.
- The price of the jump-diffusion model as one process solves `dS = S₋ dX`
  (`MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral`).
- A position whose value moves by the factor `1 + f(J)` at a jump stays positive until `T` with
  probability `exp(−Λ T ν{f ≤ −1})`, and is ruined with the complementary one
  (`MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos`,
  `MathFinLib.JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos`).

Not proved: a criterion for `ℰ(X)` to be a martingale when `X` has jumps (the change of measure
takes the density process as given); an explicit solution of linear equations with other
coefficients or with an inhomogeneous term (for adapted càdlàg coefficients they have exactly one
solution, `MathFinLib.exists_isFunctionalLipschitz_linear`,
`MathFinLib.exists_isSemimartingaleEquationSolution`,
`MathFinLib.IsSemimartingaleEquationSolution.ae_eq`); that `simpleDoleansExp` and `stepDoleansExp`
are cases of `ℰ(X)`; that the filtration of the drivers is right-continuous; a hedge or the pricing
equation of the jump-diffusion; jumps of infinite activity for the price.

The [worked example](../MathFinLibExamples/Applications/LeveragedCrash.lean) finds the probability
that a crash ruins a position with constant leverage.

### Itô's formula for processes with jumps (2026-12-23)

Seven `full` entries: `sc-pathwise-ito-formula`, `sc-ito-formula-jumps`, `sc-ito-formula-jumps-real`,
`sc-semimartingale-smooth-image`, `sc-ito-formula-continuous-semimartingale` and
`sc-local-ito-integral-operator` in benchmarks/stochastic_calculus.json, `mf-delta-hedge-jump-gain` in
benchmarks/no_arbitrage.json. Four new modules in `Probability/Martingales/Semimartingale` and one in
`Probability/Analysis`. The mathematics is in the textbooks, and the proof is Föllmer's (1981).

- Föllmer's formula for one càdlàg path with a covariation along grids, in time and space and on an
  open set (`MathFinLib.HasCovariationAlong.ito_formula`). No probability is involved.
- The formula for finitely many adapted càdlàg processes with integrals, for a finite measure and
  any filtration, if their covariations have integrals too, for `f(t, x)` once continuously
  differentiable in time and twice in space on an open set that contains the paths and their left
  limits, up to a time `T` (`MathFinLib.ito_formula_cadlag`), and its form for integrals of the
  continuous parts of the covariations (`MathFinLib.ito_formula_cadlag_continuousPart`). The
  integrands `∂ᵢf(s, X_{s−})` are shown to be predictable and locally bounded.
- For a complete filtration it is enough that almost all paths stay in the open set, for a function
  of space alone (`MathFinLib.ito_formula_cadlag_real` for one process), and `f(X)` is a
  semimartingale if all paths and left limits stay there (`MathFinLib.isSemimartingale_comp`).
- Itô's formula for continuous semimartingales is a special case, as an equation between stochastic
  integrals (`MathFinLib.ito_formula_continuous`) and for given decompositions
  (`MathFinLib.ito_formula_isSemimartingaleDecomposition`). From Föllmer's formula for one path
  comes also the formula for a state driven by finitely many Brownian motions, now on an open set too
  (`MathFinLib.FilteredIto.ito_formula_localState_c12`). The statement of
  `sc-ito-formula-local-c12` did not change. Its old proof, by mollification in time, is gone.
- For a Brownian motion with continuous paths, the local Itô integral on `[0, T]` of a predictable,
  locally bounded process that is square integrable in time on every path is its integral in the
  general sense (`MathFinLib.IsIntegralOperator.localItoMod_ae_eq`). For a complete filtration every
  predictable, locally bounded process has a version with that property, and one local martingale on
  the half-line gives the integral on every horizon
  (`MathFinLib.exists_isLocalMartingale_localItoMod_ae_eq`).
- In a market with a local pricing law the gain of a delta-hedged option on finitely many assets is
  theta, half of gamma against the continuous part of the covariations, and at each jump of the
  prices the distance between the value and its tangent plane
  (`MathFinLib.Market.value_sub_sum_holdingGain_ae_eq`). If the value is convex in the prices, jumps
  never hurt the holder (`MathFinLib.Market.theta_gamma_le_value_sub_sum_holdingGain`).

Convex functions which are not C² are treated for one semimartingale with continuous paths and
functions on the whole line (`MathFinLib.IsLocalTime.ito_tanaka_meyer`, see "Local time" above).

Not proved: convex functions which are not C² of a semimartingale with jumps, or given on an open
interval only, functions given on an open set which the left limits may leave, and any statement that
`v` prices or replicates the option. The sum over the jumps as an integral against the measure of the
jumps, with its compensator, is in the section on the Itô–Lévy formula (`thm:ito-levy-formula`).

The [worked example](../MathFinLibExamples/Applications/DeltaHedgeJumps.lean) gives a lower bound for
the loss of a desk which has sold a hedged straddle when the price gaps.

### Rules of the integral with jumps, local martingales, covariation (2026-12-23)

Six `full` entries: `sc-jump-integral-rules`, `sc-jump-integral-local-martingale`,
`sc-burkholder-weak-type` and `sc-quadratic-covariation-jumps` in
benchmarks/stochastic_calculus.json, `mf-jump-gains-no-arbitrage` and `mf-position-limit-gain-bound`
in benchmarks/no_arbitrage.json. Six new modules in `Probability/Martingales/Semimartingale`. The
mathematics is in the textbooks.

- `Δ(∫ H dX) = H ΔX`; the integral against a stopped process is the integral of the integrand cut at
  the stopping time; the integral does not change when the filtration gets smaller
  (`MathFinLib.IsIntegralOperator.jump_ae_eq`, `ae_eq_cutIoc_of_stopped`, `ae_eq_of_le`).
- `∫ H dM` is a local martingale for a càdlàg local martingale `M`, jumps included, and a predictable
  locally bounded `H`, on any filtration on which the integral exists
  (`MathFinLib.IsIntegralOperator.isLocalMartingale`). For a square integrable martingale and a
  bounded `H` there is Itô's isometry at each time `T`, for the `L²` norms, with a finite measure on
  the predictable sets (in the proof the Doléans measure of `M²` up to `T`).
- Burkholder's weak-type inequality `r P(sup_{t ≤ T} |∫₀ᵗ H dM| ≥ r) ≤ 2 c E|M_T − M_0|` for a càdlàg
  martingale and a predictable `|H| ≤ c`, and in discrete time for martingale transforms
  (`MathFinLib.IsIntegralOperator.mul_measure_supUpTo_le`,
  `MathFinLib.mul_measure_le_martingaleTransform_le`).
- `[X, Y] = XY − X₀Y₀ − ∫ Y₋ dX − ∫ X₋ dY` is the limit of the sums of products of increments along
  deterministic grids, uniformly on bounded intervals in probability
  (`MathFinLib.tendstoUcp_productSum`). It is increasing for `X = Y`, has the jumps `ΔX ΔY`, and is
  `∑ ΔA ΔX` against a path of locally bounded variation. For a continuous local martingale it is the
  bracket (`MathFinLib.IsLocalBracket.covariation_ae_eq`). The dyadic statements for continuous
  processes, `IsLocalBracket.tendsto_measure_sqSum` and
  `IsSemimartingaleIntegral.tendsto_measure_leftPointSum`, now follow from the general ones.
- In a market with a finite law, a filtration complete for it and a local pricing law, the gains of
  predictable locally bounded holdings in assets with càdlàg deflated prices are local martingales
  under it, and a total gain which is bounded below on `[0, T]` and nonnegative at a time vanishes
  there (`MathFinLib.Market.no_arbitrage_sum_holdingGain`).

Not proved: sums along partitions by stopping times, and the inequalities of Burkholder, Davis and
Gundy for martingales with jumps. For continuous local martingales they are in a section of
2026-12-25 (`MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le`,
`MathFinLib.IsLocalBracket.lintegral_rpow_le`). The predictable bracket is the compensator of `[M, M]`
(`MathFinLib.isPredictableBracket_iff_covariation`). Itô's formula with jumps is in the section
above. The first fundamental theorem for prices with jumps and the integral of processes which are
not locally bounded are in the sections of 2026-12-24.

The [worked example](../MathFinLibExamples/Applications/PositionLimit.lean) bounds the probability of
a large gain or loss under a position limit by the price of a straddle.

### The stochastic integral of semimartingales with jumps (2026-12-23)

Five `full` entries: `sc-local-martingale-integrator`, `sc-general-semimartingale-integral` and
`sc-semimartingale-integral-decomposition` in benchmarks/stochastic_calculus.json,
`mf-jump-price-gains` and `mf-revealed-market-gains` in benchmarks/no_arbitrage.json. New folder
`Probability/Martingales/Semimartingale` with six modules, and `Pricing/RevealedMarketGains`.

- A semimartingale is `X₀ + M + A` with a càdlàg local martingale `M` and an adapted càdlàg process
  `A` of locally bounded variation. For a finite measure and a filtration complete for it, `X` has
  exactly one integral of the locally bounded predictable processes
  (`MathFinLib.IsSemimartingale.exists_isIntegralOperator`): adapted and càdlàg, linear, equal to the
  elementary sum on simple integrands, continuous under dominated convergence. Before, the integral
  was defined for continuous semimartingales. The new one agrees with it
  (`MathFinLib.IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff`), and at each time it is a
  stochastic integral in the sense of BrownianMotion's `IsStochasticIntegral`
  (`MathFinLib.IsIntegralOperator.isStochasticIntegral`).
- The filtration need not be right-continuous. Without that a predictable process with bounded paths
  need not be locally bounded, because the definition asks for stopping times of the filtration.
- The proof has no decomposition of `M`. The Doléans measure of the submartingale `√(1 + M²)`
  controls the elementary integrals against a martingale in probability
  (`MathFinLib.isIntegrator_of_isLocalMartingale`). The approach through control measures is in the
  spirit of Bichteler (1981) and Métivier–Pellaumail (1977); neither text was read.
- Against a process of finite variation the integral is the Stieltjes integral along the paths, also
  as an integral against Mathlib's vector measure of a path
  (`MathFinLib.IsIntegralOperator.ae_eq_setIntegral_vectorMeasure`).
- In a market with a finite law, a filtration complete for it, a local pricing law and a càdlàg
  deflated price, the gain of a predictable locally bounded holding is the same integral under every
  equivalent law (`MathFinLib.Market.isIntegralOperator_holdingGain`).
- For a value revealed at a random time the gain is the holding at that time times the jump
  (`MathFinLib.Market.holdingGain_revealed`). The time may have any law. If the value is independent
  of the time and quoted at its mean, and the units held at the revelation are integrable, the gain
  is integrable and has mean zero (`MathFinLib.Market.mean_holdingGain_revealed_prod`).

The section does not cover that every integrator is a semimartingale (Bichteler–Dellacherie) and the
integral of processes which are not locally bounded. Both are proved in the sections of 2026-12-24.
That `∫ H dM` is a local martingale when `M` jumps, no arbitrage for prices with jumps, and Itô's
formula with jumps are in the two sections above.

The [worked example](../MathFinLibExamples/Applications/JumpGains.lean) trades an announcement which
moves a price from 100 to 110 or 90.

### The early-exercise premium of the American put (2026-12-23)

Two `full` entries in benchmarks/american_options.json, `mf-american-put-premium-integral` and
`mf-american-put-premium-positive-iff`. Modules `Models/BlackScholes/American/PremiumIntegral.lean`,
`Stopping/Regularity/WaitingRate.lean` beside it, and `Probability/Martingales/ConditionalRate.lean`.

Proved, for a driver with continuous paths, `K, σ, S > 0` and `r ≥ 0`, with `b` the exercise boundary
as a function of the time to maturity:
- without dividends the American put is the European put plus
  `∫₀ᵀ e^(-ru) r K Q(S_u ≤ b(T - u)) du`, for every `T ≥ 0` in the model
  (`americanPutValue_eq_bsPutPrice_add_premium`) and for `T > 0` as prices of the Black–Scholes market
  (`americanPrice_eq_price_europeanPut_add_premium`). For a dividend yield `q` of any sign `r K` becomes
  `r K - q S_u` (`americanPutValue_eq_bsDivPutPrice_add_carry`);
- at a positive time to maturity the boundary is positive, and the American put strictly dearer than the
  European put at every spot, exactly when `r > 0` or `q < 0`
  (`brownianUsualExerciseBoundary_pos_iff`, `bsDivPutPrice_lt_americanPutValue_iff`);
- in that case the premium has its closed form in `Φ`, and `b` satisfies the integral equation that the
  formula gives at the spot `b(τ)` (`brownianUsualExerciseBoundary_integral_equation_dividend`).

The discounted value plus the accumulated carry is a martingale
(`martingale_discounted_americanPut_add_carry`). Its drift is found from the conditional rate
(`martingale_sub_integral_of_condExp_rate`), which needs neither smooth fit nor continuity of the
boundary. The scaling `brownianUsualExerciseBoundary_eq_scaled_canonical` no longer asks for
`0 ≤ q ≤ r`, and the copies of it for `q ≥ 0` are gone.

The sources are Carr, Jarrow and Myneni (1992) and Kim (1990). The formulas were compared with (2.8)
and (2.11) of Nedaiasl, Foroush Bastani and Rafiee (arXiv 1710.00161), which state Kim's equation and
premium formula with dividends; no theorem numbers of the originals are given.

Not proved: that `b` is the only solution of its integral equation (Peskir 2005), and anything for a
negative rate.

The [worked example](../MathFinLibExamples/Applications/EarlyExercisePremium.lean) bounds the error of
pricing an American put with the European formula by the interest on the strike.

### Kyle's sequential auctions (2026-12-23)

One `full` entry in benchmarks/market_microstructure.json, `mf-kyle-sequential`. New modules
`KyleRecursion`, `KyleSequentialModel` and `KyleSequential` in `MathFinLib/Markets/Microstructure/`;
blueprint node `thm:kyle-sequential`.

The model has `N` auctions, a value `V ~ N(p₀, σ_v²)` and independent noise orders
`U n ~ N(0, σ_u² Δt n)` with any `Δt n > 0`. The insider's order in an auction is a square-integrable
function of the value and the past prices. In an equilibrium it maximises at every auction the
conditional expected profit still to come, and every price is the conditional expectation of the
value given the order flow so far.

Proved, for pricing rules that are affine in the current order flow with a constant slope and Borel
in the past order flow, which includes the linear rules:

- Kyle's difference equations, with their boundary and second-order conditions, have exactly one
  solution (`KyleCoefficients.existsUnique_isSolution`).
- An equilibrium exists, and in every equilibrium the orders, the price moves, the conditional
  variances of the value and the conditional expected profits are those of the solution, almost
  surely (`kyleSequentialEquilibrium`).
- These conditions characterise the equilibria (`isKyleSequentialEquilibrium_iff`). The pricing rule
  is Kyle's linear rule at Lebesgue-almost every order flow (`isKyleSequentialEquilibrium_iff_ae_eq`),
  and at every order flow if it is linear (`isKyleSequentialEquilibrium_linear_iff`).
- Against efficient prices, a strategy that maximises the expected profit once, before the first
  auction, is optimal at every auction (`isKyleSequentialEquilibrium_iff_isMax`).
- In equilibrium the prices are a martingale in the market maker's filtration
  (`IsKyleSequentialEquilibrium.martingale_price`), so the model's measure is a pricing measure of the
  discrete market whose asset is the auction price (`IsKyleSequentialEquilibrium.isPricingMeasure`).

For one auction the rule is `p₀ + σ_v/(2σ_u)` times the order flow, at every order flow
(`isKyleSequentialEquilibrium_one_iff`), and the sequential equilibria are, almost surely, those of the
one-period definition (`isKyleSequentialEquilibrium_one_iff_exists`). The last statement uses
`kyleEquilibrium_iff` and does not reprove it: that theorem has optimality at every value and
uniqueness among all Borel rules.

The worked example `ThreeAuctionInsider.lean` computes the orders, the informed share of the order
flow and the price impact in three auctions.

The text of Kyle's paper was not available to us; the equations were compared with Çetin and Larsen
(arXiv 2307.09392), Theorem 2.1. They have equal lengths, an equivalent pair of equations for `λ` and
`Σ`, the condition `λ_n α_n < 1`, no equation for `δ`, and an insider who sees the past noise orders.

Not proved: uniqueness for rules that are not affine in the current order flow, the limit of many
auctions and the continuous-time model, other laws, and several insiders.

### Barrier claims in the Black–Scholes market (2026-12-23)

Three `full` entries in benchmarks/exotic_options.json: `mf-binary-barrier-price`,
`mf-partial-time-barrier-price` and `mf-barrier-image-formula`. New modules
`Contracts/Instruments/ContinuousBarrier.lean` (the claims) and
`Models/BlackScholes/BarrierClaimPrice.lean`; the joint law is in `RunningMinimumDrift.lean`.

Proved, for a barrier `H` at or beyond the spot, below or above it, and a constant dividend yield, in
the Black–Scholes market driven by a Brownian motion all of whose paths are continuous, under every
pricing measure up to a horizon at or after the maturity:
- the binary barrier options of Rubinstein and Reiner, down or up, in or out, call or put, on the
  payoff `S_T ^ n`, are worth the entries of the table
  (`price_exDividend_binaryBarrier_of_isPricingMeasure`), and the calls and puts with the same barrier
  are two entries each (`price_exDividend_barrierOption_of_isPricingMeasure`);
- the call that is knocked out by a barrier watched on `[0, t₁]`, `0 < t₁ ≤ T`, is worth the Heynen–Kat
  formula `ptCA` (`price_exDividend_partialBarrierCall_of_isPricingMeasure`), and the put with that
  window and the knock-ins have closed forms too
  (`price_exDividend_barrierOption_knockOut_of_isPricingMeasure`, `…_knockIn_…`);
- if the spot is at or beyond the barrier, any knock-out is worth `0` and any knock-in is the terminal
  claim (`price_exDividend_barrierClaim_of_beyond`).

As a discounted expectation on the asset with a constant carry, a knock-out on any payoff `g (S_T)`
integrable from the spots `S` and `H²/S` has the image formula (`value_onAsset_knockOut_eq_image`),
and the knock-in follows by parity.

All of it comes from one identity of measures, the joint law of a drifted Brownian motion at `t₁` and
`T` on the event that it has reached a level by `t₁` (`map_restrict_exists_drift_le`). No density is
computed. The reflection argument that `ContinuousBarrierPrice.lean` had for the down-and-in call is
gone, and its results are the case `t₁ = T`, now for `H ≤ S` instead of `H < S`.

The table and `ptCA` are the library's transcriptions. They needed no correction, but they were not
compared with the printed papers. Each entry of the table holds for its order of strike and barrier.
If the spot starts beyond the barrier, the table does not apply.

Not proved: windows that begin after the start of the life, rebates, and options that pay when the
barrier is hit.

The [worked example](../MathFinLibExamples/Applications/BarrierAtStrike.lean) prices a knock-out call
with the barrier at the strike and a dividend yield equal to the rate, and what a shorter window adds.

### Optimal dividends of several insurers (2026-12-23)

Two `full` entries in benchmarks/actuarial.json, `mf-optimal-dividend-problem` and
`mf-dividend-boundary-waiting`. Modules `Insurance/OptimalDividends/` (`Model`, `FirstClaim`,
`HoldingGain`, `WaitingBoundary`, `ExponentialClaims`) and `Probability/Laws/ExponentialClock`. Part of
MF-OP-013, which stays open.

- **The problem.** `DividendModel` has any finite number of insurers, premiums, weights, a discount
  rate, a claim rate and any claim law on the orthant. The optimal value is the supremum over the
  admissible strategies of the expected discounted weighted dividends until ruin. It is the same along
  the claims of any Poisson process of the given rate (`DividendModel.value_eq_iSup_lintegral`), and it
  is at most the initial surplus plus all discounted premiums, weighted. It is also the least upper
  bound of the values of contracts that pay, at a fixed date, the dividends up to that date with
  interest (`DividendModel.value_eq_iSup_account`). These values are with the law of the claims; the
  model has no traded asset.
- **The first claim.** A strategy is worth at most its payments before the first claim plus the optimal
  value of the surplus left by that claim (`Strategy.value_le_total`).
- **Waiting on the free boundary.** For two insurers with a fixed claim for the first there is a piece
  of the free boundary of the second at which every optimal strategy pays nothing before a positive time
  and the first claim (`IsWaitingArc.isWaitingBoundaryPoint`). It exists if `IsThreshold` holds and the
  gain at the level `m` is concave, with a positive largest value at some `y > 0`, and is continuously
  differentiable and strictly smaller just below `y` (`exists_isWaitingArc`).
  For exponential claims of the second insurer the conditions are explicit, and `twoInsurers` is one
  model with numbers. On its piece no optimal strategy pays a lump at once or stays in the closed
  payment regions (`twoInsurers_not_lump_not_slide`). So "at each point of the free boundary an optimal
  strategy pays a lump or keeps the surplus on the boundary" is false. The value near the piece is
  known (`IsWaitingArc.value_eq_arcGain`).

The definitions follow Azcue and Muler (arXiv 1804.02547, Section 2). The penalty at ruin and the
switch to another business are left out. The payment and waiting regions are defined by the optimal
controls, where the paper reads them off the HJB equation; no relation between the two is proved. Not
proved: the HJB variational inequality, the regularity of
the value, the existence of an optimal strategy in general, and the form of the control at the other
points of the boundary. The conjecture of Azcue and Muler (Section 6) is about the boundaries in
their two examples, where a claim hits one insurer and the insurers may merge; it is not decided. Azcue,
Muler and Palmowski (arXiv 1603.07019, Section 6) describe a control of this kind from numerical results.

### The right tail of absorbed SABR (2026-12-23)

One `full` entry in benchmarks/volatility_smile.json, `mf-sabr-absorbed-right-tail`, which solves
MF-OP-015. Modules `Models/StochVol/SABR/` (`FibreRate`, `Generator`, `UpperBound`, `Subsolution`,
`LowerBound`, `RightTail`) and `Probability/Brownian/Ito/Filtered/` (`ItoJet`, `ExitDynkin`).

Proved, for `0 < β < 1`, `-1 < ρ ≤ 0`, `ν, α, f₀, T > 0` and Brownian motions with continuous paths:
every SABR process absorbed at zero satisfies
`-log P(F_T ≥ f₀eᵏ) = c₋k² + c_{3/2}k^{3/2} + o(k^{3/2})` with `c₋ = (1-β)²/(2ν²T(1-ρ²))` and
`c_{3/2} = √(2β)(1-β)|ρ|/(ν(1-ρ²)√T)` (`sabr_right_tail_ge`), and the same for `P(F_T > f₀eᵏ)`
(`sabr_right_tail`). The error is `O(k^{4/3})` (`sabr_right_tail_isBigO`). For `ρ = 0` the second
coefficient is zero.

For `ρ < 0` the expansion with its constant is Conjecture 8.1 of Cao and Huang (arXiv 2610.04209).
The reduction is also theirs. In their Section 8.1 the reduction of the generator to the ratio of
the coordinate to the volatility is exact, and so is the Gaussian law of the logarithmic radius
given the path of the ratio; the localization in a tube of width `λ^(-5/8)` and the inversion to a
tail are formal. The first public written account of a proof is Zhouding Liu's: Theorem 1.1 of
[*The second term in the right tail of absorbed SABR*](https://github.com/ffxrqyzby954-create/Absorbed-SABR-Right-Tail/blob/ad7f69ca31f19b5b78493f81362445575390a37e/SABR.pdf)
(preprint dated 19 December 2026, posted on 18 December UTC) has the expansion for `-1 < ρ < 0` with
the sharper error `O(k^{5/4})`. We compared its statement with ours and did not check its proof. The
proof in Lean, by axknxla ([#910](https://github.com/formal-applied-math/mathfinlib/pull/910)), came
later, was found without knowledge of the preprint and is a different one. A power of the radius
times `e^(-ct)` is a supersolution, which bounds the tail from above for every order `l ≥
2b/(1-ρ²)`, `b = β/(2(1-β))`. A subsolution in a moving tube, used up to the exit from a set with
compact closure, bounds it from below. Both use a comparison theorem for any diffusion in an open
set, up to the exit from it (`IsSolutionIn.lintegral_le`, `IsSolutionIn.le_mul_measureReal`).

Not proved: an error smaller than `O(k^{4/3})`, any term after `k^{3/2}`, the case `ρ > 0`, an
expansion of the implied volatility, that the forward is a martingale, and that solutions on different
spaces have the same law.

The [worked example](../MathFinLibExamples/Applications/FarStrikeDigital.lean) takes the leading
term alone as a proxy for a far digital call, with `ρ < 0`. For each `c` the proxy exceeds the model
price by more than the factor `e^(ck)` once `k` is large enough.

### The SABR model absorbed at zero (2026-12-23)

One `full` entry in benchmarks/volatility_smile.json, `mf-sabr-absorbed-exists-unique`. Modules
`Models/StochVol/SABR/` (`Model`, `WellPosedness`), `Probability/Brownian/SDE/` (`VolterraPath`,
`AbsorbedPath`) and `Probability/Brownian/Ito/Filtered/` (`LocalItoLinear`, `ItoUntilExit`,
`BrownianFamilySpace`).

The library had formulas for the SABR smile and no SABR process. `SABR.IsAbsorbedSABR` says that a
process solves the SDE until its first zero and stays there, on any filtered space with two
independent Brownian motions. No integrability and no property of the law is part of the definition.

Proved, for `0 ≤ β < 1`, `|ρ| ≤ 1`, `f₀ > 0`, every `ν` and `α`, and Brownian motions with
continuous paths:

- Existence when the filtration contains the null sets at time zero, and after they are added
  (`exists_isAbsorbedSABR`, `exists_isAbsorbedSABR_nullAugmentation`). The coordinate
  `F^(1-β)/(1-β)` has a noise that does not depend on it, so the equation is solved on each path.
- Pathwise uniqueness (`IsAbsorbedSABR.ae_eq`).
- Some probability space carries the process (`exists_space_isAbsorbedSABR`).
- In a market with numéraire `1` whose asset at `T` is the forward, a digital call with strike `K` has
  the price `P(F_T > K)` (`price_digitalCall_eq`). That the law is a pricing measure is not claimed.

General results used on the way: the local Itô integral is linear in the integrand and in a
correlated driver (`localItoMod_linearCombination`, `localItoMod_correlated`), Itô's formula for a
scalar process up to its exit from a half-line (`ito_until`), and a space with a Brownian family for
every index type (`exists_isBrownianFamily`).

Not proved: that the forward is a martingale, that solutions on different spaces have the same law,
and existence on every filtration without the null sets. The tail of the law is in the section
above. Hagan's formula is not derived from the process.

### The duality `l(L^∞) = E'` in the robust binomial model (2026-12-23)

Two `full` entries in benchmarks/no_arbitrage.json, `mf-robust-binomial-duality` and
`mf-nondominated-linfty-duality`, and one in benchmarks/stochastic_foundations.json,
`mf-universally-measurable-section`. Modules `Models/Binomial/RobustDuality`,
`Probability/Laws/NondominatedDuality`, `Probability/Analysis/UniversallyMeasurable` and
`Probability/Analysis/UniversalCompletion`. The first solves MF-OP-014.

A set of laws without a dominating law has no `L¹`. Its replacement `E` is the space of the signed
measures dominated by one of the laws, and the question is whether every bounded linear functional
on `E` is the expectation of a bounded payoff. Cuchiero, Klein, Köstenberger and Schmidt (2026,
Remark 4.8) ask it for the binomial model of Blanchard and Carassus with more than one step, where
the up move, the down move and the probability are known only up to intervals.

Proved for every horizon, when the outcomes of each step form a standard Borel space
(`RobustBinomialModel.hasLInftyDuality_tfae`,
`RobustBinomialModel.hasLInftyDuality_iff_of_le_universalCompletion`):

- The duality holds on some extension of the Borel σ-algebra if and only if it holds on the
  completion for the laws, if and only if each factor that the box allows at a reachable history is
  taken at countably many outcomes only. Injective factor maps are such a case.
- On the Borel σ-algebra, and on every extension inside the universal completion, it holds if and
  only if in addition the box leaves one up move and one down move at every reachable history.

Each follows from a theorem about any set of finite measures that give full mass to the charged
points, on a space with measurable singletons. The duality holds on some extension exactly when every
law is purely atomic (`MathFinLib.hasLInftyDuality_tfae`). On a standard Borel space it holds inside
the universal completion exactly when countably many points are charged
(`hasLInftyDuality_iff_countable`). If it holds, the representing function of
`μ ↦ μ(Ω) - ∑ μ{ω}` vanishes at every charged point, so every law is a sum of point masses. The same
equivalence holds on any single extension in which every set of charged points is measurable
(`hasLInftyDuality_iff_isPurelyAtomic`).

Cuchiero et al., Klein and Köstenberger, and Liebrich, Maggis and Svindland take the factor maps
bijective. In that setting the answer is yes on the completion and no on the Borel σ-algebra, unless
the box leaves one up move and one down move. Both halves are the maintainer's argument on issue
#550 (9 December 2026); in the terms of Klein and Köstenberger, the first is their Theorem 4 for the
localization by point masses (Example 30). New here are the exact condition on the box, the converse
(the duality on some extension forces countable levels), and with it the failure on every extension
for maps that are not injective, which Blanchard and Carassus allow.

The classical binomial law, i.i.d. coin flips with fixed moves inside the box, is one of the laws
(`RobustBinomialModel.map_coinHistory_mem_laws`).

The kernels of the model are only universally measurable, as in the source. A kernel that charges a
given history needs a universally measurable right inverse of the factor map, so the Jankov–von
Neumann section theorem is proved (`exists_universallyMeasurable_section`), on top of the analytic
sets of the BrownianMotion package.

Not proved: that `l` is isometric with weak-* dense range, the σ-convex hull of the one-step priors,
and any consequence for asymptotic arbitrage. The Hahn extension that Klein and Köstenberger use for
one step is not defined; on paper it contains every set of reachable histories, so
`RobustBinomialModel.hasLInftyDuality_iff_of_measurableSet_subset` applies to it. `L^∞` is not a
quotient space here: the representing function is bounded everywhere.

The [worked example](../MathFinLibExamples/Applications/UnmodelledSignal.lean) adds to each step a
signal on which the model takes no view. On the completion for the laws the duality holds if and only
if the signal takes countably many values: a rating keeps it, another price destroys it. With Borel
payoffs only it fails for every signal at every horizon `T ≥ 1`, because the box of the example
leaves more than one up move.

### Kellerer's theorem on ℝᵈ for the raw filtration (2026-12-23)

Three `full` entries in benchmarks/stochastic_foundations.json: `mf-kellerer-raw-filtration`,
`mf-strassen-martingale-kernel` and `mf-brownian-markov-martingale`. Modules
`MathFinLib/Probability/Martingales/Kellerer/`, `Martingales/MarkovMartingale` and `Laws/Strassen`.
The first solves MF-OP-011.

Proved (`IsPeacock.exists_isMarkovMartingale`): laws on a finite-dimensional space, indexed by
`[0, 1]`, weakly continuous and increasing in convex order, are the marginals of a martingale that
is Markov for the filtration it generates. The theorem is Zhouding Liu's (2026, Theorem 1.1), and
the Lean proof is axknxla's. It answers a
question of Pammer, Robinson and Schachermayer, whose counterexamples concern the completed
right-continuous filtration. `lake comparator` checks the proof against a statement written with
Mathlib's objects only (`Catedra/MF_OP_011/`).

The proof follows Liu's outline. The martingale laws with the given marginals are compact for the
convergence of finite-dimensional distributions, nonempty, and stable under pasting: at a date `r`,
the past of one law and the future of another are joined conditionally independently given the value
at `r`. A minimal compact stable set contains a law whose present forecasts countably many payoffs
as well as its past does, which is the Markov property. Nonemptiness uses Strassen's theorem
(`ConvexOrder.exists_martingaleKernel`), proved here in every finite dimension with M. Riesz's
extension theorem and no topology on the space of laws. For it `ConvexOrder` is now stated on any
real vector space; its former statement is the case of `ℝ`. The converse of Strassen's theorem, and
the converse of Kellerer's (the marginals of a martingale increase in convex order), are Jensen's
inequality (`convexOrder_iff_exists_martingaleKernel`, `isPeacock_of_martingale`).

`IsMarkovMartingale` takes the filtration as an argument. `isMarkovProcess_of_indep_sub` gives the
Markov property to every adapted process with increments independent of the past, so Brownian motion
is a Markov martingale for every filtration that makes it a filtered pre-Brownian motion.

Not proved: Liu's theorem for a general totally ordered time set and for marginals that are not
weakly continuous, his criterion for càdlàg paths, and any uniqueness, generator or strong Markov
property of the martingale. The counterexamples of Pammer, Robinson and Schachermayer for the usual
conditions are not formalized.

The [worked example](../MathFinLibExamples/Applications/BasketSurface.lean) takes one joint one-year
law for several assets, quotes the earlier maturities by shrinking the displacement from the initial
prices, and obtains one Markov martingale that reproduces every joint marginal and prices every
basket call from the one-year basket calls.

### The FX forward and the drift in a market (2026-12-22)

One `full` entry, `mf-fx-forward-market` (`benchmarks/no_arbitrage.json`), with
`MathFinLib/Models/Forwards/FxForwardMarket.lean` (Bagaria, *Notes on Fixed Income Derivative
Pricing*, ch. 17, Calculation 17.1, eqs. (17.1)–(17.3); Hull, *Options, Futures, and Other
Derivatives*, ch. 5, eq. 5.9; Bossens–Rayée–Skantzos–Deelstra, *Vanna-Volga methods applied to
FX derivatives*, arXiv:0904.1074, §5.1, eq. (35)).

`Market.price_forward_eq_zero_iff` (`MathFinLib/Pricing/Market.lean`) holds in any market whose
deflator and deflated asset are integrable and whose zero-coupon bond has a nonzero price: the
forward on an asset is worth zero exactly when the forward price is the price of the delivered
asset divided by the price of the zero-coupon bond. For an exchange rate the delivered asset is one
unit of foreign currency. Its price today is `X₀·P_f`, the foreign bond converted at spot, so the
ratio is `X₀·P_f/P_d`. `market_covered_interest_parity` is the case of a finite state space with the
two bond prices written as `e^{−r_d T}` and `e^{−r_f T}`. The same identification for the inflation
index is `jyForwardIndex_lognormal_eq_curves` (`Models/Rates/JarrowYildirim.lean`).

`market_fx_drift_eq_rate_differential` takes a domestic money-market numéraire, a lognormal spot
under the law `Q` used for pricing, and the price `X₀·e^{−r_f t}` of the claim delivering the
spot. The lognormal drift is then `r_d − r_f`, which `uncovered_interest_parity` assumes, and the
expected spot is `fxForward`. Lognormality is a hypothesis, and no stochastic differential equation
is stated: the drift is the parameter `μ` of the law of the spot at one date.

### One theorem per idea: hedged risk, law invariance, numéraires, swaptions (2026-12-22)

Seventeen entries, all `full`, from the pass that joined separate parts of the library.

- **Risk after hedging, finite state space.** `mf-risk-hedged-coherent-duality`,
  `mf-risk-hedged-expected-shortfall-good-deal` and `mf-risk-upper-price-coherent`: the least
  coherent risk over a linear space of zero-cost gains is the largest expected loss over the common
  pricing and representing vectors, and superhedging is the worst-case instance. The maximum is
  attained; attainment of the best hedge is not claimed. No portfolio constraints.
- **Law-invariant risk.** `mf-law-invariant-gaussian-portfolio` is the Gaussian case only, not the
  elliptical theorem. `mf-comonotone-worst-case-expected-shortfall` covers two margins and expected
  shortfall, not value-at-risk.
- **Equilibrium.** `mf-capm-from-market-clearing` and `mf-mean-variance-equilibrium-exists-unique`:
  one period, common beliefs, mean–variance preferences taken as given.
- **Ruin.** `mf-lundberg-bound-at-nonpositive-entropic-risk`: a discrete random walk; the existence
  of the adjustment coefficient is not claimed. `mf-exponential-ruin-bound`: the exponent and the
  supermartingale property are hypotheses.
- **Numéraires.** `mf-numeraire-invariance-market`, `mf-numeraire-invariance-schedule-price` and
  `mf-forward-measure-prices-market`: fixed payment dates up to the horizon, deterministic initial
  values. The bond's martingale property is a hypothesis.
  `mf-self-financing-numeraire-invariance` is about holdings, for finitely many Itô prices of a
  finite Brownian family. It asks for the integrability of the gain of the whole portfolio.
  `IsSelfFinancing`, which asks for each gain separately, does not depend on the unit in the
  Black–Scholes market with `σ ≠ 0`; in general it needs a condition on the bank holdings.
- **Swaptions.** `mf-jamshidian-swaption-one-factor` assumes the one-factor form, the critical rate
  and integrability. `mf-jamshidian-swaption-hull-white` proves all three for `Kδ ≥ 0`. Receiver
  swaptions are not covered.
- **Jumps.** `mf-merton-price-jump-diffusion-market` is one pricing measure of an incomplete one-date
  market. `mf-variance-swap-strip-jump-diffusion` compares the strip with the variance of the
  terminal log-return, not with realized variance along a path.
- **Brownian motion.** `gir-novikov-filtered-brownian` has the drift frozen after the horizon and
  claims no path continuity. `sc-levy-unit-integrand-brownian` assumes every path of `B` continuous.

### The Wiener API's hypothesis diet: defined numéraire initial value, CLM stopped kernel, measurable-path bundle (2026-12-15)

One updated `full` entry in `benchmarks/interest_rates.json` (statements moved to the new
API, content unchanged) and one new `full` entry in `benchmarks/brownian_motion.json`;
one more result, `full`. A hypothesis-diet refactor of
`MathFinLib/Pricing/WienerIntegralNumeraireDrift.lean` plus one new module, from the
maintainer's asks in issue #731:

- **`wienerNumeraireB0`** (`MathFinLib/Pricing/WienerIntegralNumeraireDrift.lean`): the
  second numéraire's initial value defined by the data,
  `B₀ = A₀·exp(m_B − m_A)·exp(‖h‖²/2)` with `h` the log-ratio kernel — the value the
  normalization `E[B_T/A_T] = B₀/A₀` forces (`integral_wienerNumeraireB0` states the
  equation; `wienerNumeraireB0_pos` its positivity). The drift-rule theorems
  (`numeraireMeasure_wienerExp_eq_withDensity`, `numeraireMeasure_wiener_isBrownianOn`,
  `hasLaw_numeraireMeasure_wienerIntegralLp`, `integral_numeraireMeasure_wienerIntegralLp`)
  drop both the free `B₀` and the `hnorm` hypothesis and read the numéraire measure at the
  defined value. The satisfiability lemma `exists_numeraireMeasure_wienerIntegralLp_hnorm`
  is removed: it existed only to excuse the dropped hypothesis, and the unconditional
  equation replaces it. The consumer `realRate_hasLaw_realMeasure`
  (`Models/Rates/JarrowYildirimDynamics`) compiles unchanged (the forward-measure
  theorem's signature is untouched).
- **`stoppedKernel` as a continuous linear map**: `stoppedKernel u T` is now the
  library's `WienerCut.kernelCut` at the stopping time — a continuous linear contraction
  (operator norm at most one) on `L²((0, T])` multiplying by the indicator
  of `(0, u]` (`stoppedKernel_coeFn`). Its
  relation to the library's restriction CLM:
  `inner_stoppedKernel_eq_inner_kernelRestrict` — stopping the kernel at `u` and pairing
  on `(0, T]` is restricting both kernels to `(0, u]` and pairing there
  (`⟪stoppedKernel u T f, g⟫ = ⟪kernelRestrict htu f, kernelRestrict htu g⟫`).
  `stoppedKernel_self` keeps its application form, so the Jarrow–Yildirim real-rate law
  needs no edit.
- **`IsMeasurablePathPreBrownian`** (new module
  `MathFinLib/Probability/Brownian/Wiener/WienerMeasurablePath.lean`): the repeated pair
  `IsPreBrownianReal B μ` + `∀ t, Measurable (B t)` of the Wiener API as one Prop-class
  extending Mathlib's `IsPreBrownianReal`. `IsFilteredPreBrownian.toIsMeasurablePathPreBrownian`
  converts from the filtered bundle (strong adaptedness is strong measurability);
  `IsMeasurablePathPreBrownian.isFilteredPreBrownian_natural` gives the filtered bundle
  on the natural filtration of the measurable paths. The Girsanov-step theorem
  `numeraireMeasure_wiener_isBrownianOn` takes the bundle; the rest of the stack keeps
  the pair (restating every Girsanov/Ito entry point on the bundle is future work, out
  of this run's scope). Path continuity is not stated: `IsBrownianReal`'s a.e. path
  continuity does not give path measurability.

Not proved here: path continuity of the drift-corrected process, the general Itô-process
form, and the migration of the remaining Girsanov-stack entry points onto the bundle.

### Attainable correlations: the correlation triple, Kendall's tau, and the lognormal bounds (2026-12-09)

One `full` entry, `mf-rank-correlation-attainable` (`benchmarks/quantitative_risk_management.json`), four modules:
`MathFinLib/Probability/Dependence/CorrelationTriple.lean` (the matrix statement, with the
returns application beside the portfolio machinery in
`MathFinLib/Choice/Portfolio/CorrelationTriple.lean`),
`MathFinLib/Probability/Dependence/KendallTau.lean` and
`MathFinLib/Probability/Dependence/LognormalCorrelation.lean` (Bagaria ch. 18, Thm 18.2, eqs.
18.3 and 18.4, Calculation 18.7; Embrechts-McNeil-Straumann (2002), sections 4.1, 5
(Example 5) and 6.1; Nelsen,
An Introduction to Copulas, section 5.1). The corpus counts go 1173 to 1174.

The correlation triple (`correlationTriple`): the 3x3 matrix with unit diagonal and
off-diagonal entries r12, r13, r23 has a nonnegative quadratic form on every weight vector -
the Markowitz variance reading (`dotProduct_mulVec_correlationTriple_iff`) - exactly when the
determinant condition 1 - r12^2 - r13^2 - r23^2 + 2 r12 r13 r23 >= 0 holds, once |r13| <= 1
and |r23| <= 1 (`posSemidef_correlationTriple_iff`; the determinant itself is that expression,
`det_correlationTriple`). Positive semidefiniteness forces all three pairwise ranges itself
(`abs_le_of_posSemidef_correlationTriple`), and the determinant condition alone does not make
the quadratic form nonnegative - the triple (2, 2, 2) satisfies it with weight (1, -1, 0)
giving -2 (`exists_det_condition_not_posSemidef`). And the constraint binds real returns:
three square-integrable returns whose covariance matrix is the correlation triple (the
variances are then one) always satisfy the determinant condition
(`det_condition_of_covariance_eq_correlationTriple`, through the library's
`posSemidef_covariance`). The equicorrelated case was already
`posSemidef_equicorrelationMatrix_iff`; this is the general three-asset criterion,
Bagaria's Calculation 18.7.

Kendall's tau (`kendallTau`): 4 integral C dC - 1 as a functional of the copula measure. The
range [-1, 1] for every copula (`neg_one_le_kendallTau`, `IsCopula.kendallTau_le_one`), the
values 1, -1 and 0 at the comonotone, countermonotone and independence copulas
(`kendallTau_comonotoneCopula`, `kendallTau_countermonotoneCopula`,
`kendallTau_independenceCopula`), and linearity on the Farlie-Gumbel-Morgenstern family with
value 2*theta/9 for |theta| <= 1 (`kendallTau_fgmCopula`), so the family reaches only |tau| <= 2/9. Spearman's
rho for the same family was already in `CopulaFamilies.lean`; this is the tau companion.

Attainable lognormal correlations (`LognormalCorrelation.lean`): for X = exp(s1 Z1) and
Y = exp(s2 Z2) with Z1, Z2 standard normal and s1, s2 positive,
under any coupling of (Z1, Z2) the covariance of
the exponential pair lies between the anti-diagonal (countermonotone) value
exp((s1 - s2)^2/2) - exp((s1^2 + s2^2)/2) and the diagonal (comonotone) value
exp((s1 + s2)^2/2) - exp((s1^2 + s2^2)/2) (`dualCoupling_le_cov_exp_pair`,
`cov_exp_pair_le_diagCoupling`). The proof computes the two extreme couplings' joint
distribution functions exactly as the Frechet-Hoeffding bounds - min(Phi(c), Phi(d)) for the
diagonal and max(Phi(c) + Phi(d) - 1, 0) for the anti-diagonal, through the atomlessness of
the standard normal and `Phi_neg` - and applies the covariance monotonicity in the joint
distribution function (`covariance_le_covariance_of_cdf_le`) to the log-transformed quadrants.
Dividing by the positive standard deviations gives the correlation bounds of eq. 18.3
(`corr_exp_stdNormalPair_bounds`, positive volatilities). Under the Gaussian coupling with
r^2 <= 1 and nonzero s1 and s2, the covariance is exp((s1^2 + s2^2 + 2 r s1 s2)/2) - exp((s1^2 + s2^2)/2)
(`cov_exp_pair_bivariateNormalLaw`, through `map_linear_bivariateNormalLaw`) and the Pearson
correlation is (exp(r s1 s2) - 1)/sqrt((exp(s1^2) - 1)(exp(s2^2) - 1))
(`corr_lognormal_gaussianCoupling`, eq. 18.4), which can differ from r.
At r = 0 the formula gives zero.

Not proved: the identification of the two extreme couplings' copulas with the comonotone and
countermonotone copulas (their joint distribution functions are computed directly instead);
the invariance of Kendall's tau under strictly increasing transformations of the margins; the
inversion of eq. 18.4 in the benchmark. For that last step a positive logarithm argument
is insufficient. The recovered parameter must also lie in [-1, 1] (Bagaria, §18.2).

The worked [dependence calibration example](../MathFinLibExamples/Applications/DependenceCalibration.lean)
proves the Gaussian inverse for positive volatilities, including its logarithm domain, parameter
range, and uniqueness. At volatility `√(log 2)`, Gaussian pairs realize the Pearson quotes `0`
and `3/4` separately. Three square-integrable returns with positive variances cannot have the
joint quote triple `(0, 3/4, 3/4)` under a common probability law.

### The discrete-dividend process layer (2026-12-20)

One `full` entry in `benchmarks/black_scholes.json`, `mf-dividend-process-layer`, module
`MathFinLib/Models/BlackScholes/DividendProcess.lean`. No blueprint node (no upstream issue; the
entry lands through what its proof cites: the parity theorem composes the library parity
`value_europeanCall_sub_put_of_integral` — blueprint tag `thm:put-call-parity` — with the
dividend strike maps and the Girsanov pricing measure of `thm:bs-call`).

Proved, over the affine schedule paying cash `α i` and proportional `β i` at each known
ex-date (the price drops from `S` to `S · (1 − β i) − α i`, White 2012 eq. (18)):
the recursion and its carried-value closed form
(`affineDrop`, `affineDrop_carry_eq`); the retention product
`retentionProd β i = ∏_{j < i} (1 − β j)` with positivity under `β j < 1`; the reinvestment
growth factor at the flat rate, `R = e^{rΔ} ∏_{j < n} (1 − β j)` (`dividendGrowthFactor`,
White eq. (24)); the affine-dividend forward from no arbitrage — at the state prices of
`forward_price_from_no_arbitrage` with the stock constraint
`statePricePricing s q S / retentionProd β n + ∑ αᵢ e^{−r τᵢ} / retentionProd β (i+1) = S₀`
(the post-drop carried value plus the discounted cash equals the spot), the fair forward is
`F = e^{rT} retentionProd β n (S₀ − ∑ αᵢ e^{−r τᵢ} / retentionProd β (i+1))`
(`forward_price_affineDividends`, White eq. (26); the ex-date discount uses the retention
factor up to and including the ex-date), and the same constraint rearranged is the stock
floor `S₀ ≥ ∑ αᵢ e^{−r τᵢ} / retentionProd β (i+1)` (`stockFloor_affineDividends`,
White eq. (27)), with the pure-cash specialisation `S₀ ≥ ∑ αᵢ e^{−r τᵢ}`
(`stockFloor_cashDividends`). On the option level, with `C` the terminal deduction whose
discounted value is the schedule's price: the put-side strike map
(`cumDividendPut`, equivalent to the plain put at `K + C`; `price_cumDividendPut`,
`price_cumDividendPut_eq_bsShiftedStrike`); the schedule's price in the Black–Scholes
market (`price_fixedFlows_blackScholes`); put-call parity with discrete dividends
`c + D + K e^{−rT} = p + S₀` (`price_cumDividendParity`, Hull ch. 11 eq. (11.10)); the lower
bounds `c ≥ max (S₀ − D − K e^{−rT}, 0)` and `p ≥ max (D + K e^{−rT} − S₀, 0)`
(`price_cumDividendCall_ge`, `price_cumDividendPut_ge`, Hull eqs. (11.8), (11.9)); the
proportional model, the European call's price equals the continuous-yield formula with
`e^{−qT} = ∏_{i < n} (1 − β i)` (`price_proportionalDivCall_eq_bsDiv`, by the canonical
continuous-yield value); and the ex-date
implied-volatility jump — values are continuous across the ex-date (the escrowed map),
while the escrowed spot is strictly below the pre-ex-date spot, so the implied volatility
solving the post-ex-date price is strictly larger, and unique
(`escrowedCallValue_exDate_eq`, `impliedVol_exDate_gt`).

Not proved: no American option under the piecewise-lognormal discrete-dividend model, no
reinvested-holdings portfolio price (the ladder is an identity on share counts and carried
cash, the growth factor its multiplicative form), and no variance-swap replication — White's
eqs. (18) to (28) enter only as the affine recursion, the growth factor and the forward the
entry states. Repo/borrow rate stays a reparametrisation of the carry slot in
`bsDivCallFormula`, as the ledger's G-E12 row reads it.

### Gocsei-Sahel spot/strike proxy for one discrete dividend (2026-12-19)

Corpus `mf-gocsei-sahel-proxy`: `MathFinLib/Models/BlackScholes/SpotStrikeProxy.lean`. The
first-order content of the Gocsei–Sahel spot/strike adjustment (arXiv:1008.3880,
§§2–3.2 and Proposition A.1): `gsDividendSensitivity` proves the
Gaussian continuation formula’s derivative in the dividend at zero is `-e^{-rt} Phi(d_1 - sigma t/sqrt T)`
via the smoothed delta `integral_Phi_bsd1_mul_exp_gaussianReal` (built on
`integral_Phi_smul_add_gaussianReal`, the smoothing of the normal distribution function
over a Gaussian); `gsProxyCoef_solve`/`gsProxyCoef_unique` prove the paper's closed-form
coefficients solve the 2x2 system (delta-matching + the dividend-adjusted parity
constraint of `gsProxyCoef_parity`) uniquely; `marketPrice_gsProxy` prices the call
contract at the adjusted spot and strike in the Black-Scholes market (the bridge through
`price_europeanCall_eq_bsCallFormula`) with dividend-derivative
`Phi(d_1) a - e^{-rT} Phi(d_2) b`, and `spotStrikeProxy_firstOrder` instantiates it at the
closed-form coefficients, so the proxy's first-order dividend-sensitivity is the exact
one; `shiftedLognormal_moments` gives the three moments of the paper's moment-matching
proxy. Corpus count in `benchmarks/black_scholes.json`: 140 to 141. Not proved: the
piecewise-lognormal price function and its liquidator truncation (the sensitivity is
proved on the formula-level smoothing object); second-order coefficients and
sensitivities of order two or more; the multi-dividend recursion composition; the
Bos-Vandermark and Bos-Gairat-Shepeleva proxies; the three-moment calibration of
`(lam, M, sigma')` in closed form (the moments are computed in the forward direction).

### Stochastic DCF and the finite-horizon FTAP (2026-12-14)

The DCF modules formalize discrete-time valuation before financing and firm income taxes.
For deterministic gross rates, `DCF.discountedGains` defines the level `G_t` as discounted
ex-payment value `V_t/B_t` plus the sum of `CF_s/B_s` over `0 ≤ s ≤ t`. A zero initial
payment gives the convention starting at date one. The gain from holding one share across
a date is `G_{t+1} − G_t`. Under an equivalent probability measure and the stated adaptedness
and integrability assumptions, `DCF.isEMM_discountedGains_iff` identifies the gains
martingale condition with the one-period risk-neutral DCF equation. For bounded adapted
cash flows and values, `DCF.noArbitrage_discountedGains_iff_exists_riskNeutral` applies the
library's Dalang–Morton–Willinger FTAP to obtain the equivalence with finite-horizon no
arbitrage for the given gains process and bounded predictable strategies. Boundedness gives
integrability under the measure supplied by that theorem. `valuationWithContinuation_of_isEMM`
iterates the recursion through a cutoff and retains the discounted terminal value. The finite
cash-flow-only formula sets the terminal ex-payment value to zero.

The finite recursion retains a terminal continuation value. At infinite horizon,
`riskNeutral_value_unique` gives at most one value process, up to almost-sure equality at
each date, for a fixed measure, cash-flow process and nonzero deflator. Its transversality
condition requires the conditional expected deflated continuation to tend to zero. The
finite-horizon FTAP supplies a measure for the specified horizon. The infinite-horizon
result uses one given measure across all dates. Uniqueness of pricing measures concerns
the second FTAP under its own completeness hypotheses. The DCF counterexample shows why even a constant cost of capital
alone does not eliminate the continuation term.

The corpus locates Theorem 1.1 on p. 35 of the [authors' June 2026
draft](https://wacc.info/pdfs/S-DCF.pdf). Theorem 2.2 (p. 59) has two branches.
Below the cost of capital, the Gordon–Shapiro formula is equivalent to a vanishing
conditional continuation term under P. At or above the cost of capital, the discounted
conditional payment sums diverge to positive infinity on positive current cash flow
and vanish on zero current cash flow. This is a statement about the sums.
Theorem 2.3 (p. 60) has a perpetual termwise version for deterministic time-varying
growth and costs. Both valuation arguments use subjective transversality. The draft's
Assumption 1.4 (p. 42) concerns a different limit under Q. Equivalence of the measures
transfers null sets but does not by itself transfer conditional expectations or discounting.

The Miles–Ezzell entry covers both directions of Theorem 2.13 for finite default-free
debt under deterministic debt ratios, conditional growth, the stated pricing recursions
and nonvanishing conditions. `DCF.milesEzzell_from_unlevered` derives the deterministic
weighted average cost of capital, and `DCF.milesEzzell_from_wacc` gives the inverse adjustment.

### The perpetual American put in closed form (2026-12-13)

One `full` entry in `benchmarks/american_options.json`, `mf-perpetual-american-put`. The perpetual
value `brownianPerpetualPut` is the supremum over all stopping times of the usual Brownian
filtration, finite or not (`τ = ∞` earns nothing), of the expected discounted put payoff
(`perpetualPutValue`); it equals the supremum over horizons of the finite-horizon value
(`perpetualPutValue_eq_iSup`, by dominated convergence at `τ ∧ n`). For positive `K`, `S`, `r`, and `σ` with
`0 ≤ q` it equals `K − S` at or below `S* = K m/(1 + m)` and `(K − S*)(S/S*)^{−m}` above it, with
`m` the positive root of `m² + (h + 1 − k)m − k = 0`, `k = 2r/σ²`, `h = 2q/σ²`
(`brownianPerpetualPut_eq`). The upper bound is the existing stationary cap, which bounds the
finite-horizon value at every horizon (`canonicalPrice_le_stationaryPutCap`); the lower bound
exercises at the first time the price reaches `S*`, capped at the horizon, through optional
sampling of the Wald exponential `e^{−rt}S_t^{−m}` (`firstContactBound_le_canonicalPrice`). Above
`S*` the value is strictly above the payoff (`payoff_lt_brownianPerpetualPut`), so `S*` is the
exercise boundary. The free-boundary conditions hold: smooth pasting `V'(S*) = −1`
(`brownianPerpetualPut_hasDerivAt_boundary`), and above `S*` the value is smooth and solves
`½σ²S²V'' + (r − q)SV' − rV = 0` (`brownianPerpetualPut_contDiffAt`, `brownianPerpetualPut_ode`),
all derived from the closed form. The first time `τ*` the price is at or below `S*` is a
stopping time with `E[e^{−rτ*}(K − S_τ*)⁺; τ* < ∞] = V(S)` (`brownianPerpetualPut_attained`): it is an optimal
exercise time. Without dividends the value is a market price in the limit: the American put
price of the Black–Scholes market at horizon `T`, under the Girsanov pricing measure of that
horizon, tends to `V(S₀)` as `T → ∞` (`tendsto_americanPrice_market_brownianPerpetualPut`); no
single pricing measure on the infinite horizon is constructed. See
[`PerpetualPut.lean`](../MathFinLib/Models/BlackScholes/American/Stopping/Perpetual/PerpetualPut.lean).

### The worst-case value-at-risk of a sum, attained by complete mixability (2026-12-23)

Two `full` entries in `benchmarks/risk_measures.json`. Take `n` losses with an integrable law `μ` and any
joint law. If the VaR of the sum is at least `x` at every level `β ∈ (α, 1)`, then
`x ≤ n · ES_α(μ)`: ES averages those VaRs and is subadditive over finite sums
(`IsCoherentRiskMeasure.sum_le`, `le_expectedShortfall_of_forall_le_valueAtRisk_sum`). If the tail law of
`μ` above `α`, the image of the uniform law on `(α, 1)` under `quantile μ`, is `n`-completely mixable,
the bound is attained (Wang–Peng–Yang 2013, Embrechts–Puccetti–Rüschendorf 2013): comonotone bodies
plus mixed tails give `VaR_β(sum) = n · ES_α(μ)` at every `β ∈ (α, 1)`
(`exists_valueAtRisk_sum_eq_of_completelyMixable`, `isGreatest_valueAtRisk_sum`;
`mf-worst-var-sum-complete-mixability`). For `n ≥ 2` uniform losses on `(0, 1)` the worst case is
`n (1 + α) / 2` (`isGreatest_valueAtRisk_sum_uniform`; `mf-worst-var-sum-uniform`).

The library's VaR is the lower quantile, so the statements quantify over the levels above `α`, the
upper `α`-quantile. At the level `α` itself the worst case of the lower quantile is a different
question, and it can be smaller: no joint law of the two loans below has a positive value-at-risk at
exactly 99% (`valueAtRisk_two_loans_nonpos`), while the bound `n · ES_α` is one unit. That case is not
treated in general. The sharpness of the dual bound
`valueAtRisk_sum_le_of_dual` is a separate statement and is still not proved. The
[two-loan example](../MathFinLibExamples/Applications/TwoLoanCapital.lean) applies the theorem to a
loss law with atoms: two loans whose own value-at-risk just above 99% is zero can need one unit of
capital together. See
[`WorstValueAtRisk.lean`](../MathFinLib/Risk/CompleteMixability/WorstValueAtRisk.lean).

### The uniform law on a triangle is completely mixable (2026-12-13)

One `full` entry in `benchmarks/risk_measures.json`, `mf-triangle-complete-mixability`: the
uniform law on a triangle is `n`-completely mixable for every `n ≥ 3`
(`completelyMixable_triangle`), the triangle case of MF-OP-016; the problem itself stays open.
`n = 3` is the simplex case and `n ≥ 6` follows by concatenation, so the new cases are `n = 4` and
`n = 5`. They come from a general construction (`SelfSimilarMix.completelyMixable_of_hasScheme`):
a bounded law that is the average of its images under contractions `y ↦ t c + r (±y)` is
`n`-completely mixable once every sign pattern has a mixing scheme, weights on the cell choices
with uniform coordinates under which the signed cell centres cancel. The iterated placements are
couplings with exact marginals whose sum shrinks by `|r|` each round, and a Prokhorov limit has
sum `0`. With its centroid at `0` the uniform law on a triangle is self-similar under the four
midpoint homotheties (`TriangleMix.isSelfSimilar`), and integer tables on the sixteen two-level
cells, `n + 1` for `n` points, are checked by the kernel (`decide +kernel`). Reported unrefereed
results on the same problem (Grunspan: convex quadrilaterals; Boulden: centrally symmetric
bodies) are recorded in the MF-OP-016 record, not checked here. See
[`SelfSimilar.lean`](../MathFinLib/Risk/CompleteMixability/SelfSimilar.lean) and
[`Triangle.lean`](../MathFinLib/Risk/CompleteMixability/Triangle.lean).

### The uniform law on a parallelotope is completely mixable (2026-12-12)

One `full` entry in `benchmarks/risk_measures.json`, `mf-parallelotope-complete-mixability`. Products
and affine images keep complete mixability (`CompletelyMixable.pi`,
`JointlyMixable.map_affineMap`), and an affine bijection carries a uniform law to the uniform law
on the image (`map_affineEquiv_cond_addHaar`). With the uniform law on an interval this gives boxes
(`completelyMixable_uniform_box`) and parallelotopes of `ℝᵈ` (`completelyMixable_parallelotope`):
the uniform law on a parallelotope is `n`-completely mixable for every `n ≥ 2`. For `d ≥ 1` this
proves the parallelotope case of MF-OP-016, odd `n` included. The result for a general convex body at
`n = d + 1` remains open. The same lemmas now carry the symmetric and simplex cases: the general
`JointlyMixable.map_affineMap` replaces the real-line `JointlyMixable.map_affine`, and
`measurePreserving_cond_of_image_eq` replaces `measurePreserving_of_preimage_eq`; the symmetric
case no longer asks for `C` to be measurable. See
[`Parallelotope.lean`](../MathFinLib/Risk/CompleteMixability/Parallelotope.lean).

### Strict American premium over the European put (2026-12-11)

The `reduced_core` entry `mf-american-put-premium-strict` in `benchmarks/american_options.json`
exports the priced inequality below. The companion results are in
`MathFinLib/Models/BlackScholes/American/PremiumStrict.lean`.

Proved:
- `bsPutFormula_lt_intrinsic_of_deep_in_the_money`: the closed-form European put is strictly below its
  intrinsic value `K - S` for `0 < S < K * (1 - e^{-rT})`, `r > 0`, `T > 0` (no hypothesis on
  `sigma`; from the discounted strike bound `bsPutFormula_le_K_disc`).
- `bsPutFormula_lt_americanPutValue_of_lt_exerciseThreshold`: for `K > 0`, `r > 0`, `sigma > 0`, `T > 0`
  and `S > 0`, the stopping-tower American value is strictly above the closed form at every
  spot strictly below the exercise threshold, from `exerciseSet_eq_interval` and strict
  spot-antitonicity of
  `K - S - bsPutFormula` (`hasDerivAt_bsPutFormula_S`, `Phi_pos`). Instance
  `bsPutFormula_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold` on the constructed Brownian model's
  usual filtration. In the normalization `K = 1`, `q = 0`, `σ = √2`,
  `canonicalStockBoundary_pos` gives a nonempty exercise region.
- `MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money`:
  the market price of the European put equals `bsPutFormula` at the Girsanov pricing measure
  (`price_europeanPut_constGirsanovMeasure`) and is strictly below the tower value on the
  deep-in-the-money strip.

Proved since (2026-12-23, `PremiumIntegral.lean`, for a driver with continuous paths): the
Carr–Jarrow–Myneni integral decomposition and, for `r > 0`, strictness at every positive spot, both
in the model form and in the priced form.

### The strong Markov property of Brownian motion (2026-12-12)

Joint measurability of `X` when the sections are measurable and every path is continuous gives
measurability of the restarted path at a stopping time (`measurable_randomShift`). For a stopping time with countably
many values the law of the restarted path on `A ∈ 𝓕_τ` is `P(A)·gaussianLimit`, by the simple
Markov property on each `{τ = t}`; for a general stopping time the identity passes to the
limit on every finite-dimensional marginal by dominated convergence along BrownianMotion's
dyadic stopping times `nnrealApproxSeq τ n`. The simple Markov property
holds for every filtration for which `X` is a filtered pre-Brownian motion (BrownianMotion's
`IsFilteredPreBrownian`): the path restarted at `t` is independent of `𝓕 t`
(`IsFilteredPreBrownian.indep_randomShift`). Hence the strong Markov property: for a filtered
pre-Brownian motion with paths continuous almost surely and an almost surely finite stopping time
`τ`, the process restarted at `τ` is a Brownian motion independent of `𝓕_τ`
(`IsFilteredPreBrownian.strong_markov`; `IsBrownianReal.strong_markov` for the natural filtration,
`bm-strong-markov-property`). It is narrower than Karatzas–Shreve's Theorem 2.6.16: a stopping time
and `𝓕_τ`, not an optional time and `𝓕_{τ+}`.

Its first consumer is the first-passage times `τ_c = hittingAfter X (Set.Ici c) 0`
(`Probability/Brownian/FirstPassage.lean`). A Brownian motion with measurable sections reaches every
positive level `a` almost surely. For `t > 0`, `P(τ_a ≤ t) = 2Φ(−a/√t)` by the reflection principle
(`IsBrownianReal.ae_hittingAfter_Ici_ne_top`, `measure_hittingAfter_Ici_le_eq`). An increment of
the first-passage times is independent of the past, with the law of a first-passage time: for
`A ∈ 𝓕_{τ_a}`, `P(A ∩ {τ_{a+b} ≤ τ_a + t}) = P(A)·P(τ_b ≤ t)`
(`measure_inter_hittingAfter_Ici_add_le`; `bm-first-passage-increments`), for paths continuous
everywhere and the natural filtration. Not here: the joint independence of several increments
(`a ↦ τ_a` as a process with independent increments, a subordinator, with its Laplace transform),
and Lévy's `M − B` theorem.

### The loss law from all real tranche strikes (2026-12-08)

The `full` entry `mf-strip-implied-loss-distribution` proves that two probability models with
equal tranche-leg values for every real attachment and detachment pair `a < d` have the same
loss law at the payment date. The loss is measurable and integrable under each model, and the
deterministic discount factor is positive on that date. `value_trancheLeg` identifies each price
with a discounted call spread. The shared `measureReal_lt_eq_of_call_spreads_eq` gives equality
of loss tails, and `Measure.ext_of_Iic` identifies the laws. The result gives uniqueness from
the entire family of spreads at one maturity. A finite set of quoted tranches has fewer inputs
than this theorem requires.

### Sample Sharpe ratio and CAGR identities (2026-12-11)

The `full` entry `mf-sample-sharpe-cagr-annualized-vol` exports two deterministic identities
from `MathFinLib/Choice/Performance/BacktestStatistics.lean`. For a nonempty return sample, its
sample Sharpe statistic equals `√p · sharpeRatio` evaluated at the sample mean and standard
deviation with divisor `n`. For positive initial and final wealth, the CAGR expression equals
`exp((p/n) · (ln E_final − ln E_init)) − 1`. An annual rate uses positive frequency and an
observation count greater than zero. A financial Sharpe ratio also requires positive sample
standard deviation.

The module separately proves annualized-volatility scaling and describes the values of the
totalized formulas on their boundary. With positive frequency, period count and initial wealth,
zero final wealth gives a total-loss rate of `−1`.

### Bates terminal characteristic function (2026-12-10)

Entry `mf-bates-characteristic-function`, module
[`Bates.lean`](../MathFinLib/Models/StochVol/Bates.lean), advances #137 and `thm:bates-terminal-cf`.
For an actual Heston state at a fixed deterministic maturity, an independent Poisson sum
of Gaussian log-jumps with its exponential compensator subtracted has characteristic
function equal to the Heston trap formula times the compensated jump factor. The count is
independent of the entire iid jump sequence; the sum is independent of the terminal Heston
log-price. The Heston factor retains carry `r - q`, so compensation is applied once.
Zero jump intensity, maturity and jump variance are admitted; Heston volatility of variance
must be positive. A companion theorem proves that the compensated exponential jump law
is integrable and has expectation one.

The entry is `full` for this fixed-maturity characteristic-function statement. It does not
construct a joint stochastic process, prove discounted-price martingality, or derive vanilla
option prices by Fourier inversion. Those parts of #137 remain separate obligations. The inversion
theorem is now `mf-carr-madan-call-price`; for Bates it still needs a moment of order `1 + a` of the
terminal price, its transform on the line `Re z = 1 + a`, and a model under a pricing measure.

### Explicit CRR European call convergence rate (2026-12-11)

One `full` entry in `benchmarks/binomial.json`, `mf-crr-bs-call-rate`. With positive spot, strike, volatility and
maturity and any real interest rate, the absolute error between the recursive CRR
European call price and the closed-form Black–Scholes price is bounded by `C/n`
from an explicit no-arbitrage cutoff. The constant is uniform in positive spot.
The proof uses the existing CRR characteristic function, new finite-step drift and
variance estimates, Fourier inversion of the put payoff, and put–call parity.
See [`CRRFourierUpper.lean`](../MathFinLib/Models/Binomial/CRRFourierUpper.lean).

### The discrete-dividend forward, the ex-date strike map, the escrowed forward (2026-12-11)

One `full` entry in `benchmarks/black_scholes.json`, `mf-discrete-dividend-forward`, module
`MathFinLib/Models/BlackScholes/DiscreteDividends.lean`. The theorem carries no blueprint node (no
upstream issue; the entry lands through what its proof cites). Proved: the dividend-adjusted forward from no arbitrage — at the state prices of
`forward_price_from_no_arbitrage` with the stock constraint reduced by the dividends' present
value `I`, the fair forward on the terminal value is `F = (S₀ − I)/DF`
(`forward_price_dividends_from_no_arbitrage`), and at the flat rate `r` the closed form
`F = (S₀ − ∑ Dᵢ e^{−r tᵢ}) e^{rT}` (`forward_price_discreteDividends`; Hull, ch. 5, eq. (5.2));
the dividends' present value as a market price — the `fixedFlows` schedule (the `payFlows` of
the constant payoffs) is worth `∑ Dᵢ e^{−r tᵢ}` in the deterministic bond market at the
money-market numéraire `e^{rt}`, under every probability measure (`price_fixedFlows_expNumeraire`, from
`price_fixedFlows_deterministicMarket`). The strike map equates the two `Market.price`
integrals for a call on cum-dividend wealth less a specified deduction `C` and a call on
that wealth at strike `K + C`. When the cum-dividend asset follows Black–Scholes and the
shifted strike is positive, the shifted-strike formula applies. Subtracting a positive `C`
from a lognormal terminal asset can give a negative ex-dividend price. The escrowed model at
positive spot `S₀ − PV` has expected terminal value `(S₀ − PV) e^{rT}`, the dividend-adjusted
forward (`escrowedTerminal_forward_eq_dividendAdjusted`). The piecewise-lognormal stock
with jumps at dividend dates is outside the scope of this calculation.

### ARCH(m), the GARCH likelihood, the EWMA covariance matrix and the volatility bias (2026-12-25)

Two `full` entries.

`mf-arch-likelihood-ewma-covariance` in `benchmarks/quantitative_risk_management.json`, module
`MathFinLib/Risk/VolatilityForecasting/GarchEwma.lean`: the Gaussian value-at-risk one day ahead
under ARCH(m) (`archVar_valueAtRisk`); the exponential of the GARCH(1,1) log-likelihood as the
product of the conditional Gaussian densities when every `σ²ₖ` in the window is positive
(`exp_garchLogLik`); the portfolio variance under the
EWMA covariance matrix as the scalar EWMA of the squared portfolio returns
(`dotProduct_ewmaCov_mulVec`; a variance for `λ ∈ [0, 1]` and positive semidefinite `Σ₀`, otherwise
it need not be nonnegative); positive semidefiniteness of that matrix with one weight
`λ ∈ [0, 1]` and positive semidefinite `Σ₀` and updates (`posSemidef_ewmaCov`), and a two-asset
example where a separate weight for each entry loses it
(`exists_entrywise_ewma_not_posSemidef`). Not proved: a law of the return process with this
likelihood, maximum-likelihood estimation, variance targeting.

`mf-volatility-estimator-bias` in `benchmarks/portfolio_and_performance.json`, module
`MathFinLib/Probability/Laws/Estimation.lean`: the mean
`σ·√(2/n)·Γ((n+1)/2)/Γ(n/2)` of the volatility estimated from `n` independent `N(0, σ²)` returns
(`integral_sqrt_mean_sq_gaussianReal`) and its mean squared error
(`integral_sqrt_mean_sq_sub_sq_gaussianReal`). The sum of squares is chi-squared by
`hasLaw_sum_sq_noncentralChiSquaredMeasure` at noncentrality zero. The application
`VolatilitySampleBias` corrects a volatility estimated from four daily returns.

Sources: Hull ch. 23, eq. 23.5 and table 23.1; Bagaria ch. 21, eq. (21.3).

### GARCH(1,1) and EWMA variance recursions (2026-12-11)

One `full` entry in `benchmarks/quantitative_risk_management.json`,
`mf-garch-ewma-recursion`, module
`MathFinLib/Risk/VolatilityForecasting/GarchEwma.lean`. The EWMA recursion specializes
GARCH(1,1) at zero intercept. The multi-step forecast `garchForecast` replaces an unknown
squared return with the current forecast. The benchmark exports the two closed forms
for Gaussian value-at-risk, including the EWMA weight-decay identity in the volatility
slot (`ewmaVar_valueAtRisk`: `VaR_α(√σ²ₜ·X) = √((1−λ)Σₖ λᵏ r²ₜ₋₁₋ₖ + λᵗ σ₀²) Φ⁻¹(α)` for a
standard Gaussian loss), the GARCH closed form unrolled geometrically in β
(`garchVar_valueAtRisk`), and the convergence of the value-at-risk at the `n`-step forecast
variance to the value-at-risk at the long-run variance `ω/(1−α−β)`
(`garchForecast_valueAtRisk_tendsto`, for `α, β ≥ 0` with `α + β < 1`). Not proved: the stochastic reading (the lagged squared
return as a random variable, the law of the recursion), maximum-likelihood estimation, and the
half-life `ln(1/2)/ln(α+β)` as a separate theorem. Sources: Hull ch. 23 eq. 23.7–23.9 (slide
text on disk carries the equation numbers; formulas verified against the `arch` library
documentation and Bollerslev's notation), Bollerslev (1986), MFE (2015) §4.2 (GARCH models
for changing volatility).

### Scalar reflected Lipschitz SDEs (2026-12-10)

One `full` entry in `benchmarks/stochastic_calculus.json`, `sc-reflected-sde-strong-solution`,
module `MathFinLib/Probability/Brownian/Reflected/ReflectedLipschitzSDE.lean`. It advances #702. The
statement of 2026-12-10 was on the natural filtration of one Brownian motion, from a constant start;
it was generalised on 2026-12-24, and that form is described in the section on stochastic
differential equations above. Not proved: the vector equation with floors and caps (node
`thm:reflected-sde-solution` stays open), one process on all of `ℝ≥0`, non-Lipschitz coefficients.

### Strong solutions of Lipschitz SDEs on every horizon, and the Itô integral process as a martingale (2026-12-10)

Two `full` entries in `benchmarks/stochastic_calculus.json`. They advance #312 and #186.

The first, the strong solution of a scalar Lipschitz equation on every horizon, was replaced on
2026-12-24 by `sc-thm-8.2.5` and `sc-sde-lipschitz-filtered-exists-unique`. The existence half was
Granville Gu's.

`sc-ito-process-bundled-martingale`, module
`MathFinLib/Probability/Brownian/Ito/Filtered/ItoIntegralProcess.lean` (`itoProcess_martingale`).
Proved: for a general predictable `L²` integrand `φ`, the Itô integral process, with an
`ℱ_t`-measurable representative of its `L²` class at each time, is a `Martingale` in Mathlib's sense
for the filtration `ℱ`, at all times. `pricesGainsAtZero_self` is now derived through
`pricesGainsAtZero_of_gains_martingale` from it, so the second `PricesGainsAtZero` guard is
exhibited with its three hypotheses inhabited. Not proved: path continuity of this representative
(the continuous version is `exists_continuous_martingale_itoProcessCLM`).

### The Girsanov measure of a predictable market price of risk is an EMM (2026-12-10)

`gir-emm-predictable-novikov` (benchmarks/girsanov_finance.json), `full`: `discounted_isEMM_of_novikov`
(`MathFinLib/Pricing/Girsanov.lean`) advances #40 and delivers the blueprint node
`thm:girsanov-continuous-emm`. For a market price of risk `θ` predictable for the natural filtration
of a Brownian motion with Novikov's condition at `T`, `Q = Z_T·μ` (the Doléans density of the Itô
integral of `θ`) is equivalent to `μ` and the discounted price `S_0·exp(σB^θ_t − ½σ²t)` is a
`Q`-martingale on `[0, T]`: an `IsEMM` of the continuous-market frame. The martingale property is
the exponential-martingale field of `isExpQMartingale_of_novikov` at `a = σ`; integrability is the
`N(0, t)` law of `B^θ_t`. Not proved: that `t ↦ Z_t` is a martingale, path continuity of `B^θ`
(since proved: `isBrownianReal_of_novikov`); the
price is the exponential of the drift-corrected process, not the solution of an SDE with drift
`r + σθ_t`. The constant case `bs_discounted_isEMM` is unchanged, proved on the Wald exponential.

### Girsanov's theorem under Novikov's condition (2026-12-10)

`sc-thm-9.1.8` (benchmarks/stochastic_calculus.json) moves from `reduced_core` to `full`: the
structure specification whose conclusion was a field is replaced by `girsanov_of_novikov`
(`MathFinLib/Probability/Brownian/Girsanov/NovikovGirsanov.lean`). It advances #311 and delivers the
blueprint node `thm:girsanov-brownian-characterisation`.

Proved: for a pre-Brownian `B` with measurable coordinates and a predictable `θ` for its natural
filtration with `∫₀ᵀθ² ds < ∞` almost surely and `𝔼 exp(½∫₀ᵀθ² ds) < ∞`, the density
`Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)` defines a probability measure `Q = Z_T·μ`, and
`B^θ_u = B_u + ∫₀ᵘθ ds` (its adapted modification) is Brownian on `[0, T]` under `Q`: zero start,
`N(0, t − s)` increments, `HasIndepIncrements`, and each increment independent of `𝓕_s`.

The proof passes to the limit in the bounded predictable theorem over the truncations of `θ`, with
no uniform moment bound: the densities of the truncations converge almost surely along a
subsequence (`exists_subseq_ae_tendsto_clip`) and so in `L¹` (Scheffé), the drifts converge almost
surely, and bounded continuous functions of the increments pass to the limit
(`tendsto_setIntegral_mul_of_ae_tendsto`). The limit identity is turned back into
`IsExpQMartingale` by `isExpQMartingale_of_setIntegral_comp_increment`, the converse of
`isBrownianOn_of_expMartingale`. The `p`-th moment route of the issue is not used.

Not proved: that `t ↦ Z_t` is a martingale; progressive `θ` that is not predictable. Path continuity
of `B^θ`, for `B` with almost surely continuous paths, is `isBrownianReal_of_novikov`. Novikov's
condition is at the single horizon `T`. The truncation limit uses the bounded exponential-martingale
identity; the public bounded theorems of `GirsanovFiltered` are now instances of the Novikov ones.

### The compensated-Poisson integral: mean zero and realized jump variation (2026-12-10)

Three `full` entries (benchmarks/stochastic_calculus.json), modules
`MathFinLib/Probability/Jumps/PoissonCompensatedMartingale.lean`, `PoissonCompensatedJumpQV.lean` and
`PoissonCompensatedProcess.lean`.
They advance #125 and #126 (node `thm:compensated-poisson-integral`).

`sc-levy-integral-mean-zero` (`integral_itoLevyIntegralL2_eq_zero`, `condExp_intSum_eq_zero`):
`𝔼[∫ H dÑ] = 0` for every `H` in `levyClosure N`, and for a marked simple integrand all of whose
boxes start at or after `s`, `𝔼[∫ V dÑ | 𝓕_s] = 0` with `𝓕_s = N.pastFiltration s`. The simple
case is a past-adapted factor against a fresh compensated increment; the closure case is
continuity of `f ↦ 𝔼[f]` on `L²(P)` and density of the simple integrands.

`sc-levy-jump-qv` (`jumpQV`, `integral_jumpQV_eq_integral_sq`, `integral_jumpQV_sub_compensator`):
for a marked simple integrand, the realized jump quadratic variation `∫ H(ω, z)² dN(ω)(z)` has
mean `𝔼[(∫ V dÑ)²]`, and minus the predictable `∫ H(ω, ·)² dν̂` it has mean zero.

`sc-levy-integral-martingale` (`levySlabIntegral`, `martingale_levyIntegralProcess`,
`integral_jumpQV_clipSimple`, module `PoissonCompensatedProcess`): the integral over a time slab
`(a, c]` is the continuous extension to `levyClosure N` of the integral of the simple integrand cut to
the slab (`clipSimple`, which does not increase the `L²` norm). Past-event integrals vanish, slabs add
and the integral up to `t` is `𝓕_t`-measurable on the closure, so `t ↦ ∫_{(0,t]} H dÑ` is a Mathlib
`Martingale` for `N.pastFiltration` for every `H` in `levyClosure N`; and for a marked simple
integrand the realized jump quadratic variation on `(0, T]` has mean `𝔼[(∫_{(0,T]} V dÑ)²]`.

The martingale is bounded in `L²` by the isometry norm: `‖∫_{(0,t]} H dÑ‖₂ ≤ ‖itoLevyIntegralL2 H‖ = ‖H‖`
(`norm_levySlabIntegral_le`, `itoLevyIntegralL2_norm`; `martingale_levyIntegralProcess_eLpNorm_le`).
Its proof reaches `LinearMap.norm_extendOfNorm_eq_of_isometry`, the density-extension kernel the Wiener
and Itô integrals use too (blueprint `thm:isometry-extension`), which joins `thm:compensated-poisson-integral`
to the Brownian tree.

Not proved: the realized quadratic variation for a general `H` of the closure (a class of
`L²(P ⊗ ν̂)` has no `N(ω)`-integral without a predictable representative), `[M] − ⟨M⟩` as a
martingale (only its mean), and any pathwise statement.

### The Brownian family and Itô's formula for a finite-dimensional state (2026-12-10)

One new `full` entry, since merged into `sc-ito-formula-random-start-family-exit`, which allows a
random start (benchmarks/stochastic_calculus.json), module
`MathFinLib/Probability/Brownian/Ito/Filtered/ItoFormulaUnbounded.lean` (`ito_formula_localised`); one
rescoped `full` entry, `sc-ito-two-state-two-drivers` (`ito_formula_stochasticIntegral`); and
`sc-thm-7.5.2`, `reduced_core → full` (#48), whose proof is unchanged. `def:brownian-family` and
`thm:ito-formula-2d` are tagged on the blueprint.

Proved: `IsBrownianFamily` (`.../Filtered/BrownianFamily.lean`), independent Brownian motions on
one filtration with the joint future increments independent of the past; it replaces
`IndependentPair`, the independent pair being the family on `Fin 2`. Itô's formula for a finite-dimensional
state `Y` driven by the family, `ito_formula` (`CommonItoFormula.lean`): for a test function with
bounded first and second derivatives and uniformly continuous Hessian, `f(Y_T)` is `f(y)` plus the
integral of `∑ᵢ ∂ᵢf aⁱ + ½ ∑ᵢₖ ∂ᵢₖf ∑ⱼ bⁱʲ bᵏʲ`, plus `∑ᵢⱼ ∫ ∂ᵢf bⁱʲ dBⱼ`; the same at a random
time and for the stopped process (`CommonItoTime.lean`). For spatial `C²` functions,
`ito_formula_localised` gives an integrable mean-zero remainder at the infimum of
rational times when the state's `ℓ¹` norm is at least `n`, with default `T`. The stop is
zero if the state starts on or outside the boundary. It can miss an isolated touch at
an irrational time.

The subsequent [local Brownian integrals](#local-brownian-integrals) construction gives
the full-horizon identity for spatial C² functions and continuous adapted coefficients,
using a predictable limit of cutoff integrals. The scope
of `sc-thm-7.5.2` is the one-Brownian-motion statement named in its title; the textbook's own
scope was not rechecked against the book in this session, so a reader who finds the book's
theorem wider than the entry's statement should reopen #48. The Heston modules moved to the
family; their statements did not change.

### The second fundamental theorem on general probability spaces (2026-12-16)

Four `full` entries in `benchmarks/no_arbitrage.json` extend the finite-state theorem.
The blueprint nodes are `thm:second-ftap-converse` and `thm:grid-replication`.

| Entry | Statement |
|---|---|
| `mf-second-ftap-general` | Over finitely many dates with adapted prices in a finite-dimensional real inner product space, no arbitrage and completeness hold exactly when the equivalent martingale measures induce a unique law on terminal information. |
| `mf-complete-market-support` | If those measures induce a unique law on a σ-algebra containing terminal information, the law of each observation measurable there has at most `(d + 1) ^ T` support points in a Hausdorff space with measurable open sets. |
| `mf-market-second-ftap` | The criterion applies to the deflated asset vector of `Market.onGrid`, comparing pricing measures on the events observable at the last grid date. |
| `mf-replicate-terminal-claim-grid` | For a market with finite reference measure, finitely many assets and a complete finite grid, a pricing measure through the last date gives an integrable discounted payoff and a bounded predictable hedge at `Market.price` for every measurable payoff of the terminal asset vector. |

`Pricing/FTAP/MartingaleRepresentation.lean` uses bounded perturbations of a martingale
measure and reconstructs the observable claims one date at a time. Counting the spanning
family bounds the support of each observable law, even when the sample space is infinite.
In particular the proof of replication needs no payoff bound. The price process need not
be integrable under the reference probability. The trading strategies are bounded through
maturity, as in `IsCompleteMarket`.

`Pricing/FTAP/GridCompleteness.lean` extends the terminal restriction of a pricing measure
to a globally equivalent law for the discrete theorem, then transfers the value back.
No uniqueness is claimed beyond the last grid date. These statements concern a fixed
finite trading grid.

### Continuous-path pricing, completeness and hedging (2026-12-16)

Nineteen `full` entries in `benchmarks/no_arbitrage.json` use the [continuous trading
class](ftap.md#continuous-trading) in `Pricing/FTAP/Continuous`. Start from localized
simple gains. A cover uses a common lower bound and Cauchy conditions both uniformly
in time in probability and under predictable grid transforms with positions bounded
by one. Bounded replication imposes a uniform two-sided bound and almost sure uniform
convergence to paths attaining the target at maturity. NFLVR means that the norm closure
in `L∞` of the claims covered at zero cost meets the positive cone only at zero.

The reference measure is a probability unless stated otherwise. In the first twelve
entries prices are real-valued coordinates, adapted and continuous on a densely ordered,
second-countable time interval. The interval is compact except that the extremality
criterion needs no last date.

| Entry | Statement |
|---|---|
| `mf-continuous-nflvr` | NFLVR for localized gains is equivalent to the existence of an equivalent local martingale law. |
| `mf-continuous-second-ftap` | The laws induce exactly one law on a chosen sub-σ-algebra precisely under NFLVR and bounded replication of every bounded claim measurable there. |
| `mf-extreme-local-martingale-law` | An equivalent local martingale law `Q` is extreme exactly when cash and elementary gains on the exit-stopped prices span a dense subspace of `L¹(Q)`. |
| `mf-extreme-law-uniqueness` | The set of equivalent local martingale laws has an extreme point exactly when it is a singleton. |
| `mf-replication-bounded-changes` | A bounded claim is exactly replicable at its expectation under one such law `Q` precisely when every such law dominated by twice `Q` gives the same value. |
| `mf-continuous-superhedging-minimum` | Under NFLVR the least capital covering a bounded claim exists and equals its supremum valuation over the local martingale laws. |
| `mf-superhedging-integrable` | Under NFLVR a measurable claim bounded below has a finite superhedge exactly when it is integrable under every equivalent local martingale law. Its least cost is then the supremum of the expectations. |
| `mf-admissible-hedge-maximal-price` | When a law attains that supremum a single admissible gain replicates the claim net of the price and is a martingale under every maximizing law. |
| `mf-admissible-replication-bounded-changes` | Let a measurable claim bounded below be integrable under an equivalent local martingale law `Q`. Agreement under all such laws dominated by twice `Q` is equivalent to exact replication at the `Q` value by an admissible gain that is a `Q`-martingale. |
| `mf-lower-bounded-price-interval` | Under NFLVR, if a measurable claim bounded below is integrable under every such law and two prices differ, the price interval excludes its lower bound. The upper bound is attained exactly when the claim belongs to the closed trading span in `L¹(Q)` for some such law `Q`. |
| `mf-continuous-price-interval` | Under NFLVR the valuations of a bounded claim without bounded replication at any capital fill the open interval between their infimum and supremum. |
| `mf-continuous-countable-paths` | If each price has only countably many possible paths up to a null set, NFLVR holds exactly when each stays at its own initial value almost surely. |

The next three entries use a `Market` with continuous deflated assets on `[0,T]`, each
almost surely bounded throughout the interval by a deterministic constant. A pricing
measure is equivalent on the terminal information and makes each stopped deflated price
a true martingale.

| Entry | Statement |
|---|---|
| `mf-market-continuous-ftap` | NFLVR for localized gains holds exactly when the market has a pricing measure through `T`. |
| `mf-market-static-calibration` | One pricing measure realizes every static quote on bounded terminally measurable discounted cashflows exactly when the Fatou closure test passes for finite static portfolios and terminal trading gains. |
| `mf-market-superhedging-cashflows` | Under NFLVR the supremum of `Market.price` over pricing measures is the least capital covering the bounded terminally measurable aggregate of discounted payments. |

The following four results need continuous deflated prices and allow unbounded assets.

| Entry | Statement |
|---|---|
| `mf-market-continuous-second-ftap` | A unique pricing law on terminal events is equivalent to the existence of a pricing measure and bounded replication of every bounded terminal claim. |
| `mf-market-replicate-contract` | A unique terminal pricing law gives bounded replication at `Market.price` of a bounded discounted sum of payments from a fixed-dated contract observed and paid by `T`. |
| `mf-market-price-process` | For a finite reference measure, bounded replication of that contract aggregate yields a common adapted process starting at the replication cost and almost surely continuous under the reference measure. Under each pricing measure it is a martingale and equals deflated `priceAt` almost surely at each fixed date. |
| `mf-continuous-grid-completeness` | With finitely many assets and a pricing measure, a finite trading grid is complete exactly when every event observable at its last date has probability zero or one. Each date retains the original market's information. |

The continuous second theorem addresses [#181](https://github.com/formal-applied-math/mathfinlib/issues/181)
for the stated notion of bounded replication. For finitely many prices and a complete filtration
the replicating gain is one vector stochastic integral (`mf-second-ftap-integral`), and the first
theorem holds for prices with jumps (`mf-delbaen-schachermayer`, `mf-delbaen-schachermayer-sigma`).

### Price portfolios in a Brownian filtration (2026-12-16)

Eight `full` entries in `benchmarks/no_arbitrage.json` use the natural filtration of
one continuous Brownian motion. For the portfolio results, the traded prices are true
martingales whose terminal increments are Brownian integrals of the specified
volatilities. A holding lies in the `L²` space of its price's bracket measure. The
terminal gains sum unconditionally in `L²`, including for infinite families. These
statements impose no common pathwise loss bound. The equivalent common martingale laws
are equivalent on the ambient σ-algebra and make each price stopped at maturity a
martingale. Uniqueness compares their restrictions to the information at maturity.

| Entry | Statement |
|---|---|
| `mf-brownian-stock-pricing-law` | For an adapted version of a stock given by a constant plus a Brownian integral, with volatility nonzero almost everywhere, an absolutely continuous probability makes the stopped stock a martingale exactly when it prices every terminal Brownian integral at zero. Such laws agree on terminal events. |
| `mf-brownian-second-ftap` | Uniqueness of the equivalent common martingale law on terminal events is equivalent both to replication of every centered square-integrable terminal claim and to coverage almost everywhere by a countable subfamily of volatilities. |
| `mf-brownian-unhedgeable-claim` | If coverage fails, a bounded centered terminal claim cannot be hedged at any initial price. Two equivalent common martingale laws with midpoint the reference probability give it values of opposite signs. |
| `mf-brownian-nonzero-volatility` | For one price, volatility nonzero almost everywhere characterizes uniqueness of the terminal law and replication with a unique holding. |
| `mf-brownian-variance-optimal-hedge` | For each square-integrable terminal claim the optimal capital is the mean. The optimal gain is unique in `L²`. The squared norm of the residual kernel is the minimum expected squared error. |
| `mf-brownian-claim-replication` | A square-integrable terminal claim is replicable at a given price exactly when every equivalent common martingale law dominated by twice the reference law values it at that price. |
| `mf-brownian-price-sensitivity` | The minimum root-mean-square hedging error is the least nonnegative factor bounding the absolute change of price by the `L²` distance of the density from one. Equivalent common martingale laws dominated by twice the reference probability suffice. |
| `mf-brownian-claim-disagreement` | When the centered payoff cannot be hedged, two such laws with midpoint the reference law put the specified claim strictly on opposite sides of its mean. |

[BrownianHedge](../MathFinLib/Pricing/FTAP/Continuous/BrownianHedge.lean) uses the same
`IsVarianceOptimal` as the finite-state theory. The optimal gain can have several
representations. A zero product between the residual kernel and each volatility is
an almost everywhere statement for each asset separately.

### The pricing law in Black–Scholes and Bachelier (2026-12-16)

Six `full` entries in `benchmarks/black_scholes.json` use the natural filtration of
a Brownian motion with continuous paths. The stock in Black–Scholes has positive
initial value and positive volatility. Both models have constant coefficients.
The closed formulas below use positive strike and maturity. For positive maturity and
any strike, `Completeness.lean` also identifies the contract prices with `bsCallPrice`
and `bsPutPrice`.

| Entry | Statement |
|---|---|
| `mf-black-scholes-pricing-measure-unique` | Every pricing measure agrees on terminal events with the Girsanov law at any horizon at least as late as maturity. |
| `mf-black-scholes-prices-every-measure` | Every pricing measure gives the call and put values `bsCallFormula` and `bsPutFormula`. |
| `mf-black-scholes-completeness-and-grids` | Continuous trading replicates every bounded deflated terminal claim at its expectation under any pricing measure. Every finite trading grid ending at positive time is incomplete with the original information. |
| `mf-black-scholes-price-process` | At each fixed pre-expiry date, `Market.priceAt` of the call and put agrees almost surely with the formula at the current spot and remaining maturity under any pricing measure. |
| `mf-black-scholes-admissible-call-hedge` | The call price plus an admissible gain tracks the discounted call formula simultaneously at all dates before expiry and delivers the discounted payoff, outside one physical null event. It is a martingale under every pricing measure. |
| `mf-bachelier-pricing-measure-unique` | In Bachelier with positive volatility, zero drift and unit numéraire, every pricing measure agrees with the reference law on terminal events and gives the Bachelier call price. |

The argument for [#607](https://github.com/formal-applied-math/mathfinlib/issues/607)
uses the existing results about square-integrable densities. The bounded-change theorem
reduces the comparison to pricing measures dominated by twice one globally equivalent
pricing measure. The terminal conclusion then applies to every pricing measure, with
no density hypothesis. The older entries with `-l2` in their identifiers still state
the intermediate results.

The call hedge is a limit of trades with a common loss bound. The identification of
a stock holding with delta in `BlackScholesStockDelta` concerns the separate Itô
representation. See [the trading and information conventions](ftap.md).

### Dalang–Morton–Willinger for several assets (2026-12-10)

One `full` entry, `mf-dmw-several-assets` (benchmarks/no_arbitrage.json; it replaces the
`reduced_core` entry `mf-dmw-conditional`), module `MathFinLib/Pricing/FTAP/DalangMortonWillinger.lean`
(`noArbitrage_iff_exists_isEMM`, `exists_isEMM_le_smul_of_noArbitrage`). It advances #313; the blueprint
node is `thm:dmw-multi-asset`.

Proved: for an adapted price valued in a finite-dimensional real inner product space on a filtered
probability space with a finite horizon, with no integrability assumption, no arbitrage is
equivalent to an equivalent martingale measure, and the measure can be taken with `Q ≤ C • P`,
`C < ∞`. The one-period step (`exists_isOnePeriodDensity`, `ConditionalOnePeriod.lean`) is a
measurable selection: the regular conditional law of the shrunk increment given `𝓕 t`
(`CondDistribSub.lean`), measurable minimisers of the Tikhonov-regularised fibre potentials and a
measurable cluster point (`MeasurableCluster.lean`, `TikhonovPotential.lean`,
`ConditionalFibre.lean`). The hypothesis `ConditionalOnePeriodFTAP` is gone.
The one-asset theorem is the case `F = ℝ` of `noArbitrage_iff_exists_isEMM`.

The discrete result does not require a normalised conditional density, which can fail to
exist. The continuous-path theorem above uses a different trading class.

### Risk measures and expected utility: expectile, entropic, risk aversion, dominance (2026-12-10)

Seven `full` entries in `benchmarks/risk_measures.json`, advancing #74, #75, #76, #79, #80, #81 and
#295 (the nodes `thm:expected-utility-risk-aversion` and `thm:risk-measure-families` are tagged).

- `mf-expectile-coherent` (`MathFinLib/Risk/Expectile.lean`, `isCoherentRiskMeasure_expectile`):
  for `α ∈ [1/2, 1)` the expectile is monotone, cash invariant, positively homogeneous and
  subadditive on the integrable losses of a probability space, an instance of
  `IsCoherentRiskMeasure`; the first-order condition and uniqueness were already proved.
- `mf-entropic-risk-gaussian-dual` (`MathFinLib/Risk/EntropicRisk.lean`): `ρ_γ(X) = m + γv/2` for
  `X ~ N(m, v)` (`−m + γv/2` for a position), and the Gibbs dual representation
  `ρ_γ(X) = max_Q (E_Q[X] − γ⁻¹ H(Q | P))` with Mathlib's `klDiv`, attained at the Esscher tilt.
  Convexity and cash invariance were already proved (`isConvexRiskMeasure_entropicRisk`).
- `mf-certainty-equivalent-cara-gaussian` (`MathFinLib/Choice/Utility/CertaintyEquivalent.lean`):
  `CE = m − av/2` for CARA utility and Gaussian wealth, the nonnegative premium `av/2`, and the
  bridge `CE = −ρ_a(−X)` to the entropic risk.
- `mf-arrow-pratt-risk-aversion` (`MathFinLib/Choice/Utility/RiskAversion.lean`): `A ≡ a` for CARA,
  `R ≡ γ` for CRRA on positive wealth, `R ≡ 1` for log, and invariance under `u ↦ cu + b`.
- `mf-stochastic-dominance-expected-utility`
  (`MathFinLib/Choice/Utility/StochasticDominance.lean`): first-order dominance gives the
  expected-utility ordering for nondecreasing `u`, second-order dominance for nondecreasing
  concave `u`, on finite grids with equal total mass.
- `mf-distortion-risk-wang` (`MathFinLib/Risk/Choquet.lean`, `MathFinLib/Risk/DistortionRisk.lean`): on
  a finite probability space the Choquet integral of a submodular set function is the largest
  pairing with the core of the capacity (`isGreatest_choquet`, the greedy algorithm) and hence
  subadditive; `ρ_g(X) = ∫ X d(g ∘ P)` is a coherent risk measure for every increasing concave `g`
  with `g 0 = 0`, `g 1 = 1` (`isCoherentRiskMeasure_distortionRisk`); the Wang transform
  `g_λ(u) = Φ(Φ⁻¹(u) + λ)` is such a `g` for `λ ≥ 0`, so the Wang risk measure of a finite loss is
  coherent (`isCoherentRiskMeasure_distortionRisk_wangTransform`).
- `mf-component-var-gradient` (`MathFinLib/Risk/ComponentVaR.lean`, `hasFDerivAt_portfolioVaRN`): the
  marginal VaRs are the Fréchet gradient of `y ↦ α √(y'Σy)`.

`mf-utility-acceptance-not-cone` is restated on positive wealth: `acceptableUnderUtility_convex`
takes `ConcaveOn ℝ S u` and positions that keep the wealth in `S` (log utility is the instance
`S = (0, ∞)`, `acceptableUnderUtility_log_convex`), and the non-coherence claim is made on the
losses with positive wealth in every state; the `Real.log` caveat is gone.

Follow-up #957 (`mf-first-order-dominance-real-laws` in `benchmarks/portfolio_and_performance.json`):
`cdf_le_cdf_iff_integral_monotone_le` characterizes first-order dominance of real probability laws
by their expectations against bounded nondecreasing utilities, in both directions.

Not proved here: the converses of the Arrow–Pratt characterisations (constant `A` forces an affine
image of the exponential) and of the finite-grid dominance theorems; second-order dominance for
general laws on `ℝ`; the
continuous-law distortion integral and the Wang value `m + λσ` on a Gaussian loss (the finite-space
theory only); VaR and expected shortfall as distortions; the Euler allocation derived from degree-1
homogeneity (it remains the algebraic identity `sum_componentVaR_eq_portfolioVaRN`).

### Portfolio necessity and N-asset risk parity, purged σ-algebras, DeFi bounds (2026-12-10)

Five `full` entries. #299 (all three pieces): `mf-markowitz-lagrangian-iff`, `mf-risk-parity-n-asset-unique`
(benchmarks/portfolio_and_performance.json), `mf-purged-cv-sigma-algebra-independence`. #296 (two of
three pieces): `mf-compound-exchange-rate-vs-borrow-index`, `mf-aave-health-factor-v2-liquidation-bounds`
(benchmarks/defi.json).

Proved. For positive semidefinite `Σ`, a portfolio meeting the budget and return target has the
least variance among such portfolios iff `Σw ∈ span{1, μ}` (`isMin_iff_lagrangian_FOC`; necessity is
`kkt_necessary_of_eq` for equality-constrained QPs and finite-dimensional duality, no constraint
qualification). For positive definite `Σ` there is exactly one long-only budget portfolio with equal
risk contributions (`existsUnique_isRiskParity_budget`: the log-barrier objective in the
coordinates `exp u` is coercive, and uniqueness is an identity from strict convexity). For a
pre-Brownian motion, the σ-algebra of any set of surviving training labels is independent of the
σ-algebra of all test labels, test spans on both sides allowed (`indep_iSup_of_purged`, through the
Gaussian family of increments inside the spans). The Compound exchange rate grows like the borrow index
iff `g = 1` or `cash − reserves + φ·borrows = 0`, so it is not a money-market account at the borrow
rate in general (`exchangeRate_accrued_eq_mul_iff`); the theorem stays and carries no blueprint tag
(`thm:compound-exchange-rate-bridge`, #296): it compares the exchange rate to a money-market account
only in prose, no tagged declaration states a price in a market with that numéraire, so it is recorded
as having no honest bridge. The multi-asset Aave health factor satisfies, at
the horizon, `1 − E[∑ LTᵢCᵢ]/D ≤ P(Hf < 1) ≤ kmvPD` of any single asset
(`prob_healthFactorV2_lt_one_le_kmvPD`, `one_sub_div_le_prob_healthFactorV2_lt_one`), marginal
lognormal laws only.

Not proved. Risk budgets other than the equal one; long-only or other inequality constraints in the
Markowitz characterisation.

### SABR fixed-strike chain-rule Greeks (2026-12-11)

Two `full` entries, `mf-sabr-fixed-strike-chain-rule-delta` and
`mf-sabr-fixed-strike-chain-rule-vega` (benchmarks/black_scholes.json), module
`MathFinLib/Models/ModelFree/SABRChainRuleGreeks.lean` plus the machinery in
`MathFinLib/Models/StochVol/SABRImpliedVol.lean`. They close the disclosed gap of
`mf-sabr-atm-chain-rule-delta` (the map's item: the landed ATM chain rule proved
`σ_B(f, f)`'s chain rule, not Hagan's genuine fixed-strike one).

Proved: the derivative pair of Hagan's `x(z)` — `hasDerivAt_sabrX` (`x'(z) = 1/√(1-2ρz+z²)`)
and `hasDerivAt_deriv_sabrX` (`x''(z) = -(z-ρ)/(1-2ρz+z²)^{3/2}`), `|ρ| < 1`, with the sign
fact `sabrX_ne_zero` (`x(z)` has the sign of `z`) and the log-argument positivity
`sabrX_arg_pos` at every `z`; the smile's differentiability away from the diagonal
(`differentiableAt_sabrImpliedVol_F`, `differentiableAt_sabrImpliedVol_alpha`, no hypothesis
on `ν` or `α` needed for the forward case since `ν/α = 0` makes the `z/x(z)` factor constant);
the fixed-strike chain rules of Hagan et al., eq. 3.9 (forward sensitivity) and eq. 3.6
(alpha sensitivity), away from the diagonal. The market statements use a rate-zero Black–Scholes
market with the smile value as volatility. With the spot fixed, the closed-form values converge
to the ATM value as the strike approaches the spot
(`sabrImpliedVol_bsCallFormula_price_tendsto_atm`).

The diagonal statement concerns the values of the call family. The fixed-strike and backbone
derivatives each use the curve specified in their own statements.

### Dupire's formula on the discounted call surface (2026-12-10)

One `full` entry, `mf-dupire-local-vol-discounted` (benchmarks/black_scholes.json), module
`MathFinLib/Models/LocalVol/DupireDiscounted.lean` (`dupire_pointwise_discounted`). It advances #101.

Proved: with `C̃(s, K) = e^{-rs} 𝔼[(X_s − K)⁺]` and the actual derivatives of `C̃`,
`σloc(K)² = (∂_T C̃ + r K ∂_K C̃) / (½ K² ∂²_K C̃)` at every strike of the window with
`∂²_K C > 0`, under the hypotheses of `dupire_pointwise_linearDrift` with `m = r`. The derivatives
of `C̃` are `e^{-rt}` times those of the undiscounted surface, less `r C̃` in time, and the
linear-drift theorem gives the rest. The derivation was found by the cátedra's Formalizer on a
runner (#758) and moved into the library.

Not proved: the general Dupire theorem. The class has bounded drift rate and diffusion, so with
`r ≠ 0` the linear drift forces `X_t` to be bounded above, and the lognormal model is outside it;
#101 stays open for that case.

### Complete mixability of bounded absolutely continuous laws for all large n (2026-12-09)

One `full` entry, `mf-bounded-law-complete-mixability` (benchmarks/risk_measures.json), modules
`MathFinLib/Risk/CompleteMixability/` (`QuantileGrid`, `Average`, `Pairing`, `UniformPiece`,
`LargeN`). It solves MF-OP-017.

Proved (`eventually_completelyMixable_of_absolutelyContinuous`): an absolutely continuous
probability law `F` on `ℝ` carried by a bounded interval is `n`-completely mixable for all large
`n`, with no lower bound on the density. The theorem is Shmalo's (2026, Theorem 1.1), who
resolved Wang's Open Problem 7 (2015). `lake comparator` checks the proof against the pinned
statement (`Catedra/MF_OP_017/`).

The proof follows Shmalo's outline. `F ∗ F` dominates a multiple of a uniform law
(`exists_uniform_le_conv_self`, through the quantitative Steinhaus theorem). `N` copies of a law
with a uniform piece and one copy of any law carried by an interval are jointly mixable for all
large `N` (`jointlyMixable_of_uniform_piece`). A joint mix of `a` copies of `F ∗ F` and one of
`F` gives `2a + 1` copies of `F` (`completelyMixable_two_mul_add_one_of_conv`), and adding two
odd mixes gives the even numbers. The step for laws with a uniform piece is not Shmalo's: a
quantile grid, a rotation of the circle and half-interval pairs replace the linear tilts of his
Proposition 3.1, so that step needs no criterion for monotone densities, no measurable selection
and no limit. Its couplings are explicit maps of four independent uniform variables and a draw
from the extra law, followed by a random cyclic shift (`JointlyMixable.of_average_snoc`).
Splitting the pairs draws each pair from the conditional law of `(X, X')` given `X + X'`, a
disintegration with a quantile parametrisation.

Not proved: an explicit threshold `N(F)` and Shmalo's bound on it, and the rest of his
Theorem 1.1, which covers every law on a bounded interval with a nonzero absolutely continuous
part. Yin and Zhu's claimed counterexample, which Shmalo rebuts, was not read here: the proof rules
out only absolutely continuous counterexamples.

### The spot-derivative ladder of the Black-Scholes call (2026-12-06, revised 2026-12-07, extended 2026-12-11)

Entry `mf-bs-spot-derivative-ladder` (the k-th spot derivatives of the Black-Scholes call
price and the differentiated Black-Scholes PDE, Gocsei-Sahel Appendix A, eq. (17)). Module
`MathFinLib/Models/BlackScholes/SpotDerivativeLadder.lean`. Proved: the closed-form ladder for
every k >= 2 spot derivative (`iteratedDeriv_add_two_bsCallFormula_eq_spotPoly`:
`phi(d1) P_{k-2}(d1) / (s sigma sqrt tau)^(k-1)` with `bsSpotPoly j w` a polynomial in `R[X]`
defined by the recursion `P_0 = 1`, `P_{j+1} = P_j' - (X + (j+1) w) P_j`), the same ladder for
the call's market price in the Black-Scholes market as a function of the spot
(`iteratedDeriv_add_two_price_eq_spotPoly`, through `price_europeanCall_constGirsanovMeasure`),
the identity `P_j = (-1)^j He_j` at `w = 0` with Mathlib's `Polynomial.hermite`
(`bsSpotPoly_zero_right`), and the differentiated Black-Scholes PDE of Gocsei-Sahel eq. (17) at
every order (`hasDerivAt_iteratedDeriv_bsCallFormula_pde`; `k = 0` the delta level, `k = 1` the gamma
level), stated in the time to maturity with the spot derivatives of order `k+1`, `k+2`, `k+3` as
`iteratedDeriv` of the price. The proof differentiates the closed form in the time to maturity
through `d1` and through the width `w = sigma sqrt tau`, the width-derivative of `bsSpotPoly`
being the polynomial `bsSpotPolyDw`, with `w ∂_w P_n` a combination of `P_n, P_{n+1}, P_{n+2}`
(`bsSpotPolyDw_relation`). Each `P_j` has degree exactly `j`, with
leading coefficient `(-1)^j` (`natDegree_bsSpotPoly_eq`, `coeff_bsSpotPoly_self`) — the
recursion's exactness, upgrading the earlier `at most j` bound. Not proved, disclosed in
the entry's scope: the martingale property of
the exponentially adjusted derivative processes of Lemma A.2 (Corollary A.3 is its expectation
form).

### Change-of-numeraire drift rule, one Wiener direction (2026-12-06)

One `full` entry in `benchmarks/interest_rates.json`.

- **`mf-numeraire-drift-wiener`** (`MathFinLib.numeraireMeasure_wienerExp_eq_withDensity`,
  `MathFinLib.numeraireMeasure_wiener_isBrownianOn`,
  `MathFinLib.hasLaw_numeraireMeasure_wienerIntegralLp`,
  `MathFinLib.integral_numeraireMeasure_wienerIntegralLp`,
  `MathFinLib.hasLaw_forwardMeasure_wienerIntegralLp_stopped`,
  `MathFinLib/Pricing/WienerIntegralNumeraireDrift.lean`): the change-of-numeraire drift rule of
  Bagaria ch. 6 (Theorem 6.8, eq. 6.13), in the one-Wiener-direction deterministic-kernel form.
  (i) Under the numeraire normalization `E[B_T/A_T] = B_0/A_0`, the numeraire measure of two
  Wiener-represented numeraires `exp(m_A + c_A ∫g_A dB)`, `exp(m_B + c_B ∫g_B dB)` equals the
  Doléans/Girsanov measure of the log-ratio kernel `h = c_B g_B − c_A g_A`
  (`numeraireMeasure_wienerExp_eq_withDensity`). (ii) Under it the compensated driver
  `W_u − ∫_0^u h` is Brownian on `[0, T]` — zero start, Gaussian increments, independent
  increments, path continuity not stated (`numeraireMeasure_wiener_isBrownianOn`), by the
  bounded-adapted-continuous Girsanov theorem read at the deterministic kernel through the
  Itô–Wiener bridge. (iii) A Wiener-represented rate stopped at `u` is Gaussian under `Q^B`
  with mean shifted by the accumulated covariance rate `d·⟪f stopped at u, h⟫` and variance
  unchanged (`hasLaw_numeraireMeasure_wienerIntegralLp`), and its mean form is the integrated
  eq. 6.13 (`integral_numeraireMeasure_wienerIntegralLp`). (iv) The normalization hypothesis
  is satisfiable as a theorem (the lemma `exists_numeraireMeasure_wienerIntegralLp_hnorm`,
  removed 2026-12-15 when the drift-rule API started reading the numéraire measure at the
  defined `wienerNumeraireB0` — see the 2026-12-15 section above), and at the
  bank account against the unit-paying bond it is discharged: under the library's `T`-forward
  measure of a Wiener-represented bank account the stopped rate is Gaussian with mean
  `x₀ − d·c_A·⟪f stopped at u, g_A⟫` and variance unchanged
  (`hasLaw_forwardMeasure_wienerIntegralLp_stopped`). The real-rate law
  `realRate_hasLaw_realMeasure` (`Models/Rates/JarrowYildirimDynamics`) is proved from that
  theorem at `m_A = ⟪g,g⟫/2`, `c_A = −1`, `u = T` (`stoppedKernel_self`). The stopped kernel
  `stoppedKernel` was `truncKernel`; the deterministic embedding `coeFn_detEmbed` now lives in
  `Probability/Brownian/Wiener/WienerIntegralIto`. The one-time law
  `hasLaw_forwardMeasure_wienerIntegralLp` (`Pricing/WienerIntegralForwardMeasure`) hypothesizes
  the prior law of the rate; that one-time statement is not derived from the statements here;
  the constant-`λ` law `wienerIntegralLp_hasLaw_girsanov`
  (`Probability/Brownian/Girsanov/WienerIntegralGirsanov`) is not derived from them. Not proved:
  the general Itô-process form with adapted coefficients, multi-dimensional drivers, and
  past-horizon statements (the Girsanov density lives at `T`). Axioms-clean, `full`.

### Schwartz–Smith two-factor commodity model (2026-12-06)

`mf-schwartz-smith-two-factor` (benchmarks/commodities.json), module
`MathFinLib/Models/Forwards/SchwartzSmith.lean`, with the independence of Wiener integrals against
independent motions in `MathFinLib/Probability/Brownian/Wiener/WienerIntegralIndep.lean`. One `full`
entry. For the constant-parameter Schwartz–Smith model (the λ_χ = 0 slice of the risk-neutral
two-factor parameterization: the χ forcing is zero; κ > 0, ρ² ≤ 1, two independent
pre-Brownian motions, the short-term deviation `schwartzSmithChi` carried as
`HullWhite.shortRate` at zero forcing and the equilibrium level `schwartzSmithXi` a drifted
two-Brownian sum), proved with theorem names: the Gaussian laws of both factors and of the log
spot `schwartzSmithLogSpot_hasLaw` (mean `schwartzSmithLogSpot_mean`; total variance
`schwartzSmithLogSpot_variance`); the factor covariance `schwartzSmithChiXi_covariance`; joint
Gaussianity `schwartzSmithChiXi_hasGaussianLaw`; the expected spot `schwartzSmithExpectedSpot`;
the spot mean `schwartzSmithSpotMean` and its identity with `E[S_T]`
`schwartzSmithSpotMean_eq_integral`; its logarithm `log_schwartzSmithSpotMean` and the long-run
intercept of `ln E[S_T] - nu T - sigma_xi^2 T / 2`, `log_schwartzSmithSpotMean_detrended_tendsto`;
the log-spot mean on real time `schwartzSmithLogSpotMean` (all of `R`; integral identity
`schwartzSmithLogSpot_mean` at `t >= 0`) and the Gibson–Schwartz drift reading
`schwartzSmithGsDrift` (the derivative of `t ↦ E[ln S_t]` at every `t > 0`). The covariance and the
log-spot variance are written through `vasicekBondB κ t = (1 − e^{−κt})/κ`; the kernel is
`ouKernel` (`Probability/Brownian/Wiener/OUKernel.lean`), and the lemmas `ouKernelLp_integral_sq` and
`norm_ouKernelLp_sq` in `VasicekSDEGaussian.lean` give its norm. The zero-rate market corollary is proved:
`schwartzSmithMarket` is the one-date market on the log-spot law, `schwartzSmithMarket_isPricingMeasure`
proves that law a pricing measure, and `schwartzSmithFuturesPrice` is defined as that
`Market.price` (listed in `trunk.toml` prices), with `schwartzSmithFuturesPrice_eq_spotMean`
its closed form — the spot mean — under the pricing measure. Not proved: options on
futures and the stochastic-convenience-yield SDE system; that `E[S_T]` is the quoted futures
price (cost of carry) is the textbook identification, not proved (disclosed in the corpus
`formalization_scope`) — what is proved is the market half, the `Market.price` of the spot
delivery under a pricing measure at zero rate. The one-date model sets its initial
quote to the Gaussian spot mean and has trivial information before delivery. The 2000 paper was not read; the closed forms are
checked against Binkowski et al. (2021).

### The ends of the one-factor family and the risk-neutral probability shift (2026-12-06)

One `full` entry in `benchmarks/credit.json`
(`mf-one-factor-ends-pd-shift`), the module `MathFinLib/Risk/Credit/OneFactorEnds.lean` (twelve
pointwise limit theorems, all axiom-clean over `propext`, `Classical.choice`, `Quot.sound`) and
the probability shift, which lives with `kmvPD` in `Models/Credit/KMVMerton.lean` (and its event
form in `Models/BlackScholes/PricingFromBrownian.lean`). The entry's snippet conjoins all
fourteen statements. The six `asrfQuantile` limits are corollaries of the `oneFactorPD` ones
through `asrfQuantile_eq_oneFactorPD`. What is proved, by theorem name:

* The independence end `rho -> 0`: `oneFactorPD_tendsto_rho_zero`,
  `asrfQuantile_tendsto_rho_zero` — both objects tend to the constant `pi`, each at every
  value of its free parameter (the factor value `f`, respectively the confidence `alpha`),
  within `rho >= 0` (`sqrt rho` is junk below `0`); both statements carry `pi in (0, 1)`. All
  limits are pointwise limits of the functions; no law of the loss is stated.
* The perfect-correlation end `rho -> 1` from the left: `oneFactorPD_tendsto_rho_one_lt`,
  `oneFactorPD_tendsto_rho_one_gt`, `oneFactorPD_tendsto_rho_one_eq` — the conditional default
  probability tends to `1`, `0`, `1/2` on, respectively, `f < PhiInv pi`, `f > PhiInv pi`,
  `f = PhiInv pi`; `asrfQuantile_tendsto_rho_one_lt`, `asrfQuantile_tendsto_rho_one_gt`,
  `asrfQuantile_tendsto_rho_one_eq` — the quantile tends to `1`, `0`, `1/2` on, respectively,
  `1 - alpha < pi`, `pi + alpha < 1`, `pi + alpha = 1` — the upper and lower limits carry
  `pi, alpha in (0, 1)`, the boundary limit `alpha in (0, 1)` with `pi + alpha = 1`.
* The default-probability ends: `oneFactorPD_tendsto_pi_zero`, `oneFactorPD_tendsto_pi_one`,
  `asrfQuantile_tendsto_pi_zero`, `asrfQuantile_tendsto_pi_one` — collapse to `0` and `1` at
  every `rho < 1`.
* The risk-neutral probability shift (Vasicek 2002, eq. (6)): `kmvPD_eq_shift` —
  `kmvPD V0 F r sigma T = Phi(PhiInv(kmvPD V0 F m sigma T) + (m - r) sqrt(T)/sigma)` — and
  `kmvPD_eq_shift_of_physicalDefault`, its event form under a pre-Brownian measure.

Not proved: the large-pool loss distribution function `F(x; p, rho)` of Vasicek's eq. (5)
itself and its symmetry identity — those are separate rows (the large-pool loss law), and the
paper's `lambda rho_M` form of the shift is connected to `(m - r) sqrt(T)/sigma` only through
the drift relation `m - r = lambda rho_M sigma`, stated in the docstring, not derived.

### Reflected Ornstein–Uhlenbeck process, half-normal law (2026-12-10)

One `full` entry, `bm-reflected-ou-half-normal` (`benchmarks/brownian_motion.json`). For
`ν, G > 0` and a Brownian motion `B` with continuous paths and measurable sections, the unique
path-by-path solution on `[0, H]` of `x = Γ(−ν ∫ x + G (B − B₀))`, the Skorokhod map `Γ` at the
zero floor, started at `0`, has at each `t ≤ H` the law `(gaussianReal 0 v).map abs` of
`|N(0, v)|`, `v = G² (1 − e^{−2νt}) / (2ν)`
(`MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw`, `reflectedOU_hasLaw` for any pathwise
solution). The pieces are new objects of the library: the Skorokhod map with the running-maximum
regulator, its uniqueness and its `2`-Lipschitz bound in the supremum norm (`Reflected/Skorokhod`);
the reflected Picard map and its unique fixed point (`Reflected/ReflectedODE`); the Wiener integral
of a `C¹` kernel as a pathwise integration by parts (`Wiener/WienerIntegralByParts`) and the
cut-off kernels over one horizon (`Wiener/WienerIntegralCut`); the time reversal of a Brownian
motion (`Reflected/BrownianDrawup`). Ported from Anoop R. Menon's MindFormal (see `docs/sources.md`).

Not proved: the reflected SDE with a state-dependent (Lipschitz) diffusion
(`thm:reflected-sde-solution`, still on the frontier), floors other than `0` and caps, several
coordinates, adaptedness to a filtration, and the statement for the whole process at once. The
equation is solved path by path with additive noise; it is not an instance of an SDE existence
theorem.

### Doob's Lᵖ maximal inequality in continuous time (2026-12-03)

Two `full` entries. `cm-doob-lp-right-continuous` (`benchmarks/continuous_martingales.json`)
states Doob's Lᵖ inequality for a non-negative submartingale with right-continuous paths,
indexed by any second-countable linear order: up to a time `T`
(`MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le`) and over all times
(`MeasureTheory.Submartingale.lintegral_iSup_rpow_le`), both as lower integrals with no
integrability hypothesis. The proof is Anoop R. Menon's, from MindFormal, ported in
`MathFinLib/Probability/Martingales/DoobLp.lean`. Its martingale forms are the two statements
BrownianMotion's `StochasticIntegral/DoobLp` leaves `sorry`
(`MeasureTheory.Martingale.lintegral_iSup_le_enorm_rpow_le`,
`MeasureTheory.Martingale.lintegral_iSup_enorm_rpow_le`). The discrete inequality
`MeasureTheory.maximal_ineq_Lp` (entry `mart-thm-2.4.6`) is now its case `ι = ℕ`, and the
`Lᵖ` dominator of `LpDominator` its all-time case; the discrete module's own layer-cake proof
is gone. `bm-doob-maximal-continuous` (`benchmarks/brownian_motion.json`) proves
`E[sup_{s ≤ t} |B_s|²] ≤ 4t` for a filtered pre-Brownian motion with continuous paths
(`ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le`); the continuity of the
paths is a hypothesis. Axiom-clean.

### Martingale duality of the Snell envelope (2026-12-02)

One `full` entry, `mf-snell-duality` (`MathFinLib/Probability/Discrete/SnellDuality.lean`). Weak
duality (`stoppingValue_le_integral_sup_sub`): for an adapted integrable reward `Z` with horizon
`N`, every martingale `M` of the same filtration with `M 0 = 0` bounds the stopping value by
`E[max_{k≤N} (Z_k − M_k)]`. The proof uses the optional-stopping expectation `∫ M_τ = 0`
(`MeasureTheory.Martingale.integral_stoppedValue_eq_zero`) and dominates pathwise by the finite
maximum. The duality as one statement (`isLeast_integral_sup_sub`): the stopping value is the least
`E[max_{k≤N} (Z_k − M_k)]` over martingales with `M 0 = 0`, attained at the martingale part of the
Doob decomposition of the Snell envelope `U`, recentred at `0`, where the bound is exact,
`E[max_{k≤N} (Z_k − (M_k − M_0))] = E[U_0]`; `stoppingValue_eq_integral_snellEnvelope` reads
`E[U_0]` as the value. The pathwise step is the
compensator's nonincrease, recorded in `SnellDoobDecomposition.lean`. The corollary
`stoppingValue_le_integral_sup` (the zero martingale) bounds the value by the expected running
maximum of the reward. Not proved: the Andersen–Broadie inner-simulation estimator of the dual
martingale (Calculation 19.6 of the source) and any continuous-time form.

### The survival model, the net premium reserve recursion and Panjer's recursion (2026-12-10)

Fourteen `full` entries, in `MathFinLib/Insurance/`. The survival model is one object:
`SurvivalModel.lean` (the lifetime and its conditional survival `survive`),
`SurvivalRelations.lean`, `LifeExpectancy.lean` and `SurvivalForce.lean` (the force of mortality
`−(log S)'` of the lifetime, joined to the deterministic calculus of `Mortality.lean`). They deliver
the blueprint node `thm:survival-model`, tagged on `MathFinLib.survive_eq_exp_neg_integral_force`;
the statements follow Yosuke Ito's AFP entry `Survival_Model` and the proofs are written from the
mathematics (`docs/sources.md`).

* `mf-survival-multiplicative-law`, `mf-deferred-mortality-probability`: `(s+t)pₓ = ₛpₓ · tp_{x+s}`
  and `f|t qₓ = f pₓ · t q_{x+f}`, with no hypothesis beyond measurability.
* `mf-curtate-lifetime-tail`, `mf-curtate-lifetime-mass`: for a lifetime without atoms, the curtate
  future lifetime `K(x) = ⌊X − x⌋` has `P(K(x) ≥ k | X > x) = kpₓ` and mass `kpₓ · q_{x+k}`. The masses
  sum to one (`hasSum_cond_curtate`, in the module, not a separate entry).
* `mf-complete-expectation-integral`, `mf-temporary-complete-expectation`,
  `mf-curtate-expectation-series`: `e̊ₓ = ∫₀^∞ tpₓ dt` and `e̊_{x:n} = ∫₀ⁿ tpₓ dt` by the layer-cake
  formula, and `eₓ = ∑_{k≥1} kpₓ` by dominated convergence; integrability of the future (curtate)
  lifetime is a hypothesis for the two untruncated forms.
* `mf-survival-exp-neg-integral-force`, `mf-force-of-mortality-hazard-rate`: `tpₓ = exp(−∫ₓ^{x+t} μ)`
  for the force `μ = −(log S)'` of the lifetime under regularity assumptions on `S`, and the force of
  a lifetime with hazard rate `h` is `h`.
* `mf-net-reserve-recursion` (`PolicyReserve.lean`): the discrete Thiele recursion
  `(ₖV + πₖ)(1+i) = q_{x+k} bₖ + p_{x+k} ₖ₊₁V` for the prospective net reserve of an `n`-year policy.
  The continuous equation stays `mf-thiele-reserve-ode`. Node `thm:thiele-reserve` is unchanged.
* `mf-panjer-recursion`, `mf-compound-poisson-recursion` (`PanjerRecursion.lean`): Panjer's
  recursion for the compound mass function `∑ₙ pₙ f^{*n}(s)` of a claim count in the `(a,b,0)` class
  by generating functions in `PowerSeries`, and its Poisson case.
* `mf-panjer-aggregate-loss-law`, `mf-compound-poisson-aggregate-law` (same module), node
  `thm:panjer-recursion`, tagged on `MathFinLib.measureReal_compoundSum_panjer`: the compound mass
  function is the law of the library's `compoundSum` for every `s` (`measureReal_compoundSum_eq`: the
  count conditioned on, and the law of `n` independent claims as the coefficient of `Xˢ` in `Fⁿ`),
  so Panjer's recursion holds for the law of the aggregate loss, and for `IsCompoundPoisson`.
* `mf-compound-poisson-mean-of-mass-function` (same module), node `thm:panjer-mean`, tagged on
  `MathFinLib.hasSum_mul_measureReal_compoundSum_poisson`: in the compound Poisson model with integrable
  claims in `ℕ` of no size `0`, `𝔼[∑_{i<N} Xᵢ] = ∑ₛ s P(∑_{i<N} Xᵢ = s)`. The compound Poisson recursion
  `s g(s) = Λ ∑_{j=1}^{s} j f(j) g(s − j)` summed over `s` is a Cauchy product, so the series is
  `Λ 𝔼[X₀]` (`hasSum_mul_of_recursion`); Wald's identity (`IsCompoundPoisson.integral_compoundSum`,
  `thm:compound-poisson-wald`) identifies it with `𝔼[S]`. It joins `thm:panjer-recursion` to
  `thm:compound-poisson-wald`. Mean only; positive integer claims only.

Not proved: the life-table layer of general `lₓ, eₓ` tables (issue #117); for Panjer, claim sizes
with `f(0) > 0` (a separate argument), and the binomial and negative binomial instances of the
`(a,b,0)` class (only Poisson is proved). The Panjer statements take a measurable count and
measurable claims in `ℕ` almost surely. The curtate results assume a lifetime without atoms.

### The aggregate claims' mean and variance (2026-12-02)

One `full` entry, `mf-aggregate-claims` (`MathFinLib/Insurance/AggregateClaims.lean`). It delivers
the blueprint node `thm:cramer-lundberg-claims`, tagged on
`MathFinLib.integral_compoundSum_of_poissonCount`. For a Poisson(`λ·t`) claim count `N` independent
of i.i.d. claim sizes whose moment generating function is finite near `0`, the aggregate claims
`∑_{i<N} Xᵢ` have mean `λt·𝔼[X₀]` (`integral_compoundSum_of_poissonCount`) and variance
`λt·𝔼[X₀²]` (`variance_compoundSum_of_poissonCount`). Both are read off the compound-Poisson
cumulant generating function `λ(M(θ) − 1)` at the origin (Mathlib's `deriv_cgf_zero` and
`variance_tilted_mul` at `0`). The exponential-moment hypothesis is stronger than the moments
need (`𝔼|X₀| < ∞` and `𝔼[X₀²] < ∞` suffice); the weaker forms are not formalized. Not proved: the
compensated claims process `S_t − λμ₁t` as a martingale of the count's filtration, which needs
the counting process's independent increments (`PoissonCounting.map_count_eq_poissonMeasure` is
the one-time marginal law only); it is the frontier node `thm:compensated-claims-martingale`.

### Jarrow–Yildirim: the identification and the real-rate drift shift (2026-12-02)

One `full` entry, `mf-jy-inflation-identification` (`MathFinLib/Models/Rates/JarrowYildirimDynamics.lean`).
Both statements are one-time laws at a horizon `S` on one pre-Brownian motion, not the SDE
statements of eq. (17.9).

* The real-rate mean shift (`realRate_hasLaw_realMeasure`): under `Qʳ`, the `S`-forward measure
  of the reciprocal of the normalized index-driver exponential
  (`hasLaw_forwardMeasure_wienerIntegralLp`), the real rate `m + σ_r·∫f dB` keeps its variance
  and its mean shifts by `σ_r·⟪f, g⟫`, which is `ρ_{rI}σ_rσ_I·S` under the hypothesis
  `⟪f, g⟫ = ρ_{rI}σ_I·S`. The hypothesis does not bound `|ρ_{rI}| ≤ 1`.
* The identification (`indexLinkedBond_realCurve_price`), the `hident` of
  `ZCSwap.forwardIndex_eq` and `breakeven_eq`, holds by construction: the index is defined as
  `I = I₀·ε·Bⁿ/Bʳ` (`jyIndexTerminal`), `Qʳ` is the forward measure of `1/ε`, and
  `𝔼^{Qn}[I/Bⁿ] = I₀·𝔼^{Qʳ}[1/Bʳ]` is `forwardMeasure_price`. `Bⁿ` and `Bʳ` are arbitrary account
  terminals; `Bʳ` is not tied to a real short rate. The corollaries
  `forwardIndex_eq_of_realCurve_price` and `breakeven_eq_of_realCurve_price` run eqs. (17.6) and
  (17.7) without the hypothesis.

Not proved: the drift `−ρ_{rI}σ_rσ_I` per unit time at every `t`, the Itô product rule on
`I·Pʳ(t,T)` with two correlated drivers, the martingale property of the exchange rate in `t`, the
forward-index martingale with `V(0,T)`, and the exact year-on-year caplet. These stay under the
frontier node `thm:jarrow-yildirim-index-sde`, whose `core` lists the entry.

### The pricing-kernel gap (2026-12-02)

One `full` entry, `mf-inflation-two-measures` (`MathFinLib/Models/Rates/Inflation.lean`), the
library-measure form of Bagaria ch. 17's remark after eq. 17.7 (p. 293). For any base measure
`Q`, a positive measurable numéraire terminal `B` with `0 < 𝔼^Q[1/B]` and any payoff `X`,
`forwardMeasure_mean_eq_add_kernelGap` proves
`𝔼^{Q^T}[X] = 𝔼^Q[X] + (𝔼^Q[X/B] − 𝔼^Q[1/B]·𝔼^Q[X]) / 𝔼^Q[1/B]`, where `Q^T` is
`MathFinLib.forwardMeasure Q B`, of density `(1/B)/𝔼[1/B]`. The proof is
`MathFinLib.forwardMeasure_price` and field algebra, with no integrability hypothesis. The numerator
is the covariance `Cov^Q(1/B, X)` only when `Q` is a probability measure and `1/B` and `X` are
square-integrable, which `forwardMeasure_mean_eq_add_cov` states (entry
`mf-inflation-kernel-gap-covariance`); the identity itself carries no covariance. Not proved here: the chapter's
eq. 17.8 (its unconditional form is `MathFinLib.Inflation.JarrowYildirim.jyYoyForward_eq_bondRatio`;
the conditional form is open). The chapter folds two numéraire changes into one kernel; the
library states the identity per change of numéraire.

### Currency and equity swaps at inception (2026-12-02)

One `full` entry in `benchmarks/interest_rates.json` (`mf-currency-equity-swaps`).

- **`mf-currency-equity-swaps`** (MathFinLib/Models/Forwards/CurrencyEquitySwaps.lean): the entry's
  theorems are `market_currencySwapForwards_price_zero` — in a finite-state market pricing the
  domestic bond at `zcbPrice r_d 0 (T i)` and the forward claim on the foreign unit at
  `S · zcbPrice r_f 0 (T i)` on `T 0, …, T (n − 1)`, the unweighted strip of forwards paying
  the foreign spot less the parity forward `fxForward S r_d r_f (T i)` is worth zero
  (`market_covered_interest_parity` at each date, `Contract.value_payFlows` linearity) — and
  `market_equitySwap_zero_at_reset` (the single-period total-return reset, using the given
  index-claim price at the nonzero normalization and the par-floater identity). The module also proves the value identity and Hull's two routes: the fixed-for-fixed swap on unit
  foreign principal and domestic principal at spot is worth
  `S · B_f − S · B_d` (`currencySwapValue`) and worth zero exactly when the two domestic values
  agree (`currencySwapValue_eq_zero_iff`, the `zcbPrice` instance
  `currencySwapValue_zcb_eq_zero_iff`); converting each foreign payment at the parity forward
  and discounting domestically equals discounting on the foreign curve and converting at spot
  (`currencySwapForwardRoute_eq_bondRoute`); at par coupons on both curves the swap is worth
  zero for every spot (`currencySwapValue_par_eq_zero`). Cited:
  Hull ch. 7 (the forward-rate and bond routes, Examples 7.2 and 7.3),
  Hull ch. 34 §34.4, Bagaria Def. 7.27. Disclosed out of scope: the value-identity and
  route-agreement results are algebra on deterministic discount curves (any spot, no
  state-space assumption), with coupon schedules carrying the principal at `T n`, one daycount
  and one schedule shared by both legs; the forwards-schedule theorem additionally assumes a
  finite state space whose market prices each bond at its curve value; the equity result is
  single-period (one reset) and carries no finiteness or determinism restriction; the
  cross-currency basis is not modeled. Axioms-clean, `full`.

### CRR cash-or-nothing call convergence (2026-12-01)

One `full` entry, `mf-crr-bs-digital-convergence` (`MathFinLib/Models/Binomial/CRRDigital.lean`),
contributed by Adam Benenson. The CRR price of a unit cash-or-nothing call with strict exercise
`S_T > K` tends to `e^{−rT} Φ(d₂)`. The spot, strike, volatility and maturity are positive, and
every tree with at least one step is assumed arbitrage-free; that holds for every `n > 0` when
`|r|√T < σ` (`binomialNoArb_crr`), a sufficient condition, not a necessary one. The
nondegenerate limiting Gaussian assigns zero mass to the boundary of the log-return exercise
half-line, so the portmanteau theorem gives convergence of the exercise probabilities, and the
Black–Scholes cash-or-nothing formula identifies the discounted limit.

### Recovery non-identifiability and the piecewise-constant hazard curve (2026-12-01)

One `full` entry, `mf-hazard-curve-bootstrap` (`MathFinLib/Models/Credit/HazardBootstrap.lean`). Two
flat hazard curves carry the same CDS fair spread at tenor `T > 0` iff
`lam1 * (1 - R1) = lam2 * (1 - R2)` (`cdsFairSpreadTV_flat_eq_iff`, a corollary of the credit
triangle `Cox.cdsFairSpreadTV_const`), and an admissible flat pair (`0 < lam1`, `R1 < 1`) with
`lam1 ≠ lam2` and `lam1 * (1 - R1) ≤ lam2` has a distinct admissible mate at the same spread
(`exists_cdsFlatPair_distinct`); the remark's example, 2% at 40% against 3% at 60%, is an
instance (`cdsFairSpreadTV_twoRecoveryPairs_eq`; Bagaria ch. 16 after Calculation 16.6, Hull
eq. 24.2). For a hazard equal to `lam i` between the quoted maturities `t i` and `t (i+1)` of a
grid with `t 0 = 0`, the cumulative hazard at a quoted maturity is the running sum of segment
hazards (`cumHazard_piecewise_const`), the survival factorises over the segments
(`survivalFromIntensity_piecewise_const`, through `survival_product_eq_exp_sum`), the segment recursion is
multiplicative (`survivalFromIntensity_segment_mul`), and a segment's forward default probability is the
survival at its start times the flat segment probability (`defaultProb_segment_eq`; Bagaria
§16.4); a two-rate curve satisfies the segment hypotheses (`survivalFromIntensity_twoSegments`). Not
proved: the repricing bootstrap (each segment solved from a quoted spread, transcendental in the
segment hazard even at a zero rate), the payment-convention error of Calculation 16.6, and the
average-hazard comparison on a non-flat curve.

### The OU semigroup (2026-12-01)

One `full` entry, `mf-ou-semigroup` (`MathFinLib/Probability/Brownian/SDE/OUSemigroup.lean`,
`OUSemigroupGenerator.lean`, `OUDynkin.lean`). The semigroup `P_t f(x)` of the Ornstein–Uhlenbeck equation
`dX = −κX dt + σ dW` is defined as the heat flow `feynmanU` at variance `σ²(1 − e^{−2κt})/(2κ)`
centred at `e^{−κt}·x`; it equals `𝔼[f(X)]` for any `X` carrying that Gaussian law
(`ouSemigroup_eq_expectation_of_hasLaw`). No OU process is constructed: the join to a process is
the Vasicek short rate at a fixed time (below). For a bounded measurable `f` and all nonnegative times it
composes, `P_{t+s} f = P_s (P_t f)` (`ouSemigroup_comp`, proposition 3.5). For bounded continuous
`f` and `t > 0` it is
differentiable in `t` and `x` and solves the backward equation
`∂_t P_t f = −κx·∂_x P_t f + (σ²/2)·∂²_x P_t f` (`ouSemigroup_backward_eq`, the heat equation
`feynmanU_heat_equation` in moving coordinates; proposition 3.6). For `f ∈ C²_b`,
`∂_t P_t f = P_t (Lf)` and `L P_t f = P_t (Lf)` (`ouSemigroup_deriv_eq_generator`,
`ouSemigroup_commute`). The module also has the identity at `t = 0`, the contraction, the first
two moments and their differential equations, `P_t f(x) → f(x)` as `t → 0⁺` for `f` bounded with
a bounded derivative, and the generator on monomials, `L xⁿ = −nκ·xⁿ + (σ²/2)·n(n−1)·xⁿ⁻²`
(`eval_ouGen_X_pow`). The bridge to the Vasicek model is the `full` entry
`mf-vasicek-ou-semigroup` (`MathFinLib/Models/Rates/VasicekOUSemigroup.lean`): `ouVar` is
`vasicekSDEVariance`
(`ouVar_eq_vasicekSDEVariance`), and for the Vasicek short rate `r_T`,
`𝔼[f(r_T − θ)] = ouSemigroup f σ κ T (r₀ − θ)` for continuous `f`
(`integral_vasicekShortRate_eq_ouSemigroup`).

For [Bagaria's Proposition 3.6](https://www.sarthakbagaria.com/notes/derivativepricing/generator/),
if the difference quotients of a bounded continuous function tend uniformly to `g`,
the contraction bound gives uniform convergence of the quotients of `P_t f` to `P_t g`.
Evaluating at a point identifies the time derivative. For `C²_b` functions a separate
Gaussian argument proves the pointwise limit at zero and Dynkin's formula in expectation
for fixed times. The drift term can grow linearly, so this last result asserts no uniform
convergence or stopping-time formula.

### The CDS on its grid: the accrual convention, CS01 and jump to default (2026-12-01)

One `full` entry, `mf-cds-grid-accrual-cs01` (`MathFinLib/Models/Credit/DefaultTimeAccrual.lean`):
the half-period accrual convention of Bagaria ch. 16, Calc. 16.3 on the CDS payment grid. The
snippet conjoins five results. The accrual leg `cdsAccrualLeg` pays `s · (tᵢ₊₁ − tᵢ)/2` times the
default indicator's jump over each period and is worth `s · cdsAccrualGrid`
(`value_cdsAccrualLeg`); the exact stub `s · (τ − tᵢ)` is not a fixed-observation payoff in the
contract tower, so the convention is the printed one. The premium leg with the convention is
worth `s` times the grid risky annuity `cdsAnnuityGrid + cdsAccrualGrid`
(`value_cdsPremiumLegAccrual`). The buyer's value is `(1 − R) · losses − s · risky annuity`
(`value_cdsBuyerAccrual`), zero exactly at the accrual-grid par spread when the risky annuity is
nonzero (`value_cdsBuyerAccrual_eq_zero_iff`); the values at spreads `s'` and `s` differ by
`(s − s')` times the risky annuity (`value_cdsBuyerAccrual_sub`), so CS01 (Def. 16.8) is that
finite difference at `Δ = 1/10000`; and for a nonzero risky annuity a contract struck at `K` is
worth `(par − K) · risky annuity` (`value_cdsBuyerAccrual_mark`, the grid form of eq. (16.6)).
Jump to default (Def. 16.9): the protection paid at an immediate default is worth `(1 − R) · D 0`
(`value_cdsProtectionAtDefault_immediate`), and that less the marked value is
`(1 − R)(D 0 − losses) + s · risky annuity`
(`value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual`). Under the
Cox default time the hypotheses are discharged (`value_cdsBuyerAccrual_coxDefaultTime`). The
explicit loss and annuity bounds live in `DefaultTimeMesh`
(`abs_cdsLossesGrid_sub_le`, `abs_cdsAnnuityGrid_sub_le`), and the accrual bound
`abs_cdsAccrualGrid_le` remains in `DefaultTimeAccrual`; these are not in the entry's statement.
The deterministic annuity quadrature bound uses `|r + h(z)| exp(-r*z) S(z) <= K`, retaining
rate-hazard cancellation for signed `h`. The CDS interpretation uses a valid nonnegative hazard.
The existing mesh
convergence witnesses now follow from these explicit bounds and compact boundedness,
including a zero horizon. The unused `exists_oscillation_le` wrapper was removed; direct
users can use Mathlib's uniform continuity on compact sets. Not proved: the exact `τ`-dated accrual, the leading constant `rδ/2` of
eq. (16.5), protection paid at `τ` combined with the accrual premium, and the index-level
intrinsic-spread rows.

### The finite-pool law and the variance decomposition (2026-12-09)

One `full` entry, `mf-finite-pool-law` (`MathFinLib/Risk/Credit/FinitePool.lean`, beside
`VasicekIRB.lean` and `BernoulliMixture.lean`). The module derives, for the one-factor Gaussian
threshold model at any fixed pool size `m`: the exact law of the loss fraction —
`P[L_m = k/m] = m.choose k · ∫ p(x)^k (1 − p(x))^(m−k) dN(0,1)(x)` with
`p = oneFactorPD π ρ` (`oneFactor_measureReal_lossFraction_eq_choose_integral_pow`; given the
factor the defaults are binomial, and the law integrates the binomial over the factor); the
variance decomposition `Var[L_m] = Var[p(F)] + (∫ p (1 − p) dN(0,1)) / m`
(`variance_oneFactorLossFraction_eq_add`, the systematic term plus the granularity term); and
the granularity limit `Var[L_m] → Var[p(F)]` as `m → ∞`
(`tendsto_variance_oneFactorLossFraction`). The law and the variance are proved for any Bernoulli
mixture (`measureReal_card_default_eq_choose_integral_pow`, from the binomial count law, and
`variance_defaultFraction_eq_add`, from the default covariance), and the one-factor model is one
(`oneFactor_bernoulliMixture`). No constraint on `π` is needed: the statements
are about the model's threshold, whatever `π` encodes. Not proved: the Vasicek (2002) large-pool
limiting law itself in its CDF form (the substrate's `measureReal_oneFactorPD_le`, proved
directly from the normality of `-F`; the almost-sure limit `tendsto_oneFactorLossFraction_ae`
is a separate substrate theorem), the third and higher moments of `L_m`, and percentiles of the
finite-pool law (van der Burgt's §3.2). The printed equations of Vasicek
(2002) were not consulted; the mixture form was verified against the van der Burgt preprint
(2026) — his eq. (4) prints the cumulative form as the pre-limit expression under the `lim`,
the closed form being the large-pool limit, and the theorem is that expression's atom — and his
eq. (9).

### Merton calibration: unique recovery and derived equity volatility (2026-12-10)

Two `full` entries extend the existing Merton market and calibration reduction.
`mf-merton-two-equation-calibration` identifies exactly one positive firm value and annualized
firm volatility from a positive equity price and initial relative equity volatility, for
positive debt face and maturity and any real rate. The existing `MertonCalibration.lean`
supplies existence and the exact scalar reduction. `MertonCalibrationUniqueness.lean` proves
that a positive integrating factor makes the residual strictly increasing, using a strict
Gaussian Mills-ratio inequality derived from a positive centered tail second moment. The
proof does not require monotonicity of the unweighted residual. The final theorem calibrates
the actual market price and `equityVolatility` itself.

`mf-merton-equity-dynamics` states the differential of the call value on the firm's assets under the
physical measure, on the whole of `[0, T]`: drift `r E + (m-r) V Phi(d1)` and noise
`equityVolatility * E = sigma_V V Phi(d1)`. The initial value is the equity's market price under the
Girsanov pricing measure. The proof in `MertonEquityDynamics.lean` applies the differential of the call
price along any price with constant volatility (`hasItoDifferential_bsCallPrice`); neither the equity
equation nor the volatility equation is a hypothesis. The counterpart under the pricing measure is also
proved in the module. The calibrated scalar is the initial model coefficient; later relative
equity volatility is state-dependent. Statistical estimation and numerical calibration,
including Hull's worked example, are outside these statements.

### The quanto option on the quanto forward (2026-11-29)

One `full` entry, `mf-quanto-option` (`MathFinLib/Models/BlackScholes/QuantoOption.lean`), next to the
quanto-forward grounding. The quanto call pays `max(S_T − K, 0)` of a foreign asset in domestic
currency; its price is defined as the FX-density-weighted discounted expectation of the payoff
in the joint-Gaussian model of `quantoForward_of_gaussian`, and `quantoOption_of_gaussian` proves
it equals Black's formula on the quanto forward at the volatility `σ_S` alone,
`e^{−r_dom·T}·(F_quanto·Φ(d₁) − K·Φ(d₂))` with `F_quanto = quantoForward S₀ r_dom ρ σ_S σ_FX T`.
The FX density splits into an Esscher factor in the asset driver (shift `c = −ρ σ_FX √T`) and a
mean-one factor in the orthogonal driver; `BSCallHyp.exists_of_physical` (static Girsanov) turns
the Esscher factor into the measure under which the asset carries `BSCallHyp` at the
quanto-adjusted drift, and `bs_dividends_call_formula` prices the payoff there.
`quantoOption_eq_blackOnQuantoForward` restates the closed form with the `d`'s evaluated on the
quanto forward (`quantoBsds_eq_blackOnQuantoForward`). Not proved: the density is posited at one
date, not derived from a pair of exchange-rate dynamics, and the tilt is not identified as the
foreign-to-domestic measure change. One rate `r_dom` serves as drift and discount rate, the
equal-rates case of the source's two-rate §17.2. The exchange rate is quoted domestic per
foreign, which fixes the sign of the adjustment.

### Strike-strip tail bounds (2026-11-29)

One `full` entry, `mf-strike-strip-tail-bounds` (`MathFinLib/Models/ModelFree/StrikeStripTail.lean`):
five theorems about the variance strip's `1/K²` weight, stated on `IsNormalizedCallPrice` and on
a `Market` with unit numéraire.

* `IsNormalizedCallPrice.stripTail_le`: for `A > 0`, the strip's integral over `(A, ∞)` is at
  most `C A / A` (White eq. 15), by antitonicity of the call in the strike.
* `Market.IsPricingMeasure.expectedLogStripTail_le`: for a terminal in `[L, U]` almost surely
  under a pricing measure and `0 < L ≤ κ ≤ A`, the log strip cut at `A` errs by at most the
  market's call price at `A` over `A`; it composes with the `thm:market-carr-madan`
  decomposition.
* `IsNormalizedCallPrice.putRatio_tendsto`: with right derivative `d₀` at `0`,
  `(C K + K − 1)/K → 1 + d₀` as `K → 0⁺`; for a terminal call law, identifying this limit with the atom at zero is a separate step.
* `IsNormalizedCallPrice.putRatioSq_tendsto`: for `C` differentiable on `(0, b)` with derivative
  `D`, `(C K + K − 1)/K² → c/2` as `K → 0⁺` when `(D t + 1)/t → c` (White eq. 16), by
  l'Hôpital. The density interpretation at zero also requires the right-hand density
  limit for the terminal law.
* `IsNormalizedCallPrice.smallStrikeIntegral_diverge`: when `1 + d₀ > 0` and `A > 0`, the strip
  integral over `(a, A]` tends to infinity as `a → 0⁺`.

The supporting lemmas are `integral_Ioi_mul_rpow_neg_two_le`
(`Probability/Analysis/InverseSquareTail.lean`) and
`StripTail.tendsto_const_sub_log`. Not proved: that `1 + d₀` is the mass a terminal law holds at
strike zero, and `c/2` half its density there, when `C` prices a law; White's eq. 17.

### Jensen's inequality for the mixed survival (2026-11-28)

One `full` entry, `mf-mixed-hazard-jensen` (`MathFinLib/Models/Credit/MixedHazardJensen.lean`, with
the measure theory in `MathFinLib/Probability/Analysis/MixingJensen.lean`). Under a probability
mixing law and a horizon `T ≥ 0`, for a random hazard rate `h` with nonnegative sections, jointly
measurable in `(s, ω)`, with paths interval-integrable on `[0, T]` almost surely and integrated
intensity integrable in the mean, `cox_mixingSurvival_ge_meanIntensitySurvival` proves that the
mixed survival `∫⁻ ω, e^(−∫₀ᵀ h s ω) dμ₁` is at least `survivalFromIntensity` of the mean-intensity
hazard (Jensen for `Real.exp` through `ConvexOn.map_integral_le`, with Fubini moving the mean
inside the time integral). `cox_mixingSurvival_gt_or_intensityConst` proves Bagaria's strict
reading (Calc. 16.10) as a dichotomy: the integrated intensity is almost surely its own mean, or
the inequality is strict (`StrictConvexOn.ae_eq_const_or_map_average_lt`).
`cox_mixedSurvival_ge_meanIntensitySurvival` carries the bound to the survival probability of a
Cox default time. Not proved: an unconditional strict inequality, and any bound on the gap.

### Loss-versus-rebalancing for a constant-product pool (2026-11-27)

One `full` entry, `mf-lvr-constant-product` (`MathFinLib/Markets/DeFi/LossVersusRebalancing.lean`),
the loss-versus-rebalancing decomposition of Milionis, Moallemi, Roughgarden and Zhang (2022).
Since 2026-12-24 it is stated for any positive Itô price `P` of a finite Brownian family, with any
drift and a volatility that may be random. The rebalancing strategy is a self-financing portfolio
(`IsRebalancingValue`): it starts at the value of the pool, holds `V'(P)` units of the risky asset and
keeps the rest in cash. For a value function `V` that is C² on `(0, ∞)`, almost surely at every `t ≤ T`
at once, `R_t − V(P_t) = −½∫₀ᵗ σ²P²V''(P) ds` (`IsRebalancingValue.sub_poolValue_eq`), which is not
negative for concave `V` (`IsRebalancingValue.poolValue_le`), and this identity characterizes the value
of the strategy (`isRebalancingValue_iff`), which exists when the price is predictable
(`exists_isRebalancingValue`). The constant-product value and hedge are the library's
static LP objects (`cpPoolValue_eq_lpPortfolioValue`, `cpPoolHedge_eq_reservesX`), and for
`V(P) = 2L√P`: `R_t − V(P_t) = ⅛∫₀ᵗ σ_s² V(P_s) ds` (`IsRebalancingValue.sub_cpPoolValue_eq`), a signed
identity that for `0 ≤ L` reads as a loss of `σ²/8` of pool value per unit time. Not proved: fees (the
paper's Theorem 1), concentrated liquidity, the arbitrageur identification `ARB_T = LVR_T` (Lemma 2,
Appendix A.2), the §5.2 Corollary 1, and any identity with `impermanentLoss`.

### Higher-order Greeks: color, zomma, veta, ultima (2026-11-26)

Four `full` entries in `benchmarks/black_scholes.json`, stated for the Black–Scholes call price
`bsCallFormula K r σ S τ` with `K, σ, S, τ > 0`, in `MathFinLib/Models/BlackScholes/HigherGreeks.lean`.

- **`mf-higher-greeks-color`**: the τ-decay of gamma, `∂/∂τ (∂²V/∂S²) =
  −ϕ(d₁)(1 + (2rτ − d₂σ√τ)·d₁/(σ√τ))/(2Sτσ√τ)` (`hasDerivAt_tau_deriv_deriv_bsCallFormula_S`): one quotient
  rule on the gamma formula through `∂_τ d₁` (`hasDerivAt_bsd1_tau`), carried to the price by
  `hasDerivAt_deriv_param_of_eventually`.
- **`mf-higher-greeks-zomma`**: the sensitivity of gamma to volatility, `∂/∂σ (∂²V/∂S²) =
  ϕ(d₁)(d₁d₂ − 1)/(Sσ²√τ)` (`hasDerivAt_sigma_deriv_deriv_bsCallFormula_S`), through `∂_σ d₁ = −d₂/σ`
  (`hasDerivAt_bsd1_sigma_clean`).
- **`mf-higher-greeks-veta`**: the time-decay of vega, `∂/∂τ (∂V/∂σ) =
  −S·ϕ(d₁)·√τ·(r·d₁/(σ√τ) − (1 + d₁d₂)/(2τ))` (`hasDerivAt_tau_deriv_bsCallFormula_sigma`).
- **`mf-higher-greeks-ultima`**: the sensitivity of volga to volatility, `∂/∂σ (∂²V/∂σ²) =
  −S·ϕ(d₁)·√τ·(d₁d₂(1 − d₁d₂) + d₁² + d₂²)/σ²` (`hasDerivAt_deriv_deriv_bsCallFormula_sigma`).

The names are market conventions, not Hull's. The closed forms match Haug's (2007) brackets as
reproduced on Wikipedia's "Greeks (finance)" page, the secondary source opened. Not proved here:
these higher-order Greeks for the put or with a dividend yield `q` (the first-order Greeks and gamma
are in `PutGreeks.lean` and `DividendsGreeks.lean`), and the σ-sensitivities of vanna and charm.

### APT exact-factor pricing (2026-11-25)

One `full` entry in `benchmarks/portfolio_and_performance.json`.

- **`mf-apt-pricing`** (MathFinLib/Choice/Portfolio/ArbitragePricingTheory.lean): the exact-factor
  no-arbitrage condition `ExactFactorNoArbitrage` and the premia decomposition (the
  exact-factor relation of Ross 1976, introduction, eqs. (2)-(5), footnote 4; his Theorems I and
  II are asymptotic)
  `exists_premia_of_exactFactorNoArbitrage` (`a i = lam₀ + ∑ k ∈ t, lam k * β i k` on a finite
  asset set from finite-dimensional duality), the pricing-measure bridge
  `exactFactorNoArbitrage_of_pricingMeasure` (a `Market.IsPricingMeasure` with a deterministic
  numéraire delivers the condition at the prices of the claims paying each asset), the packaged
  `exists_premia_of_isPricingMeasure`, the intercept corollary `lam0_eq_of_zeroLoadingAsset`,
  and the one-factor CAPM identification `factorPremium_eq_marketPremium` (over
  `CAPM_from_market_equilibrium`): the factor premium is the market excess return and the
  intercept is zero. What is not proved: the noisy and asymptotic APT with idiosyncratic
  residuals, uniqueness of the premia in general (the one-factor CAPM identification above is
  the exception — there the premia are unique). The factor-model identification takes the tangency
  condition as a hypothesis; `capm_of_market_clearing` derives it from market clearing.

### Implied correlation and dispersion (2026-11-26)

One `full` entry in `benchmarks/portfolio_and_performance.json`.

- **`mf-implied-correlation-dispersion`** (MathFinLib/Choice/Portfolio/Dispersion.lean): the
  dispersion identities of an index over its components, read off the equicorrelation quadratic
  form `w ⬝ᵥ (Σ *ᵥ w)` (`def:portfolio-variance`). Proved: the equicorrelated index variance
  `(1 − ρ)·∑ wᵢ²σᵢ² + ρ·(∑ wᵢσᵢ)²` (`indexVar_equicorrelation`), the implied correlation
  `ρ_imp = (V − ∑ wᵢ²σᵢ²)/((∑ wᵢσᵢ)² − ∑ wᵢ²σᵢ²)` with its defining equation
  (`indexVar_impliedCorrelation`), uniqueness of the solve while the squared weighted-volatility
  sum differs from the weighted variance sum (`impliedCorrelation_unique`), and the boundary
  where the two agree: only the diagonal variance is attainable and every parameter fits it
  (`exists_correlation_of_sq_sum_eq`). The Bossu proxy `V/(∑ wᵢσᵢ)²` and its exact
  gap `(1 − ρ)·∑ wᵢ²σᵢ²/(∑ wᵢσᵢ)²` over the common correlation at a nonzero squared
  weighted-volatility sum (`bossuProxy_eq_add_gap`), the proxy sitting between the correlation
  and one at nonnegative weights and volatilities with `ρ ≤ 1` (`bossuProxy_between`), and the
  variance-denominated variant `V/∑ wᵢσᵢ²` as a Jensen lower bound at nonnegative weights
  summing to one, nonnegative volatilities and a nonnegative observed variance
  (`jensenProxy_le_bossuProxy`). The dispersion P&L
  identity `ρ·(∑ wᵢ²σᵢ² − (∑ wᵢσᵢ)²)` (`dispersionPnL_eq`), the flat-weight index variance
  `((1 − ρ)·∑ σᵢ² + ρ·(∑ σᵢ)²)/d²` (`indexVar_equicorrelation_flat_weights`; at an empty index
  both sides read `0`, the right side as the junk `0/0`, disclosed), and the
  correlation swap's floating leg realising the common correlation at index weights whose
  off-diagonal weight mass `(∑ wᵢ)² − ∑ wᵢ²` is nonzero
  (`realisedCorrelation_equicorrelation`). Cited: Jacquier & Slaoui, arXiv:1004.0125 (2010),
  §3.1–§3.2 (the implied correlation, its Bossu proxy, the correlation swap; the proxy originates in
  Bossu, Global Derivatives, May 2006, their reference [1]; the static P&L
  identity is §3.1's decomposition rearranged), with §5.1–§5.4 and Appendix D (the dynamic P&L
  and the weighting schemes) out of scope. Scope: the static, deterministic identities only —
  no stochastic process, expectation or pricing measure. Disclosed out of scope: the dynamic
  P&L decompositions of the source's section 5 (the vega/volga/vanna volatility terms and the
  implied-vs-fair-strike correlation spread under stochastic volatility), the
  vega/gamma/theta-flat weighting strategies, and the realised correlation as a random
  variable. Axioms-clean, `full`.

For nondegenerate dispersion observations, `exists_admissible_impliedCorrelation_iff`
gives the positive-semidefinite fit criterion. With at least two assets the solved
parameter must lie between `−1/(d−1)` and one. `realisedCorrelation_eq_pairAverage`
identifies the unit-diagonal variance ratio with the off-diagonal pair sum divided by its
weight mass. When that mass is nonzero and the normalized weights are nonnegative, this gives
a convex average.

### Gamma swap replication and fair strike (2026-11-28)

One `reduced_core` entry in `benchmarks/jumps_and_variance_swaps.json` (85 entries in that file). The complete strike range and nonzero-rate formula in the source are outside this entry. The
finite-band proof includes both static replication and the Itô floating-leg identity.

- **`mf-gamma-swap-replication`** (MathFinLib/Models/ModelFree/GammaSwap.lean): the gamma swap
  (Jacquier–Slaoui arXiv:1004.0125, section 2) runs on the payoff
  `phi(x) = x log(x/kappa) - x + kappa`, whose convexity `phi'' = 1/K` is the gamma swap's
  strip weight — where the log payoff's Carr–Madan weight is `-1/K^2` (the variance swap's
  strip), the gamma swap's is `1/K`. `gammaSwapPayoff_eq_strip` proves the payoff equals its
  own `1/K`-weighted strip of OTM puts on `[L, kappa]` and calls on `[kappa, U]`, pathwise on
  a positive compact strike range: `phi(kappa) = phi'(kappa) = 0`, so no cash or forward leg
  remains. `Market.IsPricingMeasure.integral_eq_gammaSwap` lifts it to a market with unit
  numeraire: under a pricing measure `Q` with `S_T` in the range almost surely, the expected
  payoff is the market price of that strip (`Market.IsPricingMeasure.integral_eq_carrMadan`
  instantiated at the payoff). `Market.gammaSwapFairStrike` is the normalized strip as
  twice the strip per `kappa * T` — the source's printed
  `K_Gamma = (2e^{2rT}/(T S_0))[integral P/K + integral C/K]` at the zero-rate,
  numeraire-discounted instance where the factor collapses to `2` (reference level in the
  `S_0` slot, compact range) — and `gammaSwapFairStrike_eq_integral` proves
  `2 E_Q[phi(S_T)]/(kappa T)`. For a driftless Itô forward confined throughout the horizon
  to the positive strike band, `gammaSwapFairStrike_eq_weightedVariance` equates that value
  to the expected floating leg. The volatility may be unbounded and there may be several Brownian
  motions. The proof is Itô's formula for the payoff of the forward, whose drift is half the
  floating leg.

  Disclosed out of scope: the unbounded strip, the nonzero-rate factor `e^{2rT}`, the
  mark-to-market formula, the Greeks and the dynamic dispersion decomposition of the source's
  §5 (they need the forward dynamics of `S` and a multi-asset index), and the static
  dispersion decomposition of the source's §3.1. Axioms-clean, `reduced_core`.

### Two-asset binomial tree with correlated moves (2026-11-29)

Entry `mf-correlated-asset-trees` (benchmarks/binomial.json), module
`MathFinLib/Models/Binomial/CorrelatedTree.lean`. The two-asset correlated tree, with the
correlation carried by the joint one-step probabilities, is closed at `full`. The correlated
Bernoulli pair `pairMass q1 q2 rho` has the stated algebraic row and column sums for any real parameters
(`pairMass_marginal_row`, `pairMass_marginal_col`, `pairMass_sum`); for a free joint up mass the
marginals determine the table (`pairMass_unique`). Its move indicators' covariance is `pairCov`
(`pairMass_covariance`), and `rho` is the indicator correlation when `pairSd` is positive. A
pair exists exactly when `pairCov` lies between the comonotone and countermonotone bounds
(`pairMass_nonneg_iff`, the two-point-grid instance of the Frechet-Hoeffding sharp bounds,
recalled as eq. (2) of Tankov, J. Appl. Probab. 48(2) (2011), arXiv:1004.4153); for unequal interior marginals every feasible indicator correlation is strictly below one
(`rho_lt_one_of_pairMass_nonneg`). With a degenerate marginal the covariance scale is zero. On the step-pair paths `pairFlipMeasure`, each asset's own moves are
the one-asset coin-flip law (`pairFlipMeasure_map_fst`, `pairFlipMeasure_map_snd`), the joint
law is the library's generic Markov path measure at `Bool × Bool` with the constant pair
kernel (`pairFlipMeasure_eq_markovPathMeasure`, the two-asset form of the single-asset
identification), each
deflated spot is a pair-filtration martingale (`martingale_pair_discountedSpot1`,
`martingale_pair_discountedSpot2`), the joint law with CRR marginals prices the two-asset
market (`isPricingMeasure_pairFlipMeasure`), and an option on the joint moves is priced at the
discounted sum over the `4^N` step-pair patterns (`integral_comp_pairFlips`,
`price_twoAssetMarket_pay`), the one-step case being the discounted four-cell table
(`twoAssetPrice_oneStep`). Not proved: the five-node Boyle lattice, correlation that varies
across steps, monitoring off the grid, and incompleteness (that distinct `rho` give distinct
prices, and the full set of pricing measures); the i.i.d. pricing measures proved here form a
one-parameter family indexed by the feasible correlation.

### Deterministic funding and the risky annuity

The full entry `mf-continuous-funding-limit` rolls a deterministic unit stream between funding
dates. The discounted gap between the finite roll and the right-endpoint annuity is bounded by
the mesh times the discounted grid losses. For a constant funding rate and continuous strictly
positive intensity the rolls converge to the funded integral, equal to `Cox.cdsAnnuity`.
The integral factorization holds separately for interval-integrable signed intensities.

### The Gaussian short rate solves its SDE, and the bond price satisfies the bond-price SDE

Entries `mf-hull-white-rate-equation` and `mf-gaussian-short-rate-sde`
(`benchmarks/interest_rates.json`), module `MathFinLib/Models/Rates/GaussianShortRateSDE.lean`.
`Rates.gaussRatePath` is the short rate on each continuous path of the Brownian motion, the
deterministic part `HullWhite.deterministic` plus `e^{−κt} ∫₀ᵗ σ e^{κs} dB_s` with the Wiener
integral by parts. It solves `dr = (θ(t) − κ r) dt + σ dB` for a continuous forcing and every real
`κ` (`Rates.isScalarSDESolution_gaussRatePath`), and every solution agrees with it
(`Rates.ae_forall_eq_gaussRatePath`). For `κ > 0` its value at a time is `HullWhite.shortRate` and
its integral over `[0, T]` is `HullWhite.integratedRate`, almost surely
(`Rates.shortRate_ae_eq_gaussRatePath`, `Rates.setIntegral_gaussRatePath_ae_eq_integratedRate`); for
`κ = 0` the integral is `HoLee.bondRate`. The bond price with the discount factor of the solution is
the affine function `HullWhite.bondFormula` of the current rate (`Rates.bondPrice_gaussRatePath`),
and for `κ ≠ 0` it satisfies `dP = r P dt − vasicekBondB κ (T − t) σ P dB`
(`Rates.hasItoDifferential_bondFormula`), with time-dependent forcing; Vasicek is the constant
forcing. The CIR case `dP/P = r dt − B σ √r dB` is not treated.

### Ho–Lee as an HJM model, and the HJM integrability hypotheses derived (2026-12-07)

Entry `mf-hjm-holee-expected-discount` (`benchmarks/interest_rates.json`), modules
`MathFinLib/Models/Rates/HJMDeterministicVol.lean` and `MathFinLib/Models/Rates/HJMHoLee.lean`; the
third snippet of `mf-hjm-expected-discount` cites the first. `HJMModel.integral_discount_eq_of_detVol`
derives the three integrability hypotheses of `integral_discount_eq` from a deterministic volatility
`vol s u ω = σ s u` that is square integrable on `(0,t]²`, plus the joint measurability of the
stochastic term (`measurable_stochTerm` derives it from that of the forward curve and the drift)
and the drift integrability, which stay hypotheses: `𝔼[D(t)] = P(0,t)` from the drift condition, and
`Contracts.value_fixedFlows_hjm_of_detVol` for the coupon bond. `HJM.hoLee` is the Ho–Lee forward
curve `f₀(u) + σ² t (u − t/2) + σ (B_t − B_0)` as an `HJMModel`, every field discharged (the Itô
dynamics through `itoProcessCLM_detEmbed_constKernel`, `(σ ● B)_t = σ (B_t − B_0)`), over a
Brownian motion with continuous paths and a continuous initial curve. On it the drift condition
holds (`hoLee_drift_condition`, `hoLee_starDrift_eq`), `𝔼[D(t)] = exp(−∫₀ᵗ f₀)`
(`hoLee_integral_discount`) and a coupon bond is worth `∑ exp(−∫₀^{tᵢ} f₀) cᵢ`
(`Contracts.value_fixedFlows_hoLee`), with no integrability hypothesis.
`hoLee_integral_discount_eq_shortRate` ties the model to `HoLee.bondPrice_eq`: for the initial
curve `r₀ + ∫₀ᵘ θ − σ²u²/2` of the short-rate model the two bond prices at time `0` are equal, the
short-rate one stated through the Wiener representation `HoLee.bondRate` of `∫₀ᵀ r`. Not proved:
that the HJM short rate `f(t,t)` is the Ho–Lee short rate (an equality of bond prices, not of
processes); random volatility; Vasicek and general affine HJM models.

For the same induced initial curve, `mf-hjm-holee-affine-bond` proves the pathwise price
at every `t ≤ T`. In [HJMHoLee.lean](../MathFinLib/Models/Rates/HJMHoLee.lean),
`HJM.hoLee_bond_affine` gives `P(t,T) = HoLee.bondA (s ↦ θ(t+s)) σ (T−t) · exp(−(T−t) r_t)`.
Here `r_t = f(t,t)` and the bond is defined by the integral of the forward curve.
A conditional expectation representation is outside the scope of this identity.

### The backtest: the binomial count of exceptions and their independence (2026-12-02)

Four `full` entries. `qrm-backtest-exceptions-binomial` proves the binomial count for
independent losses with continuous marginal CDFs. Each day uses its own VaR threshold.
`valueAtRisk_exceptionCount_binomial` derives the daily exceedance probability and transports
independence to these indicators before applying the count law. The tail
probability of the count test is not derived. `qrm-backtest-exceptions-clustering`
(`MathFinLib/Probability/Discrete/ExceptionClustering.lean`) states independence of exceptions at
the level of cylinder probabilities of the two-state path law: the independence benchmark
`MathFinLib.constTransition` factors per day, two chains agree on all cylinders exactly when their
transition laws agree (`MathFinLib.markovPathMeasure_cylinders_eq_iff`, on
`MathFinLib.markovPathMeasure_cylinder`), and the cluster likelihood ratio
(`MathFinLib.clusterLikelihoodRatio_eq_prod`, `MathFinLib.clusterLikelihoodRatio_eq_one_iff`) is
identically 1 precisely when both transition rows equal the specified benchmark law,
assuming full support of the initial and benchmark laws; the chi-square law of the test statistic
is not derived. `qrm-es-splitting-first-fall` (in `MathFinLib/Risk/Backtest.lean`) proves the
fall of expected shortfall at the two-half-bond split at the 95% level:
`MathFinLib.finiteES_two_halves = 258/5 < 80 = finiteES oneQ oneL`
(`MathFinLib.finiteES_two_halves_lt_one_bond`), the window where value-at-risk's subadditivity
already fails (`MathFinLib.DiscreteVaR.finiteVaR_subadditivity_fails`); the general-alpha window
and the monotone fall in the number of names are not derived. Corpus 935 to 939 entries (895 full, from 891).
All four axiom-clean.

### The minimum-variance futures hedge ratio (2026-12-02)

One `full` entry, `mf-futures-hedge-min-var` (`benchmarks/portfolio_and_performance.json`),
in `MathFinLib/Choice/Portfolio/FuturesHedge.lean`. The hedged position `(1, -h)` under `covTwo`
has the quadratic form `w ⬝ᵥ (covTwo *ᵥ w)` quadratic in the hedge ratio (`MathFinLib.dotProduct_mulVec_covTwo_hedged`); the weight
`h* = rho*sigma1/sigma2` minimises it (`MathFinLib.dotProduct_mulVec_covTwo_hedge_min`) at
`sigma1^2 (1 - rho^2)` (`MathFinLib.dotProduct_mulVec_covTwo_hedge_min_eq`), and `h*` is the beta of the
spot change against the futures change (`MathFinLib.hedgeWeight_eq_beta`, on `MathFinLib.beta`). In
the probability shape the quadratic is `Var[Y - h X]` (`MathFinLib.variance_hedged`), minimised
at the regression slope `beta cov[Y, X] Var[X]`
(`MathFinLib.variance_hedged_min_eq_beta`), with minimum `Var Y - Cov^2/Var X`
(`MathFinLib.variance_hedged_min_eq`). This is a different family from the budget-constrained
two-asset minimum of `mf-markowitz-min-var-value` (the spot weight is pinned at 1 and the
futures weight is free). The daily-settlement refinement and tailing the hedge are not
derived. Axiom-clean.

### Kyle single-period equilibrium (2026-11-25)

Entry `mf-kyle-equilibrium` (benchmarks/market_microstructure.json), module
`MathFinLib/Markets/Microstructure/Kyle.lean`.

Proved: in the one-period Kyle model (KyleModel: Gaussian value v ~ N(p0, sigma_v^2), independent
Gaussian noise u ~ N(0, sigma_u^2)), the linear demand x = beta*(v - p0) and linear pricing p = p0 +
lam*(x + u) can form an equilibrium only at beta = sigma_u/sigma_v and lam = sigma_v/(2*sigma_u).
Necessity is kyleEquilibriumCoefficients, which states the best response for the reduced quadratic
payoff (v - p0)*x - lam*x^2; the same conclusion from the expected-profit integral is
kyleEquilibriumCoefficients_of_profit, through the public lemma kyleProfit_integral. The pair itself
satisfying both conditions in the reduced form is existsKyleEquilibrium. In the expected-profit form
(V ~ N(m, tau^2), U ~ N(0, sigma^2) independent, Borel strategies; tau = sigma_v, sigma = sigma_u)
the pair phi(v) = (sigma/tau)(v - m), p(y) = m + tau/(2*sigma)*y is an equilibrium
(kyleEquilibrium_exists): the profit integral E[(v - p(x + U))*x] is (v - m)*x - k*x^2 because E[U]
= 0 (kyleProfit_integral), and efficiency is kyleMarket_isPricingMeasure (date 1, via
kyleMarketEfficiency); the order flow phi(V) + U is kyleFlow (sigma/tau) V U m. The model bundle
behind kyleEquilibrium_exists is built from the laws by a private helper. The market-maker half
(kyleMarketEfficiency) is the bivariate Gaussian projection of v on the order flow, via
BivariateGaussianHyp.conditional_expectation_formula; the informed half (kyleProfit_integral)
reduces the expected profit against the linear rule to the quadratic (v - p0)*x - lam*x^2 because
E[u] = 0; the best response at every signal forces lam > 0 and beta = 1/(2*lam)
(kyleMaxCoefficients); the fixed point gives the coefficients (kyleEquilibriumCoefficients), and the
model bundle is witnessed by independent Gaussian coordinates (kyleModel_prod).
kyleMarket_isPricingMeasure shows that the market maker's price process (p0, then p0 + lam*flow with
the projection slope) is almost surely the conditional-expectation process E[v | order flow] and
that P prices the market whose traded asset is that price (the price process being a P-martingale,
as a step of the proof); kyleEquilibrium_exists takes its efficiency conjunct from it, and the
date-1 case is kyleMarketEfficiency.

Corpus example pins: existence in the expected-profit form with efficiency at the equilibrium slope
(kyleEquilibrium_exists), and necessity of the coefficients from the expected-profit integral
(kyleEquilibriumCoefficients_of_profit, through kyleModel_prod). The other results above, including
kyleEquilibriumCoefficients, kyleProfit_integral, kyleMaxCoefficients, existsKyleEquilibrium,
kyleMarketEfficiency, measurable_kyleFlow and kyleMarket_isPricingMeasure, are module-only results;
every public theorem and lemma of the module is axiom-pinned in MathFinLib/AxiomAudit.lean or
MathFinLib/AxiomAuditGen.lean.

Uniqueness among all Borel demands is the entry `mf-kyle-equilibrium-unique`, below; it covers
pricing rules that are not linear or not anchored at p0. The model with several auctions is the entry
`mf-kyle-sequential`, above; it also gives the posterior variance Sigma_1 = Sigma_0/2 and the
insider's expected profit given the value, (v - p0)^2*sigma_u/(2*sigma_v). Not proved: the
continuous-auction version.

Blueprint node thm:kyle-equilibrium is delivered by kyleEquilibrium_exists (its frontier entry is removed); uniqueness is thm:kyle-equilibrium-unique.

### Uniqueness of the Kyle equilibrium (2026-12-07)

One `full` entry, `mf-kyle-equilibrium-unique` (benchmarks/market_microstructure.json), module
`MathFinLib/Markets/Microstructure/KyleUniqueness.lean`, contributed by Alfredo Garcia (#740). It
solves MF-OP-008.

Proved (`kyleEquilibrium_unique`): for independent `V ~ N(m, τ²)` and `U ~ N(0, σ²)` with
`τ, σ > 0`, if a Borel strategy `φ` maximises `E[(v − p(x + U))·x]` over `x` at every `v` and
`p(φ(V) + U) = E[V | φ(V) + U]` almost surely for a Borel `p`, then `φ(v) = (σ/τ)(v − m)` at every
`v` and the price is `m + (τ/(2σ))(φ(V) + U)` almost surely. The theorem is Monteiro and Tourky's
(ANU Working Paper 708, 2026). An earlier Lean proof of it is Ali Shehral's
([kyle-uniqueness-lean](https://github.com/shehral/kyle-uniqueness-lean), public since 3 November
2026); we compared the statements and did not build it here. `lake comparator` checks our proof against the pinned statement
(`Catedra/MF_OP_008/`). With `kyleEquilibrium_exists` it gives the characterisation
`kyleEquilibrium_iff`: a Borel pair is an equilibrium exactly when it has that strategy and that
price. The blueprint node `thm:kyle-equilibrium-unique` is tagged on `kyleEquilibrium_iff`.

Supporting results: a one-sided Stein inequality for monotone functions
(`Probability/Gaussian/MonotoneStein.lean`), the derivative of a Borel function of linear growth
smoothed by a standard normal (`GaussianShift.lean`), linear growth of the regression of a normal
signal on a transform of it plus normal noise (`NormalRegression.lean`), and the best response to a
differentiable price-impact curve (`Markets/Microstructure/KyleBestResponse.lean`).

The model with several auctions is the entry `mf-kyle-sequential`, above. Not proved: the
continuous-time version, other laws, and, for rules that are not affine, optimality required only at
almost every value.

### Implied volatility at large strikes; Piterbarg's formula (2026-11-26)

Ten `full` entries in `benchmarks/black_scholes.json` and two in `benchmarks/no_arbitrage.json`
(one of each added with the rest of the backlog, below): the corpus goes from 924 to 936 entries,
889 of them full. The question is the survey candidate "Piterbarg's conjecture on the
implied-volatility lim sup when all moments are finite"
(`docs/research-problems/candidates-2026-11-19.json`), whose `residual_statement` sketched the
counterexample that this batch proves. That record writes the conjecture with `√(log K)` in the
denominator; formula (55) of the paper has `log K`.

The setting is Section 4 of Gulisashvili, arXiv:1007.5353v1, and the formula numbers are those of
that preprint. For the law `ρ` of the asset at the maturity `T` and a scale `w` with
`w(K)/log K → ∞`, let `p̃_w = sup{p : ∫ exp(p·w) dρ < ∞}` (`expMomentIndex`) and
`p̂_w = sup{p : ∫ ∫₀ˣ exp(p·w(y)) dy dρ(x) < ∞}` (`tailExpMomentIndex`). Piterbarg's formula (55)
is `limsup I(K)·√w(K)/log K = 1/√(2T·p̃_w)` for the implied volatility `I`; Gulisashvili proves it
with `p̂_w` in place of `p̃_w`, notes that (55) is therefore equivalent to `p̂_w ≤ p̃_w`, proves
that inequality under a regularity condition (57) on `w`, and closes the section with a scale of
flats and steep ramps, (63)–(65), for which (57) fails. Whether (55) fails for such a scale, the
preprint does not say. The batch proves a generalisation of his Theorem 4.2 (no `p̃ = ∞`, no
`r ≥ 0`, `w` only nondecreasing on `(0, ∞)`), shows that (57) is also necessary, and gives an
explicit law on a scale of that kind for which (55) fails: Piterbarg's conjecture is refuted in the
form of Gulisashvili's formula (55), the working paper itself not having been read. The candidate
record is marked resolved, with this entry's declarations and the node `thm:piterbarg-counterexample`
(`resolution` in `docs/research-problems/candidates-2026-11-19.json`, which also notes the
`√(log K)` slip of the candidate's statement). A literature check (Gulisashvili 2010, the abstract
of the 2012 journal version, citing works by title) found no earlier resolution; his 2012 book,
chapter 11, was not read. The witness market is a pure-law model (the value revealed at one random
time, deterministic before), so nothing is claimed for diffusion or local-volatility models.

The revision of 2026-11-28 answers a review of the pull request, dated 2026-11-27. Sufficiency of
(57) now covers a nonnegative asset, with an atom at `0` allowed. Every refuting market now has
the properties of Gulisashvili's class: his standing assumptions (a nonnegative price that starts
almost surely at a constant `x₀ > 0`, with a pricing measure up to every horizon; his rate is
`r ≥ 0`, and the refuting markets exist at every real rate) and his class `PF_∞` (calls worth
something at every positive maturity), where the first version used a one-date market. The
criterion quantifies over the markets of that class, with `r ≥ 0`.

Three items of the backlog of that revision are closed in the same pull request. The condition
on the quote of the revealed market is necessary as well as sufficient. The pricing-measure
theorem of the one-date market is derived from the revealed market, through a transfer lemma for
markets that agree up to the horizon, and the information of the one-date market is defined as
that of a revelation at its date; `Market.deflatedStep`, `Market.deflated_oneDate_min` and the
date step (`Market.dateStep` with its three lemmas), which carried the old proof and the old
definition, are deleted. And the refuting markets start at `x₀` in every scenario, where they
did almost surely.

Four more items of that backlog are closed there (3, 4, 6 and 8); item 7, a `Prop` for
Gulisashvili's class, waited for a sixth statement that repeats its conditions (it is closed in
the round of 2026-11-29, below). The integrability
of the revealed value is settled: a criterion for the pricing measures up to each horizon that
asks nothing of the value as a whole, the integrability of a value whose negative part is
integrable, in particular of a nonnegative one, under a measure that prices the market at every
horizon, and an example of a value that is not integrable (entry
`mf-revealed-value-market-integrability`). The two remarks on atoms are theorems: the masses of
the atoms spread uniformly over short intervals give a law with a density and the same indices
`1` and `3`, and spread uniformly over half cells they give both indices `1` (entry
`mf-tripling-scale-spread-laws`, on the module `Probability/Laws/ExpMoment/SpreadAtoms.lean`, which has
the general bounds for short intervals and for intervals of a width bounded below); the statement
of record is now for the law with a density, and says that the scale violates (57). The law at
the maturity and the positive calls of a value revealed at an independent time are lemmas of
their own, and four inline derivations of the initial price of a traded asset go through
`Market.IsPricingMeasure.price_pay_obs_of_ae_eq`, two of them in its integral form
`Market.IsPricingMeasure.integral_deflator_mul_asset_of_ae_eq`.

The round of 2026-11-29 closes what was left, item 7 and the six items that the round before
recorded, in the same pull request and with no new entry or module. Gulisashvili's class is a
structure, `Market.IsStockPriceModel` (`Pricing/StockPriceModel.lean`), and the five statements that spelled
its conditions out are stated through it. The structure asks the calls at every strike, which
asks no more than his large strikes: under the money-market numéraire and a pricing measure a
call struck lower is worth at least as much
(`Market.IsPricingMeasure.antitone_price_europeanCall`), so a market that meets the conditions
on the numéraire, the measure, the start and the sign of the asset, and whose calls of every
positive maturity are worth something at arbitrarily large strikes, is a stock-price model
(`Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`; `x₀ > 0` follows as well). The
criterion for the pricing measures of the revealed market up to a horizon no longer assumes a
measure equivalent to the reference measure: it asks the same null events as the reference
measure among the events known at the horizon, which is all the definition of a pricing measure
asks, and pricing at every horizon is shown to force equivalence on the whole σ-algebra. The
tail index of atoms spread
over intervals is computed for positive widths that decay at an exponential rate `c`, positive
atoms with `w(x_n) ≥ n + 1` and a scale that is nondecreasing and nonnegative on `(0, ∞)` and
gains a vanishing fraction of its height over the intervals: `min(p̂, max(1 + c, 0))`, which
fills the gap between the two ranges of the round before, and under the same conditions widths
below every exponential keep the tail index of the atoms; on the tripling scale the laws
`TriplingScale.spreadLaw c` have tail index `min(3, 1 + c)` for `c ≥ 0`. A scale that is
nondecreasing and nonnegative on `(0, ∞)`, dominates the logarithm and has sharp rises now
carries a law with a density that separates the two indices, so the refuting law of the
criterion has a density. `expAtomLaw` and `expSpreadLaw` are instances of one mixture,
`expMixtureLaw`; `MathFinLib.rademacher` is Mathlib's `bernoulliMeasure`; and the existence theorem
of the revealed market, now `Market.exists_isStockPriceModel_map_asset_eq`, is a term over lemmas
for the start and the sign of the revealed asset.

- **`mf-implied-vol-exists-unique`** (MathFinLib/Models/ModelFree/LargeStrike/MarketImpliedVol.lean): the
  market reading of `exists_impliedVol_of_lt` (`ImpliedVolExistence.lean`, #653), by which every
  call price strictly inside the no-arbitrage bounds `((S − Ke^{−rT})⁺, S)` is the Black–Scholes
  price at exactly one `σ > 0`. The market reading
  (`Market.IsPricingMeasure.existsUnique_impliedVol`): under the money-market numéraire and a
  pricing measure for which the asset at `T` is nonnegative almost surely, the call struck at a
  level `K > 0` that the asset at `T` falls below and rises above with positive probability has
  exactly one implied volatility, with the price of the asset delivered at `T` as spot.
- **`mf-implied-vol-large-strike-limsup`** (MathFinLib/Models/ModelFree/LargeStrike/ImpliedVolLargeStrike.lean,
  MarketImpliedVol.lean): if the call price is `O(exp(−p·w(K)))` for every finite `0 < p < ℓ` and
  frequently at least a positive multiple of `exp(−p·w(K))` for every finite `p > ℓ`, then
  `limsup I(K)·√w(K)/log K = 1/√(2Tℓ)`, for a rate `ℓ ∈ [0, ∞]` and in `[0, ∞]`
  (`limsup_impliedVol_eq_piterbargValue`); for `0 < ℓ < ∞` it is an identity between real numbers
  (`limsup_impliedVol_eq`; `Market.limsup_impliedVol_eq` for the calls of a market). It rests on
  two bounds on the Black–Scholes call at large strikes
  (MathFinLib/Models/BlackScholes/LargeStrikeBounds.lean) and the Chernoff bound
  `Φ(−x) ≤ exp(−x²/2)` (`Phi_neg_le_exp`).
- **`mf-implied-vol-limsup-tail-index`** (MathFinLib/Probability/Laws/ExpMoment/Indices.lean,
  CallTransform.lean, MathFinLib/Models/ModelFree/LargeStrike/PiterbargFormula.lean; blueprint node
  `thm:implied-vol-large-strike`): Gulisashvili's Lemma 4.1 and Theorem 4.2. The tail index is
  the rate at which the call price decays in the scale `w` (`integral_call_le_mul_exp`,
  `frequently_exp_le_integral_call`), and in a market with the money-market numéraire and a
  pricing measure, `limsup I(K)·√w(K)/log K = 1/√(2T·p̂_w)` in `[0, ∞]`
  (`Market.limsup_impliedVol_eq_piterbargValue`), for every scale nondecreasing on `(0, ∞)`: the
  previous entry at the rate `ℓ = p̂_w`. The lower bound on the calls replaces the paper's
  integration by parts by a cut of the strikes at the levels of the call price, which asks no
  regularity of `w`.
- **`mf-exp-moment-indices-agree-iff-no-sharp-rises`** (MathFinLib/Probability/Laws/ExpMoment/SharpRises.lean,
  Indices.lean; blueprint nodes `def:exp-moment-index`,
  `thm:exp-moment-agree`): for `w` nondecreasing and
  nonnegative on `(0, ∞)` with `w(x)/log x → ∞`, `p̂_w = p̃_w` for every probability law on the
  nonnegative reals with all moments finite and unbounded support (the laws of an asset price at
  the maturity in the setting of the conjecture) if and only if `w` satisfies Gulisashvili's
  condition (57) (`HasNoSharpRises`). `p̃_w ≤ p̂_w` always (his Lemma 4.1), sufficiency is his
  Lemma 4.3 and needs neither the moments nor the support, and for necessity a scale with sharp
  rises carries a law with a density, all moments and unbounded support whose indices are `1` and
  more than `1` (`exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`: atoms at
  sharp rises after which the scale gains at most `1` over a short stretch, each spread uniformly
  over a short interval inside that stretch). In the first statement the law may charge `0`: an
  atom there adds `exp(p·w(0))` times its mass to the exponential moment and nothing to the tail
  integral. The condition holds for the scale `w(x) = x` (`hasNoSharpRises_id`).
- **`mf-piterbarg-formula-iff-indices-agree`**, **`mf-piterbarg-formula-iff-no-sharp-rises`**
  (MathFinLib/Models/ModelFree/LargeStrike/PiterbargFormula.lean; blueprint node `thm:piterbarg-criterion`):
  in a market, formula (55) holds if and only if `p̃_w = p̂_w` (`Market.piterbargFormula_iff`),
  and it fails when `p̃_w < p̂_w` under any measure (`Market.not_piterbargFormula_of_lt`). For
  `w` nondecreasing and nonnegative on `(0, ∞)` with `w(K)/log K → ∞`, it holds in every market
  of Gulisashvili's class (a stock-price model, `Market.IsStockPriceModel`, at a rate `r ≥ 0`:
  the money-market numéraire, a pricing measure up to every horizon, an asset that starts almost
  surely at a constant `x₀ > 0` and is nonnegative at every date, calls of every positive
  maturity worth something), at every maturity `T > 0` at which the asset has all moments
  finite, if and only if `w` satisfies (57) (`forall_piterbargFormula_iff_hasNoSharpRises`); for
  a scale that violates (57), some law with a density and all moments finite refutes it, at
  every real rate and every maturity `T > 0`, in a stock-price model whose asset has that law at
  `T` (`exists_not_piterbargFormula_of_not_hasNoSharpRises`). Under (57) it holds
  with less: any real rate, a pricing measure up to `T`, an asset that is almost surely
  nonnegative at `T` and may vanish there with positive probability, and a positive price of the
  asset delivered at `T` (`Market.piterbargFormula_of_hasNoSharpRises`), for instance in the
  scale `w(x) = x` of exponential tails (`Market.piterbargFormula_id`).
- **`mf-tripling-scale-exp-moment-indices`**, **`mf-piterbarg-counterexample-limsup`**,
  **`mf-piterbarg-formula-counterexample`** (MathFinLib/Models/ModelFree/LargeStrike/TriplingScale.lean,
  PiterbargFormula.lean; blueprint node `thm:piterbarg-counterexample`): the tripling scale,
  `u·3^⌊u⌋` with each jump replaced by a steep ramp, is continuous and strictly increasing and
  violates (57); for the law with mass proportional to `exp(−w(n))` at `n = 1, 2, 3, …`,
  `p̃_w = 1` and `p̂_w = 3`. In every market with the money-market numéraire whose asset at
  `T > 0` has that law under a pricing measure, every implied volatility at large strikes has
  limsup `1/√(6T)` (`TriplingScale.limsup_impliedVol`, Gulisashvili's formula at the index 3),
  not the `1/√(2T)` of (55); for the laws with a density `TriplingScale.spreadLaw c`, `c ≥ 0`,
  the limsup is `1/√(2T·min(3, 1 + c))` (`TriplingScale.limsup_impliedVol_spreadLaw`). The scale
  is a relative of the paper's closing example (63)–(65); the law on it is what the paper does
  not have. The statement of record, `exists_not_piterbargFormula`, is for a law with a density,
  the same masses spread over short intervals (`spreadLaw 2`, next entry). Its proof exhibits
  the law, the scale and, at every real rate and maturity `T > 0`, a stock-price model whose
  asset starts at its initial price in every scenario and has that law at `T`, and in which an
  implied volatility exists at large strikes; the statement asserts that they exist, and that
  the scale violates (57).
- **`mf-tripling-scale-spread-laws`** (MathFinLib/Probability/Laws/ExpMoment/SpreadAtoms.lean,
  TriplingScale.lean): the gap between the indices does not need atoms. `expSpreadLaw w x δ`
  spreads the mass `exp(−w(x_n))` of each atom of `expAtomLaw w x` uniformly over the interval
  `(x_n, x_n + δ_n]`, which gives a law with a density
  (`expSpreadLaw_absolutelyContinuous`); both are instances of the mixture `expMixtureLaw`. For
  positive widths the tail index of the spread law is at most that of the atoms
  (`tailExpMomentIndex_expSpreadLaw_le`). For a scale nondecreasing on `(0, ∞)` and positive
  atoms with `w(x_n) ≥ n + 1`: if the scale is nonnegative on `(0, ∞)` and gains a vanishing
  fraction of its height over each interval, and for every `ε > 0` eventually
  `δ_n ≤ exp(−(c − ε)·w(x_n))`, the tail index is at least the smaller of that of the atoms and
  `max(1 + c, 0)` (`min_le_tailExpMomentIndex_expSpreadLaw`); if for every `ε > 0` the width is
  at least `exp(−(c + ε)·w(x_n))` for infinitely many `n`, it is at most `max(1 + c, 0)`
  (`tailExpMomentIndex_expSpreadLaw_le_ofReal`); with both, and positive widths, it is the
  smaller of the two (`tailExpMomentIndex_expSpreadLaw_eq_min`); and positive widths that are
  eventually below `exp(−c·w(x_n))` for every `c`, under the same conditions on the scale, keep
  the tail index of the atoms
  (`tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp`). The general statement at both
  bounds together is `tailExpMomentIndex_expSpreadLaw_eq_liminf`: under the same conditions on the
  scale, with positive widths eventually at most `1`, the tail index is the smaller of the atoms'
  and `1 + λ`, with `λ` the liminf of `−log(δ_n)/w(x_n)`; the exact-positive-rate and
  infinite-rate statements are its cases. For widths frequently above a
  positive constant the bound is `1` (`tailExpMomentIndex_expSpreadLaw_le_one`), the
  exponential-moment index when moreover the scale dominates the logarithm and gains a vanishing
  fraction of its height over each interval, and every width is at least a positive constant
  (`tailExpMomentIndex_expSpreadLaw_eq_expMomentIndex`). On the tripling scale, the
  masses spread uniformly over the intervals `(n, n + min(1/2, exp(−c·w(n)))]` have a density,
  all moments, unbounded support and exponential-moment index `1` for every `c`, and tail index
  `min(3, 1 + c)` for `c ≥ 0` (`TriplingScale.spreadLaw`,
  `TriplingScale.tailExpMomentIndex_spreadLaw`): `3` at `c = 2`, where the intervals are
  `(n, n + exp(−2·w(n))]`, and `1` over the half cells, `c = 0`.
- **`mf-revealed-value-market`** (`benchmarks/no_arbitrage.json`;
  MathFinLib/Pricing/RevealedMarket.lean; blueprint nodes `def:revealed`, `thm:revealed-market`, `thm:market-of-law`):
  the market of a
  value revealed at a random time. The asset is `e^{rt}·D` from a time `θ` on and is quoted at
  `e^{rt}·s₀` before; an event is known at `t` when it contains `{t < θ}` or misses it. A
  measure for which `D` is integrable prices it up to every horizon if and only if it is a
  probability measure equivalent to the reference measure with `∫_{t<θ} D dQ = s₀·Q{t < θ}` for
  every `t` (`Market.forall_isPricingMeasure_revealed_iff`): under the conditions the discounted
  price is the Doob martingale of `D` (`Market.ae_eq_condExp_revealedSpace`,
  `Market.isPricingMeasure_revealed`); conversely the martingale property on the event
  `{t < θ}`, which is known at `t`, gives the condition on the quote in the limit of late dates
  (`Market.integral_eq_of_isPricingMeasure_revealed`), and the null events known at every date
  are all the null events (`Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`).
  With the value independent of the time and quoted at its mean, the condition is Fubini's
  theorem (`Market.isPricingMeasure_revealed_prod`). So every law on the nonnegative reals with
  a finite mean and unbounded support is, for every `T > 0` and every real rate, the law at `T`
  of the asset of a stock-price model, the bundle `Market.IsStockPriceModel` of the conditions
  of Gulisashvili's class without the sign of the rate
  (`Market.exists_isStockPriceModel_map_asset_eq`). The model is the market of the law,
  `Market.ofLaw` (`Market.isStockPriceModel_ofLaw`, `Market.map_asset_ofLaw`): the positive part
  of the value is revealed
  at a time that is uniform on `(0, T]` and takes its values there, so the price starts at the
  quote and is nonnegative in every scenario. In a stock-price model the asset delivered at any
  date is worth the initial price, and at every positive date it exceeds every level with
  positive probability (`Market.IsStockPriceModel.price_pay_obs`,
  `Market.IsStockPriceModel.measure_lt_asset_ne_zero`); and, with the other conditions, calls of
  every positive maturity that are worth something at arbitrarily large strikes give the calls at
  every strike that the bundle asks
  (`Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`). The Black–Scholes market
  with the physical drift equal to the rate, for a positive spot and volatility, is a concrete
  witness of the class: its own physical measure prices it at every horizon and its calls of
  positive maturity have positive prices
  (`Contracts.BlackScholes.isStockPriceModel_market`). The one-date market is the
  case of a deterministic date: its information is defined as that of a revelation at the date
  (`Market.dateFiltration`), up to that date its asset is the asset of this market
  (`Market.asset_revealed_eq_asset_oneDate`), and `Market.isPricingMeasure_oneDate` is now the
  theorem of the revealed market carried over by `Market.IsPricingMeasure.congr`: a pricing
  measure up to a horizon reads only the reference measure, the information and the deflated
  assets up to it.
- **`mf-revealed-value-market-integrability`** (`benchmarks/no_arbitrage.json`;
  MathFinLib/Pricing/RevealedMarket.lean, RevealedMarketNotIntegrable.lean): the pricing measures of
  the revealed market with no integrability hypothesis on the value. A measure prices the market
  up to `T` if and only if it is a probability measure with the same null events as the
  reference measure among the events known at `T`, `D` is integrable on `{θ ≤ T}` and
  `∫_{t<θ≤T} D dQ = s₀·Q{t < θ ≤ T}` for `0 ≤ t ≤ T` (`Market.isPricingMeasure_revealed_iff`):
  up to `T` the market is that of the value frozen at `T`, whose discounted asset is a
  martingale, and `Market.IsPricingMeasure.congr` carries the measure over. The condition on the
  null events says that the two measures have the same null events inside `{θ ≤ T}` and that
  `{T < θ}` is null for both or for neither
  (`Market.absolutelyContinuous_trim_revealedSpace_iff`). Under a measure that prices the
  market at all horizons, a value whose negative part is integrable is integrable (`Market.integrable_of_isPricingMeasure_revealed_of_negPart`), in
  particular a value that is nonnegative almost surely, for which the integrability is then part
  of the criterion (`Market.forall_isPricingMeasure_revealed_iff_of_nonneg`). Without such a
  hypothesis the value need not be integrable: with a time `θ = 1/|u|` of infinite mean, `u`
  uniform on `(0, 1]`, and the value `s₀ ± θ` by an independent fair coin, the measure prices its
  own market at every horizon (`Market.exists_isPricingMeasure_revealed_not_integrable`).

Safe wording: "Gulisashvili's formula, `limsup I(K)·√w(K)/log K = 1/√(2T·p̂_w)`, is proved for
every scale nondecreasing on (0, ∞) with `w(K)/log K → ∞`. Formula (55) of arXiv:1007.5353v1, his
formulation of Piterbarg's conjecture with `p̃_w`, holds in a market exactly when `p̃_w = p̂_w`.
For a scale that is nondecreasing and nonnegative on (0, ∞) with `w(K)/log K → ∞`, it holds in
every market of his class (his standing assumptions, with `r ≥ 0`, and `PF_∞`) whose asset has all
moments finite at the maturity exactly when the scale satisfies his condition (57); under (57) the
asset may vanish at the maturity with positive probability. It fails for a continuous, strictly
increasing scale that violates (57): for the tripling scale and a law with a density on it, in a
market of that class, the limsup is `1/√(6T)`, not `1/√(2T)`."

Not covered, and not to be said:

- "Piterbarg's conjecture is false" without the qualification, or that the counterexample is
  new. Formula (55) is Gulisashvili's adaptation; Piterbarg's 2004 working paper was not
  available; the journal version (Int. J. Theor. Appl. Finance 15(3), 2012), Gulisashvili's 2012
  monograph and Lucic (2025), *A general moment formula*, were seen only through search-result
  summaries of their abstracts and of a few sentences of their text, and none was read. The
  preprint itself has a scale for which (57) fails, its closing example (63)–(65); what it does
  not have is a law on such a scale, or the statement that (55) fails there.
- That the refuting markets are continuous or complete models. Each is the market of a value
  revealed at an independent time, uniform on `(0, T]`: its price jumps once, and nothing is
  proved about the uniqueness of its pricing measure.
- That the identity `∫_{t<θ} D dQ = s₀·Q{t < θ}` fails for the non-integrable example. The
  integral does not exist there, and Lean's integral of a non-integrable function is `0`; what
  the example shows is that a pricing measure need not make the value integrable.
- That the counterexample is a property of the scale alone, or that it needs atoms. It is a
  property of the pair of the scale and the law: on the tripling scale the same masses give the
  indices `1` and `3` when they sit at the tops of the ramps or are spread uniformly over the
  intervals `(n, n + exp(−2·w(n))]`, and both indices `1` when they are spread uniformly over
  half cells; over the intervals `(n, n + min(1/2, exp(−c·w(n)))]`, `c ≥ 0`, the tail index is
  `min(3, 1 + c)`.
- The scale-free asymptotic equivalence `I(K) ∼ log K/√(2T·log(1/C(K)))` from which the paper
  derives its Theorem 4.2. The proof here goes through the two one-sided transfers at a given
  scale.
- Scales other than the identity that satisfy (57), such as the powers `w(x) = x^γ`.

The curated `MathFinLib/AxiomAudit.lean` pins the forty-three headline declarations. The general
price formulas under the money-market numéraire moved to `MathFinLib/Pricing/Market.lean`
(`Market.price_pay_of_numeraire_exp` and its instances), with the one-date lemmas derived from
them, and `bsCallFormula_le_S` is now derived from the sharper `bsCallFormula_le_mul_Phi_bsd1` in `PriceBounds.lean`.
The edits to those modules, to `ImpliedVolatility.lean` and to `NormalTail.lean` restaled the
ledger rows of every entry that imports them; they were re-verified with the new ones.

### The 2026-11-25 merge

Eleven contributed pull requests (#558, #577–#586) landed together. The corpus goes from 906 to
917 entries: 871 full (from 866), 18 library wrappers, 28 reduced cores (from 22); 889 are
delivery-ready (`full` + `library_wrapper`). The dated sections below record what each pull
request added. The backlog pass then split `mf-bgk-discrete-barrier-shift` into the image form and
scaling of `ptDownOutCall` (`mf-barrier-down-out-image-form`) and the BGK shift and limit (918
entries, 29 reduced cores).

### Recovery conventions: market value and treasury (2026-12-01)

One `full` entry in `benchmarks/credit.json`, `mf-recovery-conventions`, exports the
exponential factorization and the maturity-paid treasury contract value.

- In [`Recovery.lean`](../MathFinLib/Models/Credit/Recovery.lean), given the Duffie–Singleton
  effective short rate `r + λ·L`, its discount factors into the risk-free discount
  `exp(−∫ r)` and survival at `λ·L` (`survivalFromIntensity_lossHazard_split`). The module also
  gives the flat-rate case (`survivalFromIntensity_const_lossHazard`). For fractional recovery of
  treasury (Jarrow–Turnbull), the maturity-paid result is a
  contract value: `treasuryRecoveryBond` pays the recovered fraction `R` at maturity on default
  and the principal on survival, and against a default time with survival function `S` and a
  deterministic discount curve `D` is worth `D(T)·(R + (1 − R)·S(T))`
  (`value_treasuryRecoveryBond`); under the Cox default time the value reads off the hazard
  curve, `D(T)·(R + (1 − R)·survivalFromIntensity h T)` (`value_treasuryRecoveryBond_coxDefaultTime`).
  The convention is commonly read as paying the recovery at the default time; for a discount
  curve nonzero on `[0, T]` the discounted at-default payment `D(τ⁺)·R·D(T)/D(τ⁺)` is
  `R·D(T)·1{τ ≤ T}` pointwise (with `τ⁺` the nonnegative part of the default time), so the at-default timing
  has the value `R·D(T)·(1 − S(T))`, the contract's recovery leg
  (`value_treasuryRecoveryAtDefault`). The scale `D(T)/D(τ⁺)` is the default-free forward bond
  price that `bondPrice_deterministic` gives as a ratio `D T / D t`. For a
  constant payment the at-default-versus-maturity gap is `ρ·E[(D(τ) − D(T))·1{τ ≤ T}]`
  (`value_scale_cdsProtectionAtDefault_sub_pay`, `MathFinLib/Models/Credit/DefaultTime.lean`); the
  treasury recovery's per-path scale is the instance that closes it. Cited:
  Duffie & Singleton (1999), Jarrow & Turnbull (1995); the definitions and attributions follow
  the open account in Berd (2009) §4.2, which names each convention's source paper. Section 4.2 is
  definitional; its own assessment of the conventions (neither fits market behaviour well when
  bonds trade at substantial discounts, recovery of treasury is called wholly unsuitable for
  valuing credit-risky instruments, and recovery of par is advocated instead) concerns market
  adequacy, which this entry does not formalize. Not proved: stochastic rates, intensity or recovery (the closed forms are the
  deterministic ones); the `1 − R` loss payment at default of the recovery-of-par convention is the existing `Cox.protectionLeg`, the CDS protection leg; that convention is not restated. The split's general form is `thieleFactor_eq_exp_neg_integral` (`MathFinLib/Insurance/Mortality.lean`), of which `survivalFromIntensity_lossHazard_split` is the zero-anchored credit instance; a model module does not import a limb, so it is proved in the credit module, and `Funding.fundedDiscount_eq` is its constant-rate form.
  Axioms-clean, `full`.

### Monte Carlo variance reduction: control variates and antithetic payoffs (2026-11-30)

One `full` entry in `benchmarks/black_scholes.json` (`mf-mc-variance-reduction`), delivered by
`MathFinLib/Models/BlackScholes/MonteCarloVarianceReduction.lean`, a sibling of
`MonteCarloPricer.lean` on the same standard-normal ensemble machinery. What is proved:

- **Control variates.** The adjusted payoff `cvAdjustedPayoff β θ f h z = f z − β·h z + β·θ`
  (the regression-estimator integrand) has the crude mean
  (`integral_cvAdjustedPayoff_eq`), and its sample mean over a pairwise-independent
  standard-normal ensemble converges a.s. to `𝔼[f ∘ Z 0]`
  (`cv_consistency`, Etemadi; `cv_consistency_iid` for full independence), hence to the
  Black–Scholes put with the discounted terminal as control, whose mean `S₀` is
  `discounted_terminal_eq_S0` (`bs_cv_consistency`; canonical ensemble:
  `bs_cv_consistency_canonical`). The per-draw variance — a statement about a single
  draw, no ensemble and no independence — is the quadratic
  `Var[f∘Z] − 2β·cov[f∘Z, h∘Z] + β²·Var[h∘Z]` (`cv_variance`; using the same `VarianceRegression` lemmas as the futures hedge),
  minimized at the regression
  coefficient `β* = cov/Var[h∘Z]` (`cv_variance_minimal`), where it is `Var[f∘Z] − cov²/Var[h∘Z]`
  (`cv_variance_min`) and `Var[f∘Z]·(1 − ρ²)` with
  `ρ² = cov²/(Var[f∘Z]·Var[h∘Z])` spelled out, Mathlib having no correlation object
  (`cv_variance_optimal_one_minus_rho_sq`).
- **Antithetic payoffs.** The pair average `antitheticPayoff h z = (h z + h(−z))/2` has the
  crude mean (`antithetic_mean_eq`, by `gaussianReal_neg`-symmetry) and its sample mean
  converges a.s. to it (`antithetic_consistency` — the pair averages over distinct draws are
  pairwise independent, so Etemadi applies; Black–Scholes instance
  `bs_antithetic_consistency`, canonical `bs_antithetic_consistency_canonical`). The
  per-draw variance is `Var[h∘Z]/2 + cov[h∘Z, h∘(−Z)]/2` (`antithetic_variance`), the
  reflection covariance is nonpositive for monotone payoffs — proved on a single draw by
  symmetrizing against an independent copy manufactured on the product of the space with
  itself (`covariance_monotone_nonpos`; antitone corollary `covariance_antitone_nonpos`) —
  so one monotone antithetic pair has at most half the variance of one crude draw
  (`antithetic_variance_le`, `antithetic_variance_le_antitone`). At equal evaluation cost
  the pair has no larger variance than the average of two independent crude draws. The discounted put payoff is antitone in its draw (`antitone_payoff`, private), so its
  antithetic variance is at most half the crude variance with no hypotheses beyond the
  Black–Scholes instance itself (`bs_antithetic_variance_le`). The put payoff's variance
  and the terminal's are strictly positive (single-draw statements
  `bs_payoff_variance_pos`, `bs_terminal_variance_pos`, via both Gaussian tails carrying
  mass), so the optimal coefficient is well defined (`bs_cv_variance_hypotheses` discharges
  every hypothesis of the variance theorems for this pair). The closed form the estimators
  converge to is the market's own price of the put (`bsPutFormula_eq_marketPrice_put`: the
  Black-Scholes market's price of `europeanPut K T` under the constant-Girsanov pricing
  measure).

Cited: Owen, *Monte Carlo theory, methods and examples* (2018 draft) §8.2, §8.9 (the printed
forms); Glasserman (2003) §4.1–4.2; Hull ch. 21 lists the techniques. Disclosed out of scope:
the `1/n` sample-mean variance scaling is not taken (per-draw variances only); the antithetic
reduction hypothesis is monotonicity, not convexity — convexity alone does not force
`cov[f∘Z, f∘(−Z)] ≤ 0` (`f = z²` is a counterexample); the pair averages over distinct
draws are i.i.d., so an i.i.d. CLT applies to `antitheticEstimator` directly, but the CLT
itself is omitted here (the error bars of the reduced scheme are not established in this
module); no importance sampling, stratified sampling, moment matching or quasi-Monte Carlo. Axioms-clean, `full`.

### Monte Carlo Greeks and the Euler step (2026-11-28)

One `full` entry in `benchmarks/black_scholes.json`. It adds one entry to
the corpus.

- **`mf-mc-greeks-euler-step`** (MathFinLib/Models/BlackScholes/MonteCarloGreeks.lean): in the
  lognormal setting `BSCallHyp`, the two delta estimators of Monte Carlo sensitivity analysis
  have mean equal to the Black–Scholes delta `Φ(d₁)`. The pathwise estimator
  `e^{-rT}·1{S_T>K}·S_T/S₀` (`pathwiseDeltaPayoff_mean`) has mean given by the asset-or-nothing price; the likelihood-ratio estimator
  `e^{-rT}·(S_T−K)⁺·(log(S_T/S₀)−(r−σ²/2)T)/(S₀σ²T)` (`likelihoodRatioDeltaPayoff_mean`)
  has mean computed through the exp-weighted truncated first moment of the standard normal
  (`integral_exp_mul_gaussianPDFReal_id_Ioi`, module-internal) over the centered truncated
  first moment of the normal (`integral_sub_id_mul_gaussianPDFReal_Ioi`, public in
  `MathFinLib/Probability/Gaussian/GaussianPartialMoments.lean` beside its zero-mean sibling)
  to `Φ(d₁)`
  plus the residual `(S₀ϕ(d₁) − Ke^{-rT}ϕ(d₂))/(S₀σ√T)`, which vanishes by the Black–Scholes density identity
  `bs_identity`. The pathwise-delta derivative `pathwiseDelta_deriv` states the
  discounted expected payoff as differentiable in the spot with the pathwise estimator's mean as
  its derivative, by differentiation under the expectation. The payoff has that spot derivative
  almost surely and the discounted unit stock provides an integrable Lipschitz bound.
  The market bridge `hasDerivAt_marketPrice_S` computes the spot-derivative of
  the Black–Scholes market's call price through the pricing theorem
  `price_europeanCall_constGirsanovMeasure` and `hasDerivAt_bsCallFormula_S`. The Euler part defines the
  one-step Euler–Maruyama terminal `eulerGbmStep S₀ r σ Δ z = S₀(1 + rΔ + σ√Δ·z)` and proves the
  comparisons `eulerGbmStep_mean_le_exact` (the Euler mean `S₀(1 + rΔ)`, the linearization of the
  exact step's mean `S₀e^{rΔ}`, underestimates it) and `eulerGbmStep_variance_le_exact` (the
  Euler variance `σ²S₀²Δ` is at most the exact step's `S₀²e^{2rΔ}(e^{σ²Δ} − 1)` for `0 ≤ rΔ`),
  with the two moment equalities `eulerGbmStep_mean_eq` and `eulerGbmStep_variance_eq` public module results and the general-mean Gaussian helpers
  public in the Probability area. Cited: Hull 11th ed. ch. 21 (Basic
  Numerical Procedures; §21.6 Monte Carlo Simulation); Burgos & Giles,
  arXiv:1102.1348, §1.2 and §2.1 (the pathwise and likelihood-ratio delta; their §2.1 uses the Milstein
  scheme, not the Euler scheme this entry proves things about); Glasserman, *Monte Carlo
  Methods in Financial Engineering*, §6.1.1 (the Euler scheme). Disclosed out of scope: delta only (not vega, gamma or the other Greeks); one Euler
  step (no scheme convergence); the likelihood-ratio score is the lognormal density's score,
  the weight `B_T/(S₀σT)` of `mf-bs-delta-lipschitz-weight`; the two Euler moment equalities are public module results (not snippet-pinned) and the entry
  certifies the two comparisons. Axioms-clean, `full`.

### The Ho–Lee bond price (2026-11-24)

One `full` entry in `benchmarks/interest_rates.json`. It adds one
entry to the corpus.

- **`mf-holee-bond-price`** (MathFinLib/Models/Rates/HoLeeBondPrice.lean): the zero-coupon bond price
  `P(0,T) = 𝔼[exp(−∫₀ᵀ r_s ds)]` of the Ho–Lee short rate `dr = θ(t) dt + σ dB` (continuous `θ`,
  no mean reversion, the `κ = 0` case that `HullWhiteCalibration` excludes), equal to
  `A(T)·exp(−T·r₀)` with the linear loading `B(T) = T` and
  `A(T) = exp(−∫₀ᵀ θ(s)(T−s) ds + σ²T³/6)` (`bondPrice_affine`). It is the instance
  `m = M(T)`, `c = σ`, `f = (T−u)` of `integral_exp_neg_add_mul_wienerIntegralLp`
  (`bondPrice_eq`), with the kernel `T−u` and its variance `∫₀ᵀ (T−u)² du = T³/3` shared with the
  driftless Gaussian model (`brownianIntegratedKernelLp_integral_sq`) and the mean identity `∫₀ᵀ (r₀ + ∫₀ˢ θ) ds =
  r₀T + ∫₀ᵀ θ(s)(T−s) ds` by integration by parts (`integratedMean_eq`). Cited: Ho & Lee (1986),
  Brigo & Mercurio 2nd ed. §3.3.1. The integrated short rate is carried in its Wiener
  representation, as in the Vasicek and Hull–White files; for continuous Brownian paths it is almost
  surely the time integral of the solution of the Ho–Lee equation (`mf-hull-white-rate-equation` at
  `κ = 0`). The bond price at `t > 0`, calibration of `θ` to an initial curve and a change of measure
  are not treated.
  Axioms-clean, `full`.

  Follow-up additions in the same module: the constant-drift coefficient
  `A(T) = exp(−θ·T²/2 + σ²T³/6)` (`bondA_const`, with the drift loading
  `∫₀ᵀ θ·(T−s) ds = θ·T²/2`, by the reflection substitution
  (`integral_const_driftLoading`)); the
  zero-drift identification `bondPrice_zero_drift` (at `θ ≡ 0` the Ho–Lee price is the driftless
  price `exp(−r₀T + σ²T³/6)`); and the bridge
  `tendsto_vasicekBondPrice_hoLee`: the Vasicek closed form at long-run level `θ/κ` — the level
  rescaling that lets the drift `κ(θ/κ − r) → θ` survive vanishing mean reversion — tends to the
  constant-drift Ho–Lee price as `κ → 0⁺`. A limit of the closed forms, not of random variables;
  at a fixed level the limit is the driftless price instead (`tendsto_vasicekBondPrice_zero_drift`),
  so the level, not the limit, carries the drift. The two added theorems carry curated
  `#print axioms` guards in `MathFinLib/AxiomAudit.lean`.

### The numéraire density is the Radon–Nikodym derivative (2026-11-23)

Three additive lemmas on `MathFinLib/Pricing/Numeraire.lean`. No corpus entry: the issue asks for
the lemmas, and `mf-change-of-numeraire` already covers the node. It adds no
corpus entry.

- **`numeraireMeasure_rnDeriv`** — for σ-finite `Q` and measurable numéraire terminals,
  `(numeraireMeasure Q BT NT B0 N0).rnDeriv Q =ᵐ[Q] numeraireDensity BT NT B0 N0`: the
  docstring's `dQ^N/dQ` reading, proved by Mathlib's `Measure.rnDeriv_withDensity`.
- **`numeraireMeasure_absolutelyContinuous`** — `Q^N ≪ Q`, with no hypothesis beyond the
  definition (`withDensity_absolutelyContinuous`).
- **`numeraireMeasure_absolutelyContinuous'`** — with measurable, positive numéraires
  (`B0 > 0`, `N0 > 0`) also `Q ≪ Q^N`: the density is then strictly positive at every state
  (the library's `absolutelyContinuous_withDensity_ofReal`, which wraps Mathlib's
  `withDensity_absolutelyContinuous'`).

The `## Honest scope` note of `MathFinLib/Pricing/ForwardMeasure.lean` now cites the stochastic-rate
instance, the Hull–White `S`-forward measure of `Models/Rates/TimingAdjustment`
(`HullWhite.shortRate_hasLaw_forwardMeasure`,
`HullWhite.forwardMeasure_shortRate_mean_eq_forwardCurve`). Not delivered here: a change of
numéraire between two numéraire measures; the lemmas are named for that reuse.

### Contango, backwardation and basis convergence (2026-11-23)

One `full` entry in `benchmarks/commodities.json`. It adds one
entry to the corpus.

- **`mf-contango-basis-convergence`** (MathFinLib/Models/Forwards/ContangoBackwardation.lean): the
  qualitative market structure of the cost-of-carry forward
  `fxForward S r δ T = S·e^{(r−δ)T}` — the covered-parity forward of `FxForwardParity.lean`
  read with the commodity convenience yield `δ` in the foreign-rate slot (the curve is derived,
  in its FX reading, from `forward_price_from_no_arbitrage` and `expected_terminal_eq_forward`,
  not re-posited here; the commodity reading is the same formula, not a separate derivation).
  For spot `S > 0` and maturity `T > 0`: contango `S < F(T) ↔ δ < r`
  (`fxForward_contango_iff`), backwardation `F(T) < S ↔ r < δ`
  (`fxForward_backwardation_iff`), the forward meets the spot iff `r = δ`
  (`fxForward_eq_spot_iff`); the term-structure trichotomy — strictly increasing iff
  `δ < r` (`fxForward_strictMono_iff`), strictly decreasing iff `r < δ`
  (`fxForward_strictAnti_iff`), flat iff `r = δ` (`fxForward_const_iff`) — and the
  spot-minus-forward basis `S − F(T)` (Hull ch. 3's sign convention; #88's
  `b(T) = S − F(T)`; `TheoryOfStorage.lean`'s carry identity `F − S = C − Y` is the same gap
  negated) vanishing at `T = 0` (`fxForward_basis_zero`) and tending to `0` as `T → 0⁺`
  (`fxForward_basis_tendsto_zero`). Pure `Real.exp` monotonicity; no new definitions, and
  nothing probabilistic. Hull's cost of carry is read as the financing rate alone (zero
  storage cost), and ch. 18's normal/inverted terminology, stated there for futures
  prices, is applied to this forward curve; neither identification is a proved claim. Two companion
  statements are not part of this entry and are proved in `mf-cost-of-carry-remainders`, from the
  same module. Normal backwardation (the forward below the expected spot) is
  `fxForward_lt_expectedSpot_iff`: with `E[S_T] = S₀e^{kT}` as a hypothesis, the no-income forward
  is below `E[S_T]` iff `r < k`. The hedge closed out before
  maturity is `hedgeNetReceived_eq_lockedIn_add_basis` and `hedgeNetPaid_eq_lockedIn_add_basis`:
  the net amount is the locked-in forward plus the basis at the remaining maturity, an algebraic
  identity on the same asset. Not proved: either statement for futures prices, and any law for
  that basis (basis risk). Cited: Hull ch. 3, ch. 5 and ch. 18 (11th ed. slide decks, slides 5, 23
  and 26 of the respective chapter files), Kaldor (1939), Working (1949).

### American put early-exercise premium, strict (2026-11-24)

One `full` entry in `benchmarks/binomial.json`. It adds one
entry to the corpus.

- **`mf-american-put-premium`** (MathFinLib/Models/Binomial/AmericanPutPremium.lean): the American
  put is strictly worth more than the European put of the same strike and expiry in the binomial
  model whenever immediate exercise is strictly optimal at some node of positive probability.
  Proved: the market-level statement
  (`Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation`:
  in the binomial market at unit step under the risk-neutral coin flips, the price of
  `europeanPut K` with horizon `N` is strictly below the market's American price of the put) and
  its tree-level form
  (`binomialPrice_lt_americanPrice_put_of_immediate_exercise_gt_continuation`); the propagation
  it rests on (`americanPrice_premium_supermartingale`: the premium dominates its one-period
  discounted continuation, any payoff; `americanPrice_premium_mul_weight_le`: the root premium
  bounds every path-weighted premium below it); and the deep-in-the-money closed forms
  (`americanPutPrice_eq_intrinsic_of_deep_in_the_money`: `K − S`, with `r ≥ 0` in the
  hypothesis;
  `binomialPutPrice_eq_discountedStrike_sub_spot_of_deep_in_the_money`: `K e^{−rn} − S`;
  `binomialPrice_lt_americanPrice_put_of_deep_in_the_money`: the strict inequality, which with
  the two closed forms gives the premium `K (1 − e^{−rn}) > 0` for `r > 0`, `n ≥ 1`, exhibiting
  witnesses). Not proved in this entry: the continuous-time strict
  premium (since proved in `PremiumIntegral.lean`), any exercise-boundary
  statement, the superhedging characterization, and a CRR limit of the premium; the market-level
  statement takes the physical law to be i.i.d. flips with `0 < p < 1` and prices at time 0
  only.

### Forward-start call: Rubinstein's factorization (2026-11-24)

One `full` entry in `benchmarks/exotic_options.json`, delivering the frontier node
`thm:forward-start-call`. It adds one entry to the corpus.

- **`mf-forward-start-call`** (MathFinLib/Models/BlackScholes/ForwardStart.lean): the forward-start
  call — strike set at a reset date `t₁` as the multiple `α` of the observed price, payoff
  `max (S_T − α S_{t₁}) 0` — has price `S₀ · bsCallFormula α r σ 1 (T − t₁)` in the library's Black–Scholes
  market under the Girsanov pricing measure (`price_forwardStartCall_constGirsanovMeasure`),
  whatever the physical drift. The theorem is a market price (a `Market.price` statement), derived
  by Rubinstein's factorization: the payoff splits as the price at `t₁` against the ratio
  `S_T/S_{t₁}`, a function of the Brownian increment `B_T − B_{t₁}` independent of `𝓕_{t₁}`
  (`condExp_mul_of_indep`); the frozen leg has the martingale mean `e^{−rt₁}𝔼[S_{t₁}] = S₀`
  (`discounted_terminal_eq_S0`) and the ratio leg is `bsCallFormula` on a unit spot
  (`integral_bsCall_payoff_eq_bsCallFormula`). The reified `forwardStartCall` contract is added to
  `Contracts/Instruments/Options.lean`: the call whose strike is set at the reset date `t₁` as
  the multiple `α` of the then-observed price. What is not proved: the dividend-yield generalization (the market's asset pays no
  dividends, so the delivered statement is the `q = 0` case of Rubinstein's formula, without the
  whole-formula dividend scaling `S₀ e^{−qT}` and the ratio leg's rate `r − q`), and cliquets (a
  series of forward starts) are out of scope. Rubinstein's Risk column is cited as 4(2), February 1991,
  pp. 44–47 as Hull's bibliography gives it, not checked against the original; the delivered closed form at
  `q = 0` coincides with what the reference implementation `ql/pricingengines/forward/forwardengine.hpp`
  computes.

### Balancer constant-mean invariant and spot price (2026-11-23)

One `full` entry in `benchmarks/defi.json`. It adds one entry to the corpus.

- **`mf-balancer-invariant`** (MathFinLib/Markets/DeFi/ConstantMeanAMM.lean): the constant-mean
  (weighted-product) invariant `V = ∏ k, B k ^ w k` of a Balancer pool with reserves
  `B k > 0` and weights `w k > 0`. Proved: a trade of `Δ` of token `i` in for the whitepaper's
  Out-Given-In out-amount of token `j` out preserves the weighted product of the reserves
  (`swap_preserves_constantMean`, on the post-trade reserve vector `swapReserves`), the
  out-amount is positive and bounded by the output reserve (`swapOut_pos`,
  `swapOut_lt_reserve`), and the spot price `(B j / w j) / (B i / w i)` is derived as the
  marginal rate — the derivative at zero trade of the out-amount in the in-amount
  (`hasDerivAt_swapOut_zero`). The equal-weight two-token instance is proved equal to the
  library's constant-product pool: the invariant squared is `x * y`
  (`constantMeanInvariant_two_sq_eq`), the spot price is `internalPrice x y`
  (`spotPrice_two_eq_internalPrice`), and the out-amount is `swapOutput x y Δ`
  (`swapOut_two_eq_swapOutput`) — the three reduction theorems in
  `Markets/DeFi/ConstantMeanAMM.lean`, proved equal to the constant-product side's
  `internalPrice` and `swapOutput` in `Markets/DeFi/ConstantProductAMM.lean`.
  Cited: Martinelli & Mushegian, *Balancer* whitepaper, v2019-09-19 ("Theory": Value
  Function, Spot Price, Out-Given-In; the spot price there is printed with in/out exchanged,
  `SP^o_i = (Bᵢ/Wᵢ)/(Bₒ/Wₒ)`, the price of `o` in units of `i`, the same ratio
  reciprocated). Disclosed out of scope: fees
  (the fee factor is one); the weights need only be positive — the sum-to-one normalization
  that makes `V` the invariant of a constant-value-share portfolio; the
  constant-value-share theorem, In-Given-Out, In-Given-Price and liquidity provision are
  not formalized. Axioms-clean, `full`.

  **Delivered 2026-11-25 (bridge; the node closes)**: `MathFinLib/Markets/DeFi/ConstantMeanLPContract.lean`
  reprices the two-token position through the payoff language, the way `LPContract.lean`
  reprices the constant-product and concentrated-liquidity positions. Proved: the position of
  invariant `V` and weight `w` on X, marked at the price `P` of X in Y, is worth
  `V P^w/(w^w(1-w)^(1-w))` in Y (`constantMeanPayoff`, `eval_constantMeanPayoff`); the
  marking identity — at the pool's own spot price the mark is the reserves `xP + y`, the
  whitepaper's constant value distribution `B_Y/W_Y`
  (`eval_constantMeanPayoff_eq_reserves`, stated via the library's `spotPrice` and
  `constantMeanInvariant`); paying it at `T` is worth the discounted expectation of the mark
  in any market (`price_constantMeanPayoff`); and at `w = 1/2` the position *is* the
  constant-product payoff of invariant `V²`
  (`constantMeanPayoff_one_half_eq_constantProductPayoff`) — tying the constant-mean line to
  the `thm:impermanent-loss` pricing line. The frontier node `thm:balancer-invariant` is
  tagged on `price_constantMeanPayoff_eq_hodl` (the position priced as its reserves at the pool's spot price, through `Contract.value_pay`) and the frontier entry is deleted; the node joins the
  trunk through the contract-pricing definitions. Disclosed out of scope: the n-token mark
  (the payoff language has one underlying), fees, per-LP-token pricing, liquidity provision.
  Axioms-clean, `full`.

### Jarrow–Yildirim: the ZC inflation caplet and the YoY forward (2026-11-20)

Two `reduced_core` entries in `benchmarks/interest_rates.json` (module
`Models/Rates/JarrowYildirim.lean`), each composing existing results under model hypotheses (the
module's variance lemmas are module-only, not corpus entries). They add two
reduced cores to the corpus.

- **`mf-jarrow-yildirim-zc-inflation-caplet`** (`jyZcCaplet_price`): the priced zero-coupon
  inflation caplet is `Pⁿ(0,T)` times the Black caplet on the curve forward `I₀Pʳ/Pⁿ`, given the
  lognormal law of the index under the nominal `T`-forward measure. Not derived: the index-linked
  bond pricing hident (the time-0 case of the forward-index martingale, Bagaria eq. 17.6), the
  lognormality of the index under the nominal T-forward measure (hypothesis hZ), its SDE-level
  derivation, and the real-rate drift shift. V is a free positive input; this statement does not
  identify it with jyVariance.
- **`mf-jarrow-yildirim-yoy-forward-convexity`** (`jyYoyPayment_price`): the time-0 price of the
  year-on-year payment, from the forward identity `jyYoyForward_eq_convexity` (the
  conditional-expectation (martingale) hypothesis for the forward index plus the tower step
  `jyYoyForward_eq_bondRatio`, closed by `yoyConvexity_eq`) and the numéraire change.
  Not derived: the martingale property of the forward index under Q^T (the conditional-expectation
  hypothesis), the Hull-White reconstitution form hR of the bond ratio, the means, variances and
  covariance of the rate deviations and the Hull-White loadings B^n, B^r (free inputs), their
  SDE-level derivation, and the real-rate drift shift.

### Marchenko-Pastur support edges (2026-11-08)

One `full` entry in `benchmarks/portfolio_and_performance.json`. Corpus 805 → 806 on the merged
tree (767 full before, 768 after; 785 → 786 delivery-ready).

- **`mf-marchenko-pastur-edges`** (MathFinLib/Choice/Performance/MarchenkoPasturEdge.lean): the support
  endpoints `λ₊ = σ²(1+√c)²`, `λ₋ = σ²(1−√c)²` of the Marchenko-Pastur law for the sample
  covariance of an `N × T` i.i.d. matrix with entry variance `σ²`, aspect ratio `c = N/T` —
  the closed forms only. Proved: the width `λ₊ − λ₋ = 4σ²√c` (`mpUpperEdge_sub_mpLowerEdge`),
  the ordering `λ₋ ≤ λ₊` and the variance sandwich `λ₋ ≤ σ² ≤ λ₊` (the lower side for
  `c ≤ 1`; `mpLowerEdge_le_mpUpperEdge`, `le_mpUpperEdge`,
  `mpLowerEdge_le_variance_of_le_one`), the degeneracy characterization `λ₊ = σ² ↔ σ = 0 ∨
  c = 0` (`mpUpperEdge_eq_variance_iff`), the rank-boundary `λ₋ = 0 ↔ c = 1` for `0 < σ`
  (`mpLowerEdge_eq_zero_iff`), the product `λ₊λ₋ = σ⁴(1−c)²`
  (`mpUpperEdge_mul_mpLowerEdge`), strict monotonicity in `c` and divergence
  (`mpUpperEdge_lt_of_lt`, `tendsto_mpUpperEdge_atTop`), continuity of both edge maps
  (`Real.sqrt` is total; `continuous_mpUpperEdge`, `continuous_mpLowerEdge`), the bulk
  collapse `λ± → σ²` as `c → 0⁺` and `λ₋ → 0` as `c → 1`
  (`tendsto_mpUpperEdge_zero`, `tendsto_mpLowerEdge_zero`, `tendsto_mpLowerEdge_one`),
  López de Prado's reciprocal form `λ±(σ, q⁻¹) = σ²(1 ± (√q)⁻¹)²` with `q = T/N` — the
  `eMin`/`eMax` of Snippet 2.1 of *Machine Learning for Asset Managers*, where `eMax` is the
  noise/signal cut (`mpUpperEdge_inv`, `mpLowerEdge_inv`) — and the quadratic scaling
  `λ±(kσ, c) = k²λ±(σ, c)` (`mpUpperEdge_const_mul`, `mpLowerEdge_const_mul`). The snippet
  additionally composes the equal-weight diversification floor `ρ + (1 − ρ)/d` of QRM Ex. 6.16
  (`dotProduct_mulVec_equicorrelation_equal_weights`) with the `c ≤ 1` sandwich. A bridge to
  the portfolio layer: an equicorrelation matrix's trace is its dimension, so its average
  eigenvalue is `1 = σ²` for a correlation matrix — the variance the `σ = 1` support interval
  sandwiches for every `c ≤ 1` (`trace_equicorrelationMatrix_eq_card`, importing
  `Choice/Portfolio/Equicorrelation.lean`). Cited:
  Marchenko & Pastur (1967), Bai & Silverstein 2nd ed. (2010) ch. 3 (the law these endpoints
  support), López de Prado (2020) ch. 2 Snippet 2.1 (the parameterization actually
  transcribed, from the book's code repository). Disclosed out of scope: nothing
  probabilistic — no random matrix, sample covariance, eigenvalue, or convergence of the
  empirical spectral distribution; the atom at zero for `c > 1` and the support density are
  not treated. Axioms-clean, `full`.

### The Marchenko-Pastur law

One `full` entry in `benchmarks/portfolio_and_performance.json`.

- **`mf-marchenko-pastur-law`** (MathFinLib/Choice/Performance/MarchenkoPasturEdge.lean): for
  `σ ≠ 0` and `c > 0` the measure `mpMeasure σ c`, density
  `√((λ₊ − x)(x − λ₋))/(2πσ²cx)` plus an atom of mass `max(0, 1 − 1/c)` at `0`, is a probability
  measure (`isProbabilityMeasure_mpMeasure`) on `[0, ∞)` with mean `σ²`
  (`integral_id_mpMeasure`); at `σ = 1` that mean is the average
  eigenvalue of an equicorrelation matrix. Its support is `[λ₋, λ₊]` for `c ≤ 1` and `{0} ∪ [λ₋, λ₊]` for
  `c > 1` (`support_mpMeasure_of_le_one`, `support_mpMeasure_of_one_lt`). The two integrals are in
  `Probability/Analysis/SqrtProductIntegral.lean`. Disclosed out of scope: the Marchenko-Pastur
  theorem, the convergence of empirical spectra to this law.

### Trinomial lattice branch weights: moment matching and a variance bound (2026-11-08)

One `full` entry in `benchmarks/binomial.json`. Corpus 781 → 782 (746 full before, 747 after;
764 → 765 delivery-ready).

- **`mf-trinomial-moment-matching`** (MathFinLib/Models/Binomial/TrinomialMomentMatching.lean): one step
  of a recombining trinomial lattice sends a node `x_k` to `x_k - dx`, `x_k`, `x_k + dx`;
  matching mass, mean `x_k + e` and variance `v2` gives a 3×3 linear system, solved uniquely
  for `dx ≠ 0` (`trinomialProb_sum`/`_mean`/`_secondMoment`, `trinomialProb_unique`), the
  general-spacing branch weights transcribed from QuantLib's
  `ql/methods/lattices/trinomialtree.cpp`. The classical substitution `dx = √3 v`, `v2 = v²`
  recovers the closed form (`trinomialProb_classical`, the `(1/6, 2/3, 1/6)` triple at
  `e = 0`). Exact non-negativity: outer weights iff `|e| (dx − |e|) ≤ v2`, central iff
  `v2 + e² ≤ dx²` (`trinomialProbDownUp_nonneg_iff`, `trinomialProbMid_nonneg_iff`); the
  window `dx² ≤ 4 v2 ≤ 3 dx²` keeps every nearest-node offset `|e| ≤ dx/2` inside `[0, 1]`
  (`trinomialProb_mem_Icc_of_window`, `trinomialProb_mem_Icc_classical`). A lattice variance
  bound: any non-negative weighting of `c + dx ℤ` with mean `c + e` has variance at least
  `e (dx − e)` (`lattice_variance_lower_bound`), so no non-negative scheme on that lattice,
  with any number of branches, matches a variance below it
  (`not_exists_nonneg_lattice_scheme`). At the classical spacing `dx = √3 σ √dt`,
  `v2 = σ² dt`, the lattice law matches the Black–Scholes log-return's mean `(r − σ²/2) dt`
  and variance `σ² dt` exactly (`trinomialProb_bsStep_mean`, `trinomialProb_bsStep_variance`,
  composing with `bsLogReturn_mean`/`bsLogReturn_variance`). Cited: QuantLib
  `ql/methods/lattices/trinomialtree.cpp` (transcribed); Hull ch. 21 for the trinomial tree's
  context (the formulas are the QuantLib source's, whose classical branch it attributes to
  Hull–White and Clewlow). Disclosed out of scope: no multi-period tree object, no lattice
  prices, no convergence; outside the window the same formulas produce signed weights (the
  tradeoff the transcribed source documents). Axioms-clean, `full`.

### The willow tree: the beta identity and moment/marginal preservation (2026-11-06)

One `full` entry in `benchmarks/binomial.json`. Corpus 781 → 782 (746 full before this
entry, 747 after; 764 → 765 delivery-ready). At authoring time origin/main's README
lagged at 779/744; upstream v1.10.0 has since brought it to 781/746, which this entry
takes to 782/747.

- **`mf-willow-tree-moment-marginal-constraints`** (MathFinLib/Models/Binomial/WillowTree.lean):
  Curran's willow tree prices against a Brownian motion with a time-inhomogeneous
  Markov chain on a fixed node set with a fixed discrete marginal — the lattice has a
  constant node count per step and widens like `sqrt(t)` only through the scaling
  `X_k = sqrt(t_k) Z_k`. The module proves the construction's formalizable core:
  the beta identity `1/sqrt(1 + alpha) = sqrt(t_k/t_{k+1})` for the de-correlation
  coefficient on a grid with `t_{k+1} = (1 + alpha_k) t_k` (`willowBeta_eq_sqrt_div`,
  `willowBeta_eq_sqrt_div'`); the moment-propagation induction — any family of
  row-stochastic transition matrices satisfying the conditional first/second moment
  rows `sum_j P_k(i,j) z_j = beta_k z_i`, `sum_j P_k(i,j) z_j^2 = beta_k^2 z_i^2 +
  (1 - beta_k^2)` keeps a chain started at mass 1, mean 0 and unit second moment at
  mass 1, mean 0 and unit second moment at every step, needing neither the marginal
  constraint `qP = q` nor non-negative entries (`willowMarginal_mass`,
  `willowMarginal_mean`, `willowMarginal_secondMoment`); marginal preservation — under
  `qP = q` the marginal at every step is the same law `q` (`willowMarginal_eq`); the
  cross moments `E[Z_k Z_{k+1}] = beta_k` and `E[X_k X_{k+1}] = t_k` in the scaled
  variables on a grid with `beta_k = sqrt(t_k/t_{k+1})` — the Brownian covariance the
  constraint system encodes (`willowMarginal_crossMoment`; the scaled second moment
  `willowScaled_secondMoment`; the cross moment `willowScaled_crossMoment`); the join — the chain's standardized cross moment is the
  construction's own `willowBeta` coefficient once `beta_k` is tied to the grid
  (`willowMarginal_crossMoment_eq_willowBeta`); and the correlation bound — an honest
  (non-negative, summing-to-one) transition row forces `beta_k^2 <= 1`, and at such a
  coefficient the standard bivariate normal law has unit variances and covariance
  `beta_k` (`WillowMomentConstraints.sq_le_one`,
  `WillowMomentConstraints.bivariateNormal_moments`). Cited: Curran, Willow
  Power: Optimizing Derivative Pricing Trees, ALGO Research Quarterly 4(4) (2001);
  Ho, Willow Tree, MSc thesis, UBC (2000); the constraint set as implemented in the
  open-source willowtree package (`willowtree/lp.py`). The linear program that finds
  admissible transition matrices is disclosed out of scope; nothing is claimed about
  lattice prices. Axioms-clean, `full`.

### Natural cubic spline pillar interpolation: the moment system is a unit (2026-11-05)

One `full` entry in `benchmarks/black_scholes.json`. Corpus 779 → 780.

- **`mf-cubic-spline-moments-unique`** (`MathFinLib.CubicSpline.exists_unique_moments`,
  `MathFinLib/Models/ModelFree/CubicSplineSmile.lean`): a natural cubic spline interpolating
  pillar values `y 0, …, y n` at strictly increasing pillars `x 0 < ⋯ < x n` (e.g. an
  FX/equity vol smile sampled at pillar deltas) has, by the textbook derivation (not
  formalized: the system is defined as Stoer–Bulirsch state it), a tridiagonal linear
  system in the interior moments `M 1, …, M (n-1)` once the natural boundary conditions
  `M 0 = M n = 0` are substituted in. Every row of that system's coefficient matrix has
  diagonal entry `2` and off-diagonal entries `μᵢ, λᵢ ≥ 0` with `μᵢ + λᵢ = 1 < 2`, so it is
  strictly row diagonally dominant; Mathlib's `det_ne_zero_of_sum_row_lt_diag`
  (`LinearAlgebra/Matrix/Gershgorin.lean`, a corollary of Gershgorin's circle theorem)
  gives nonzero determinant, hence the system has exactly one solution for any data and
  pillars. The same file's `interpSpline_left_eq`/`interpSpline_right_eq` show the
  standard piecewise-cubic formula matches the pillar values exactly at both ends of each
  piece for *any* candidate moment sequence, and `svi_pillar_interpSpline_eq`/
  `svi_pillar_moments_unique` connect the scheme to the repository's parametric SVI smile
  (`MathFinLib.SVI`): pillar values sampled from an SVI slice's total variance
  interpolate exactly at the pillars, and the moment system for those SVI-sampled pillars
  also has exactly one solution.
  Reference: the nonsingularity step is formalized on the normalized moment system of
  J. Stoer & R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed. (2002), §2.4.2;
  existence and uniqueness of the natural cubic spline itself is R. L. Burden &
  J. D. Faires, *Numerical Analysis*, 9th ed. (2011), Theorem 3.11. The strict-diagonal-
  dominance step formalized here is the same nonsingularity argument that theorem's proof
  uses, run on the normalized system rather than on B&F's own unnormalized one. SCOPE:
  does not construct a single global function glued across all
  pieces and does not prove global `C²` matching of one-sided derivatives at interior
  knots (left to future work).

### Removable singularities in two stochastic-vol smile models (2026-11-01)

Three `full` entries in `benchmarks/black_scholes.json`. Corpus 754 → 757.

- **`mf-sabr-fk-y-beta-one-limit`** (`tendsto_sabrFKY_beta_one`): QuantLib's
  `SabrFlochKennedyVolatility` (Le Floc'h & Kennedy, SSRN 2467231, 2014) normalizing transform
  `y(k) = -(F^(1-β) - k^(1-β))/(1-β)` is `0/0` at `β = 1`; it tends to `-log(F/k)` as `β → 1`,
  `β ≠ 1`, for `F, k > 0`.
- **`mf-sabr-fk-omega0-nu-zero-limit`** (`tendsto_sabrFKOmega0_nu_zero`, via
  `tendsto_sabrFKDint_nu_zero` and `sabrFKDint_eq_sabrX` reusing `SABRImpliedVol.lean`'s
  `sabrX`): the same engine's leading-order vol `ω₀(k) = log(F/k)/Dint(k)` is `∞·0` at `ν = 0`;
  it tends to `-α log(F/k)/y` as `ν → 0`, `ν ≠ 0`, for `α ≠ 0`, `ρ ≠ 1` and `y = sabrFKY F k β ≠ 0`
  (the printed closed forms; that they equal the integrals `∫_F^k x^(-β) dx` and `∫_k^F dx/D(x)`
  is not proved). Neither entry covers the full Le Floc'h-Kennedy expansion (the `ω₀` correction terms, `D(F)`, `D(k)`) or its
  approximation quality against the true SABR implied volatility.
- **`mf-heston-small-vol-of-vol-blackscholes-limit`** (`MathFinLib.Heston.tendsto_hestonProfile_smallVolOfVol_blackScholes`):
  the Heston transform's Riccati closed forms (`hestonA`, `hestonBv`) carry a `2κθ/ξ²`
  prefactor that is `∞ · 0` at vol-of-vol `ξ = 0`; the transform tends to the Black-Scholes real
  moment generating function with total variance `vasicekIntegratedMean v θ κ (T - t)`, for
  `κ > 0`, `0 < u < 1`, `v, θ ≥ 0`, `t ≤ T`. The limit is at the Riccati-profile level: not the
  complex characteristic function, and not identified with a Heston process's `E[e^{u log S_T}]`.
  (That the total variance is the integral of the `ξ = 0` variance path is the library's
  `HullWhite.integratedMean_const`, not part of the entry.)

### American early-exercise approximations at their degenerate boundary (2026-11-01)

Two independent small-parameter/boundary limits of American-option early-exercise engines,
five entries, all `full`, in `benchmarks/american_put_boundary.json` (since 2026-12-05
`benchmarks/american_options.json`, which gathers the American cell). Corpus 754 → 759.

| Benchmark ID | Mathematical conclusion | Lean declaration |
|---|---|---|
| `mf-ju-zhong-raw-eq-stable` | Two Lean transcriptions of the Ju–Zhong quadratic-approximation price, the direct form and the limit-stable form, agree identically for every nonzero risk-free rate `r`; not tied to an American price. | `MathFinLib.juValueRaw_eq_juValue` |
| `mf-ju-zhong-zero-rate-limit` | For any `Sk` tending to `S₀ > 0` as `r → 0+`, and two nonvanishing side conditions, the direct form along `Sk` tends to the limit-stable form as `r → 0+`. | `MathFinLib.tendsto_juValueRaw_zero_rate` |
| `mf-american-put-boundary-expiry-limit` | For `0 < r`, `0 ≤ q ≤ r`, the American put exercise boundary tends to the strike `K` as time-to-expiry tends to `0`. | `MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry` |
| `mf-qdplus-k12-endpoint-differentiable` | The QD+ fixed-point integrand `K12`, over an abstract boundary function `B`, has an explicit one-sided limit at its collocation endpoint when `B` is differentiable there. | `MathFinLib.tendsto_qdfpK12_endpoint` |
| `mf-qdplus-k12-endpoint-differentiability-tight` | The same endpoint limit takes a different value for a continuous but only Hölder-1/2 boundary, showing the differentiability hypothesis cannot be weakened to continuity. | `MathFinLib.tendsto_qdfpK12_endpoint_holder`, `MathFinLib.not_tendsto_qdfpK12_endpoint_holder` |

Ju–Zhong (1999)'s quadratic approximation (in Li's restatement, MPRA 15018) motivates the first two
entries; Healy's restatement of Andersen–Lake–Offengenden's fixed-point equations (arXiv:2109.15157
§5.1) motivates the last two QD+ entries. Both are transcriptions of printed closed forms, not
derivations of the underlying free-boundary problem. The Ju–Zhong entries relate two Lean
transcriptions of the formula and say nothing about an American price; the limit is conditional
(`Sk` is an arbitrary input function, and two nonvanishing side conditions are hypotheses). The
QD+ entries are over an abstract boundary function, with no claim about the fixed-point iteration's
convergence or pricing accuracy.

### One route to Merton's formula; one Black–Scholes family (2026-10-30)

Issue #362. Corpus 713 → 711 (`mf-merton-from-general-jump-law` and `mf-merton-model-exists` removed).

- `MertonHyp` and `BlackScholes/MertonModel.lean` are gone. Merton's call, put and the discounted
  terminal price come from the general jump-diffusion: `JumpDiffusionHyp.call_eq_mertonCallFormula`,
  `JumpDiffusionHyp.put_eq_mertonPutFormula` (put–call parity, `integral_discounted_put_payoff`) and
  `JumpDiffusionHyp.discounted_terminal_merton`. `mf-merton-call-formula`, `mf-merton-put-formula`
  and `mf-merton-discounted-terminal` are restated over `JumpDiffusionHyp` with a Gaussian first
  jump (the discounted-terminal statement now needs only `0 ≤ T`). `mf-merton-from-general-jump-law`
  duplicated the call entry; `mf-merton-model-exists` is subsumed by
  `mf-jump-diffusion-model-exists`.
- `JumpDiffusionHyp.J_meas` is removed: `IdentDistrib` already carries a.e.-measurability
  (`JumpDiffusionHyp.aemeasurable_J`). The compound-Poisson MGF lemmas lose their `hmeas`
  hypotheses (`mf-compound-poisson-mgf`, `mf-compound-poisson-mgf-random-count`,
  `mf-creditriskplus-sector-loss-mgf`).
- The SVI Black terms are ForwardSmile's: `SVI.blackPlus`, `blackMinus`, `logBlackCall` and
  `black_density_identity` are removed in favour of `ForwardSmile.dpl`, `dmi`, `blackForm` and
  `exp_mul_pdf_dmi` at the SVI total variance `variance p k` (with `SVI.dpl_eq_rootVariance` and
  `dmi_eq_rootVariance` for the `√variance` forms). Renames: `blackPlus_hasDerivAt` to
  `dpl_hasDerivAt`, `blackMinus_hasDerivAt` to `dmi_hasDerivAt`, `blackMinusSlope` to `dmiSlope`,
  `logBlackCall_hasDerivAt` to `blackForm_hasDerivAt`, `logBlackCall_hasDerivWithinAt` to
  `blackForm_hasDerivWithinAt`, the `sigmaZero_` variants likewise, `blackPlus_eq` to `dpl_eq_div`,
  `tendsto_blackPlus_atBot(_iff)` to `tendsto_dpl_atBot(_iff)`, `eventually_le_blackPlus` to
  `eventually_le_dpl`, `blackCall_le_Phi_blackPlus` to `blackCall_le_Phi_dpl`
  (`mf-svi-butterfly-free-sign-formula` restates the changed names).
  Durrleman's function is `1 + smileDelta` for SVI (`SVI.durrleman_eq_one_add_smileDelta`).
- `discountedValue` now values a one-payment contract. The knock-in and knock-out
  values use it on complementary events. `discountedValue_eq_integral` recovers the
  integral, with the usual expectation interpretation for integrable payoffs under a
  probability measure.
- `sc-bs-pde-feynman-kac` also concludes that the three Greeks are the closed-form ones: `Vτ`, `VS`
  and `VSS` equal the heat-kernel expressions of `PDE.lean` (by `HasDerivAt.unique`).

Safe wording: "Merton's call, put and discounted terminal price are corollaries of the general
jump-diffusion mixing formula, with Gaussian log-jumps". Not covered: the price process with jumps.

### Contracts in any model, bonds and swaps, and the risk of a position (2026-10-29)

Nine entries added, all `full`, in `contracts.json`.
- **Any risk-neutral model.** `Pricing/Parity.lean` prices the forward from one fact about
  the model: the discounted underlying at `T` is integrable with mean `S₀`. When the discounted
  price is a `Q`-martingale from `S₀` with `D(0) = 1`, the forward is worth `S₀ − K D(T)` and
  `C − P = S₀ − K D(T)`, with no integrability hypotheses
  (`mf-contract-forward-risk-neutral`, `mf-contract-parity-risk-neutral`).
  `BlackScholes.value_forward` is now an instance of `value_forward_of_integral`.
- **Bonds and swaps.** `Contracts/Instruments/FixedIncome.lean` writes a schedule of fixed cash
  flows as a contract (`fixedFlows`), worth `∑ D(tᵢ) cᵢ` in every model. At a yield it is
  `bondPriceDisc` (`mf-contract-coupon-bond-yield`). Level payments on the flat continuous curve
  are `annuityValue` (`mf-contract-level-annuity-zcb`). A payer swap on a deterministic curve,
  whose floating coupons are the curve's FRA forward rates, is worth `payerSwapValue` and is
  worth zero exactly at the par rate (`mf-contract-payer-swap-value`,
  `mf-contract-payer-swap-par-rate`). Scope: deterministic curves, so floating rates are known
  in advance; yields with integer payment times.
- **Risk of a position.** `Risk/ContractRisk.lean` defines the loss of a position bought at `p` as
  `p − pathPV`, measured under any law `P` of the outcomes. A book's expected shortfall is at
  most the sum of its contracts' (`mf-contract-book-es-subadditive`); a long call's VaR is at most
  its premium (`mf-contract-long-call-var-le-premium`); in the binomial tree a hedged seller's loss
  is zero on every path, so its VaR and ES are zero under every law of the flips
  (`mf-contract-binomial-hedged-zero-risk`).

### The binomial value is the cost of its hedge (2026-10-29)

Two entries added, both `full`: `mf-binomial-european-replication` and `mf-contract-binomial-hedge`;
corpus 669 → 671. `binomialPrice_replication` in `Models/Binomial/EuropeanReplication.lean` applies the
discrete martingale representation to the discounted tree value and the discounted spot. Under
no-arbitrage and `S₀ ≠ 0`, it gives a predictable strategy whose gains, added to the tree price,
are the discounted payoff `e^{−rN} g(S_N)` on every path. `Binomial.pathPV_eq_value_add_gains`
states this for a contract: a single cash flow paying `g` of the underlying at step `N` has
discounted payoff equal to its `Contract.value` plus those gains. Scope: European payoffs of the
terminal spot only. The identity is pathwise; the measure enters only through the value.

### Every worked example has a model (2026-10-29)

One entry added, `mf-gaussian-pair-any-moments` (`full`); corpus 668 → 669. `gaussianPair` in
`Probability/Gaussian/BivariateNormalCDF.lean` shifts and scales the Cholesky pair. It is jointly Gaussian,
with any given means and volatilities and with covariance `r σ₀ σ₁`; the variances need `r² ≤ 1`.
The two worked examples that quantified over models without exhibiting one now exhibit one:
- the Gaussian risk report has `Book.isRealization_gaussianPair`, and its `sample_checked` opens
  with the witness;
- the minimum-variance portfolio has `AssetPair.exists_returns` for its variance clause.

All six #340 examples now come with a model for their statements.

### One contract, two models: the binomial tree for the contracts tower (2026-10-28)

Four entries added, all `full`: `mf-contract-bounded-model-integrable`,
`mf-contract-binomial-european-payoff`, `mf-contract-binomial-capped-call` and
`mf-contract-binomial-to-black-scholes`. Corpus 664 → 668.

`Models/Binomial/Binomial.lean` is the second model for the instruments of
`Contracts/Instruments/Options.lean`. The underlying is read off coin-flip paths (the spot after
`⌊t / h⌋` flips), and a European payoff is worth its backward-induction tree price. The file
contains only the translation. Everything about the tree is in `Models/Binomial/`:
- `measurable_spotPath` and `abs_spotPath_le` are new in `Models/Binomial/PathMeasure.lean`;
- `crrProb_mem_Icc` is new in `Models/Binomial/CRRConvergence.lean`. It was proved inline twice in
  `Models/Binomial/CRRCharFun.lean`, and both copies now call it.

Every fixed-date contract (`Contract.FixedDated`, no `payAtHit`) is integrable in the tree, because the model is bounded. That is a general fact,
`Contract.integrable_pathPV_of_bounded` in `Contracts/Adapted.lean`, and it gives
`Payoff.measurable_eval` its first consumer. So the capped call is priced by composition with no
integrability lemma of its own.

`Models/Binomial/BinomialLimit.lean` proves that `europeanCall K T`, one term, has CRR values
converging to its Black–Scholes value. It composes three results already proved: the tree value
is the tree price, the CRR prices converge to the closed form, and the closed form is the
Black–Scholes value. The hypothesis `|r| √T < σ` keeps every tree arbitrage-free. Only the call
is covered, and no convergence rate is given.

Each model file now has its own namespace: `Contracts.BlackScholes` (with `bsAssets` renamed to
`BlackScholes.assets`) and `Contracts.Binomial`. Four entries' snippets change with the rename:
`mf-contract-european-call`, `mf-contract-european-put`, `mf-contract-digital-cash-or-nothing`
and `mf-contract-capped-call-value`. Their statements are otherwise unchanged.

### The library applied: six worked examples (2026-10-28)

Two entries added, `qrm-es-tail-mean` and `qrm-one-factor-default-covariance` (both `full`).
Corpus 662 → 664. Six worked applications in `MathFinLibExamples/Applications/` (#334–#339), each
ending in one `sample_checked` statement that the default build checks. They are not corpus
entries:
- put–call parity as a check on quoted prices;
- a binomial tree checked for no-arbitrage, hedging and parity, and a separate CRR market for its
  Black–Scholes limit;
- a risk report for a Gaussian book;
- a bootstrapped discount curve, with repricing and uniqueness;
- default correlation in a one-factor credit pool;
- a minimum-variance portfolio.

The examples exposed three gaps in the library, now filled:
- `Contracts.forward`, `mk_europeanCall` and
  `value_europeanCall_eq_put_add_forward`: put–call parity read through the contract layer, with
  `integrable_europeanCall_pathPV` made public (it was a private lemma of the former
  `Contracts/CappedCall.lean`);
- `measureReal_valueAtRisk_lt` and `expectedShortfall_eq_setIntegral_tail`: for an atomless law,
  ES is the mean of the tail;
- `oneFactor_measureReal_inter_default_sub_mul`: in the Gaussian model, the default covariance is
  `Var(p(F))`.

The contract modules are reorganized along the tower's own thesis, that the contract is not
the model:
- `Core` holds the language, `Adapted` its measurability, `Pricing` the model-agnostic value
  (now with `Contract.value_pay`);
- `Instruments/Options` holds the instruments and what they pay, with parity in any model;
- `Models/BlackScholes` holds one model and the instruments' prices in it.

`Contracts/CappedCall.lean` is gone. Its definition and payoff identity are in
`Instruments/Options`, and its price is in `Models/BlackScholes`. Two entries' imports change with it (`mf-contract-capped-call`,
`mf-contract-capped-call-value`); their statements do not.

Some checks are statements about a probabilistic model: the risk report, the credit pool and
the variance clause of the minimum-variance portfolio. These hold on every realization of the
model, on any probability space, but none of them proves that a realization exists. No example
computes a numerical value of `Φ`, `Φ⁻¹` or a Black–Scholes price. These stay symbolic, and the
exponentials that appear are bounded through `1 + x ≤ eˣ`.

### The unbounded Itô integral, adapted (2026-10-28)

No entries added; corpus stays at 662. `sc-ito-integral-continuous-adapted-unbounded` gains two
theorems. `localItoIntegral t` now reads, on each path, the integral of `σ` clipped at the least
integer bounding the path on `[0, t]` rather than on `[0, T]`, so it is adapted to the natural
filtration of `B` (`stronglyAdapted_localItoIntegral`): the level is `𝓕_t`-measurable, its
sublevel sets being decided on a countable dense set of times, and each clipped integral is
predictable. Built at horizons `T ≤ T′` it is almost surely the same path on `[0, T]`
(`ae_localItoIntegral_eq_of_le`). The gluing needs the clipped integrals to agree up to a random
time, `LocalisationInMeasure.ae_forall_eq_of_continuousOn_of_antitone`. The adaptedness holds at
every time and on every path, for the uncompleted filtration. Still not covered: the
local-martingale property, the adaptedness of `localItoProcess`.

### Itô's formula with unbounded coefficients (2026-10-28)

Two entries added, `sc-ito-integral-continuous-adapted-unbounded` and
`sc-ito-formula-adapted-unbounded-coefficients` (both `full`). Corpus 660 → 662.

For `σ` adapted to the natural filtration of `B` with every path continuous, and not bounded, the
Itô integral `∫ σ dB` on `[0, T]` is `ItoIntegralLocalised.localItoIntegral`: for each `t ≤ T` the
left-point Riemann sums `∑ σ(tₖ)(B_{tₖ₊₁} − B_{tₖ})` converge to it in probability, almost every path
is continuous on `[0, T]`, and for bounded `σ` it is the `L²` integral. It is glued from the
integrals `M^N` of `σ` clipped to `[−N, N]` (`clampM`), which agree where the clipping is inactive
because limits in measure are local; every path of `σ` is bounded on `[0, T]`, so every path is
read from some `M^N` (since revised to read, at each `t`, the level on `[0, t]`; see above). No stopping times are used. Along `X = x₀ + ∫ b ds + ∫ σ dB` with `σ`, `b`
continuous adapted and unbounded, Itô's formula for `f(t, x)` with jointly continuous `f_t`, `f_x`,
`f_xx` holds at each `t ≤ T` in the Riemann-sum reading (`ito_formula_adapted_unbounded_le`; the
`C²` case `ito_formula_adapted_unbounded_C2_le`), from the bounded formula on the events where `σ`
and `b` stay in `[−N, N]`.

Safe wording: "the Itô integral of a continuous adapted integrand, as the limit in probability of
its Riemann sums, and Itô's formula along an Itô process with continuous adapted coefficients, at
each fixed time". Not covered: the local-martingale property of the integral (adaptedness: see
"The unbounded Itô integral, adapted"), predictable
integrands with only almost surely finite energy, a random start, the formula as an identity of
processes, several driving Brownian motions.

### Itô's formula for `f(t, X_t)` (2026-10-28)

One entry added, `sc-ito-formula-adapted-time-dependent` (`full`). Corpus 659 → 660.

For the same `X`, and `f(t, x)` with partials `f_t`, `f_x`, `f_xx` jointly continuous and no bound
on `f` or its partials, and `t ≤ T`, the left-point Riemann–Stieltjes sums
`∑ f_x(tₖ, X_{tₖ})(M_{tₖ₊₁} − M_{tₖ})` on the uniform partitions of `[0, t]` converge in probability
to `f(t, X_t) − f(0, x₀) − ∫₀ᵗ (f_t + f_x b + ½ f_xx σ²)(s, X_s) ds`
(`ItoFormulaAdapted.ito_formula_adapted_td_local_le`). With `f_t`, `f_x`, `f_xx` bounded the formula
at `T` is an almost-sure identity, the stochastic integral being the `L²` integral against `M` of
the weight `f_x(s, X_s)` (`ito_formula_adapted_td_against`). The pathwise core needs no third
derivative: the two-variable Taylor remainder is at most `η Δt + η (ΔX)²` once `f_t` and `f_xx`
oscillate by less than `η` on a cell (`abs_discreteTaylorRemainder2D_le_of_osc`), and uniform
continuity on `[0, T] × [−R, R]` makes the sum vanish. Localisation reuses the double cutoff
`SummitC.fTrunc` of `ItoFormulaCutoff`; the horizon reduction is
`ae_itoContinuousMod_eq_of_le`, shared with the time-independent entry.

Safe wording: "Itô's formula for `f(t, X_t)`, `f` with jointly continuous `f_t`, `f_x`, `f_xx`, along
an Itô process with bounded adapted continuous coefficients, at each fixed time, with the stochastic
integral as a limit in probability of Riemann sums". Not covered: unbounded coefficients, a random
start, the formula as an identity of processes, several driving Brownian motions. Issue #309, part 3.

### Itô's formula for every `C²` function, at each fixed time (2026-10-28)

One entry added, `sc-ito-formula-adapted-c2-every-time` (`full`). Corpus 658 → 659.

For `X = x₀ + ∫ b ds + M`, `M = ∫ σ dB`, with `σ`, `b` bounded, adapted to the natural filtration of
`B` and with every path continuous, `f` twice differentiable with `f''` continuous and no bound on
`f'` or `f''`, and `t ≤ T`, the left-point Riemann–Stieltjes sums `∑ f'(X_{tₖ})(M_{tₖ₊₁} − M_{tₖ})`
on the uniform partitions of `[0, t]` converge in probability to
`f(X_t) − f(x₀) − ∫₀ᵗ (f'(X) b + ½ f''(X) σ²) ds`
(`ItoFormulaAdapted.ito_formula_adapted_local_le`). For bounded continuous `f'` the same sums on
`[0, T]` converge in probability to the `L²` Itô integral of `f'(X)σ`
(`tendstoInMeasure_riemannStieltjes_itoIntegral`), the stochastic integral of
`sc-ito-formula-adapted`; both are limits in probability of the same sums.
The formula is the case `f_t = 0` of `ito_formula_adapted_td_local_le` (next section), which
localises in space on the event that the path stays in `[−N, N]` and reaches `t < T` through the
formula at horizon `t`, the two constructions being the same path on `[0, t]`
(`itoProcessCLM_consist`, `LocalisationInMeasure.ae_forall_eq_of_continuousOn`).

Safe wording: "Itô's formula for every `C²` function of an Itô process with bounded adapted
continuous coefficients, at each fixed time, with the stochastic integral as a limit in
probability of Riemann sums". Not covered: an `L²` or local stochastic integral of `f'(X)σ` for
unbounded `f'`, unbounded coefficients, time-dependent `f(t, x)`, a random start, the formula as an
identity of processes, a Brownian motion continuous only almost surely. Issue #309, parts 1 and 2.

### The Student-t law: VaR and ES at the law (2026-10-22)

Five entries added to `benchmarks/quantitative_risk_management.json`, all `full`.

Mathlib has no Student-t law at the pin. `Probability/Laws/StudentT.lean` builds it as Lebesgue measure
with density `k_ν/∫k_ν`, `k_ν(x) = (1 + x²/ν)^(-(ν+1)/2)`, computes the normalizing constant (a
Gamma mixture of Gaussian kernels, integrals exchanged), anchors `ν = 1` at Mathlib's
`cauchyMeasure 0 1`, and evaluates the tail first moment. `Risk/StudentTValueAtRisk.lean`
states VaR and ES of `μ + σT` through the library's `valueAtRisk` and `expectedShortfall`
(McNeil, Frey and Embrechts 2015, Example 2.15); ES goes through the Acerbi–Tasche formula.

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `qrm-student-t-density` | For ν > 0, the Student-t law built as Lebesgue measure with density k_ν/∫k_ν, k_ν(x) = (1 + x²/ν)^(-(ν+1)/2), has density Γ((ν+1)/2)/(√(νπ)Γ(ν/2))·(1 + x²/ν)^(-(ν+1)/2). | `MathFinLib/Probability/Laws/StudentT.lean`, `ProbabilityTheory.studentTPDFReal_eq` | `full` |
| `qrm-student-t-cauchy` | The Student-t law with ν = 1 is Mathlib's standard Cauchy law: studentT 1 = cauchyMeasure 0 1. | `MathFinLib/Probability/Laws/StudentT.lean`, `ProbabilityTheory.studentT_one` | `full` |
| `qrm-student-t-var` | For T ~ t_ν, σ ≥ 0 and α ∈ (0, 1): VaR_α(μ + σT) = μ + σ·t_ν⁻¹(α), with t_ν⁻¹(α) the quantile of the law. | `MathFinLib/Risk/StudentTValueAtRisk.lean`, `MathFinLib.valueAtRisk_of_hasLaw_studentT` | `full` |
| `qrm-student-t-es` | For T ~ t_ν, ν > 1, σ ≥ 0 and α ∈ (0, 1): ES_α(μ + σT) = μ + σ·g_ν(q)/(1 − α)·(ν + q²)/(ν − 1) at q = t_ν⁻¹(α). | `MathFinLib/Risk/StudentTValueAtRisk.lean`, `MathFinLib.expectedShortfall_of_hasLaw_studentT` | `full` |
| `qrm-student-t-var-le-es` | For T ~ t_ν, ν > 1 and α ∈ (0, 1): VaR_α(μ + σT) ≤ ES_α(μ + σT), the general VaR ≤ ES at the law. | `MathFinLib/Risk/StudentTValueAtRisk.lean`, `MathFinLib.valueAtRisk_le_expectedShortfall_of_hasLaw_studentT` | `full` |

What is not covered:
- `t_ν⁻¹(α)` is the generic `quantile` of the law; no closed form for it is given.
- The same inequality read through the two closed forms,
  `quantile_studentT_le_expectedShortfall_closedForm`, is not itself a benchmark entry.
- The construction as the law of `Z/√(V/ν)` (independent normal and χ²) is not formalized.

Verification:
- The default `lake build` passed, including the curated `AxiomAudit.lean` (three new Student-t
  guards) and the regenerated `AxiomAuditGen.lean`.
- `lake lint` passed.
- The five new entries were verified with `lake env lean`.

### Fixed-income building blocks (#277; issues #69, #108; 2026-10-23)

Seven `full` entries, each derived from library machinery:

- **Interest-rate parity** (`no_arbitrage.json`; #108). Covered parity `F = S·e^{(r_d−r_f)T}` is
  `forward_price_from_no_arbitrage` with the foreign zero-coupon bond as the asset
  (`mf-covered-interest-parity`; the one-period discrete form is
  `covered_interest_parity_discrete`). Uncovered parity in its risk-neutral form,
  `E_Q[S_T] = S·e^{(r_d−r_f)T}`, is `expected_terminal_eq_forward` under the Garman–Kohlhagen
  hypothesis (the physical-measure UIP is not claimed — and it is the same
  `expected_terminal_eq_forward` as `mf-forward-price` (`benchmarks/black_scholes.json`), at drift
  `r_d − r_f` instead of a generic `r`, not a second derivation). The agreement — `F = E_Q[S_T]`,
  not a restatement of either closed form on its own — is `mf-covered-eq-uncovered-interest-parity`;
  the risk-neutral half above is `uncovered_interest_parity` inside that entry's cited proof, not a
  claim of the entry's own type.
- **Bond forward** (`interest_rates.json`). `forward_price_from_no_arbitrage` with the
  coupon-stripped bond as the spot (`mf-bond-forward-from-no-arbitrage`).
- **Key-rate duration** (`interest_rates.json`; partially addresses #69). With one spot rate per
  cashflow, the partials `∂P/∂kⱼ` sum to the parallel-shift derivative on any curve, and on a flat
  curve with `1 + y ≠ 0` to `dP/dy` through
  `hasDerivAt_bondPriceDisc` (`mf-key-rate-partials-sum-to-yield-derivative`). This differs from
  #69's ask in two ways: discrete annual compounding `(1 + kⱼ)^{tⱼ}` rather than continuous
  `exp(−rⱼTⱼ)`, and the un-normalised partials `∂P/∂kⱼ`, not the durations
  `KRDⱼ = −(1/P)·∂P/∂kⱼ`, which this module does not define. Interpolated key-rate nodes are not
  modelled either.
- **Clean and dirty price** (`interest_rates.json`). For `1 + y > 0`, with next coupon `cⱼ`
  (`j ∈ s`, `tⱼ = 1`, all `tᵢ ≥ 1`), as `f ↑ 1` the dirty price tends to the next period's dirty
  price plus `cⱼ`, and the clean price (accruing `cⱼ`) to the next period's clean price
  (`mf-dirty-price-drops-by-coupon`, `mf-clean-price-continuous-at-coupon-date`).
- **Level-payment loan** (`interest_rates.json`). With principal `B₀ = annuityValue N A r Δt`
  and period rate `e^{rΔt} − 1`, after `n ≤ N` payments the balance is
  `annuityValue (N − n) A r Δt` (`mf-level-payment-balance-annuity`). The module's
  `levelPaymentBalance_eq_zero` corollary (balance is zero at `N`) is not itself a benchmark
  entry.

### SABR: the ATM limit, the backbone law, the ATM Black-76 price (2026-10-22)

Three `full` entries in `Models/StochVol/SABRImpliedVol.lean`, on Hagan–Kumar–Lesniewski–Woodward
(2002), answering the three items named on issue #100.

- **`mf-sabr-implied-vol-atm-limit`** (`tendsto_sabrImpliedVol_atm`): the printed smile formula
  (eq. 2.17a-c, `⋯` dropped) tends to the ATM formula (eq. 2.18) as `K → f`, `K ≠ f`, for
  `f > 0`, `α ≠ 0`, `ν ≠ 0`, `ρ ≠ 1`. The `0/0` of `z/x(z)` at `K = f` is resolved by
  `x(0) = 0`, `x'(0) = 1` (`hasDerivAt_sabrX_zero`); `ν = 0` is excluded (`z ≡ 0` there).
- **`mf-sabr-backbone-law`** (`hasDerivAt_log_sabrBackbone_exp`): along `α / f^(1-β)`,
  `d log σ / d log f = β − 1` for `α > 0`, i.e. `v ↦ log σ(e^v)` has derivative `β − 1`; it is
  the chain rule through `exp` applied to `hasDerivAt_log_sabrBackbone`
  (`d log σ / df = (β − 1)/f` for `f, α > 0`).
- **`mf-sabr-atm-black76-price`** (`sabrATMVol_black_futures_price`, from
  `black_futures_formula_atm` in `Models/Forwards/Black76.lean`): under the Black-76 hypothesis at
  `σ = sabrATMVol f α β ρ ν T` (the vol's own `t_ex` fixed to the option's expiry `T`, not an
  independent variable), the discounted expected ATM call payoff is `e^{−rT} f (2Φ(σ√T/2) − 1)`.
  The hypothesis includes `σ_ATM > 0`, which is assumed, not proved.

All three are about the printed formulas. Nothing is derived from the SABR SDE, and there is no
error bound against the model's implied volatility (issue #100's `O(T²)` statement stays open).

### A mean–variance KKT point and the mean–standard-deviation tradeoff (2026-10-27)

One entry added, `mf-mean-variance-kkt-mean-sd-tradeoff` (`full`).

`pricedReturn_le_of_kkt` compares a candidate `x1` with every feasible competitor `y`.
The candidate satisfies stationarity, dual feasibility and complementary slackness for
`min −μ ⬝ᵥ x + (t₁/2) · x ⬝ᵥ (Sig *ᵥ x)` with `Sig` PSD and `t₁ ≥ 0`. Its
mean–standard-deviation objective `μ ⬝ᵥ y − t₁·√(x1 ⬝ᵥ (Sig *ᵥ x1))·√(y ⬝ᵥ (Sig *ᵥ y))`
is at least as large at `x1` as at any feasible `y`. Feasibility of `x1` makes it a
global maximizer. `posSemidef_cauchySchwarz` bounds the covariance cross term.

### Every module connected: the coherence pass (2026-10-21)

A coherence pass found 41 modules that imported nothing from the library and that nothing
imported, and 47 more that nothing imported or cited. Each now has a bridge: a proved theorem tying
it to an object the library already had. `tests/test_architecture.py` keeps it so. 114 entries
added (111 `full`, 3 `reduced_core`), two replaced; corpus 544 → 658. The finance corpus is now
split by area. What each bridge proves, by area:

- **Rates under a measure the library constructs** (`interest_rates.json`; issues #287, #288).
  One Wiener-integral lemma, `E[exp(−(m + c∫f dB))] = exp(−m + c²∫f²/2)`
  (`mf-wiener-integral-bond-lemma`, `Probability/Brownian/Wiener/WienerIntegralExpMoment`), gives the Vasicek,
  Hull–White and GSR bond prices (`mf-gsr-two-piece-bond-price`, `mf-hull-white-reprices-curve`);
  GSR at one volatility is Vasicek, and Hull–White at constant forcing is Vasicek. Under the
  Girsanov measure `Q_λ = P.withDensity(exp(−λB_T − λ²T/2))` a Wiener integral `∫f dB` has law
  `N(−λ∫f, ∫f²)` (`Probability/Brownian/Girsanov/WienerIntegralGirsanov`), so on `[0, T]` the Vasicek short rate is
  `N(m_T − λσB(T), v_T)` under `Q_λ`, and the bond price under `Q_λ` is the Vasicek bond formula
  (`𝔼_μ[exp(−∫r)]`) at level `θ − λσ/κ` (`mf-vasicek-girsanov-short-rate-law`, `mf-vasicek-girsanov-bond-price`). The
  Hull–White `S`-forward measure is built through the change of numéraire; under it `r_S` is
  Gaussian with mean the initial forward curve, and the futures–forward gap of the short rate is
  `σ²B(S)²/2` (`mf-hull-white-forward-measure-short-rate`, `mf-hull-white-futures-forward-gap`;
  #68 for the instantaneous short rate only). The inflation reconstitution factor has mean one
  under that measure (`mf-inflation-hw-reconstitution-normaliser`); the reconstitution formula is
  not derived. Throughout, rates are carried in their Wiener representation, for continuous Brownian
  paths almost surely the solution of the rate equation (`mf-hull-white-rate-equation`).
- **Curves and affine models** (`interest_rates.json`). The Vasicek yield in Nelson–Siegel slope
  factors, with its short and long ends (`mf-vasicek-yield-nelson-siegel-factors`,
  `mf-vasicek-yield-curve-ends`); the affine bond PDE from the Riccati equations, for the CIR closed
  form, which is the expectation (`mf-cir-bond-expectation`), and for the Vasicek expectation
  (`mf-affine-bond-pde-from-riccati`, `mf-cir-closed-form-bond-pde`, `mf-vasicek-bond-price-pde`);
  the ABCD forward is Gaussian and its call is Black-76 at the RMS volatility
  (`mf-abcd-log-forward-gaussian`, `mf-abcd-black76-rms-volatility`; no forward measure, accrual or
  payment discount); par swaps as coupon bonds in the bootstrap
  (`mf-bootstrap-par-swap-coupon-bond`, `mf-bootstrap-swap-strip-reprices`); the CMS par rate is
  convex and spanned on a compact strike range (`mf-cms-par-rate-convex`,
  `mf-cms-par-rate-compact-spanning`); CMS as contracts on an observed swap rate, in a `SwapModel`
  (bond prices and the annuity tie the swap rate, `Payoff` has no division): caplets are
  annuity-measure expectations, the forward swap rate is the annuity-measure mean, the swaplet paid
  at its fixing date is the forward value plus a covariance that is nonnegative when only the last
  discount factor is random, and the payer swaption is Black's formula under a lognormal-swap-rate
  hypothesis (`mf-contract-cms-caplet-annuity-measure`, `mf-contract-cms-forward-swap-rate`,
  `mf-contract-cms-swaplet-adjustment`, `mf-contract-cms-swaplet-adjustment-nonneg`,
  `mf-contract-cms-jensen-gap`, `mf-contract-payer-swaption-annuity-call`,
  `mf-contract-payer-swaption-black`; payment at the fixing date only); the OU Hermite modes decay at rate `nκ`
  for every natural degree under the Vasicek transition law at stationary scale
  (`mf-ou-hermite-modes-decay`).
- **Commodities** (`commodities.json`). The storage forward with convenience yield and the
  Sraffa own rate derived from `forward_price_from_no_arbitrage`
  (`mf-storage-forward-convenience-yield`,
  `mf-sraffa-own-rate-from-forward`); the one-step AR(1) residual of the OU short rate
  (`mf-ar1-ou-one-step-residual`; multi-step not formalized).
- **Credit** (`credit.json`; issues #286, #289). The bivariate normal is now on Mathlib's Gaussian
  API, with a characterisation hub (`mf-bivariate-normal-gaussian-characterization`). One
  parametrisation of the one-factor model: at a common default probability `π`, the model in the
  asset correlation `ρ` and the Gaussian factor copula at loading `√ρ` give the same probability
  that all names default, and two names default together with probability `N₂(Φ⁻¹π, Φ⁻¹π; ρ)`
  (`mf-one-factor-copula-joint-default`, `mf-one-factor-pairwise-default-bivariate-normal`,
  `mf-gaussian-factor-copula-pair-law`). CreditMetrics thresholds calibrated with `Φ⁻¹` reproduce
  the transition matrix (`mf-creditmetrics-threshold-calibration`,
  `mf-creditmetrics-default-covariance`); Marshall–Olkin default covariance
  (`mf-marshall-olkin-default-covariance`); CreditRisk+ sector loss MGF and the Gamma MGF
  (`mf-creditriskplus-sector-loss-mgf`, `mf-gamma-mgf`); the protection leg as an expectation over
  the constructed Cox default time (`mf-cds-protection-leg-expectation`, #289); the Gaussian CVA
  integrand (`mf-cva-gaussian-exposure`); the LHP stop loss and tranche limit, at zero
  recovery (`mf-lhp-stop-loss-closed-form`, `mf-lhp-tranche-loss-limit`); the actuarial survival function as
  a hazard survival (`mf-survival-tpx-hazard`); Hoeffding at the bivariate normal
  (`mf-hoeffding-bivariate-normal`).
- **No-arbitrage** (`no_arbitrage.json`). One EMM notion per setting, with bridges: the scalar
  one-period EMM is the vector one; the multi-state, two-state and measure forms agree, so the
  separation and softplus proofs of the FTAP are shown to agree (`mf-ftap-two-state-iff`,
  `mf-ftap-multi-state-measure-form`); the discrete EMM at one period is the one-period EMM
  (`mf-ftap-discrete-one-period`); a sampled continuous-time EMM is a discrete one
  (`mf-continuous-emm-sampled`, one direction). `EMMSet` is now `martingaleProbVectors` (it never
  required equivalence); the law of one price and a positive super-replication lower bound
  (`mf-replication-martingale-price`, `mf-superhedging-bounded-below`). Finite-state duality is
  proved in `Risk/Superhedging`. Triangular no-arbitrage is derived from the multi-state FTAP
  (`mf-triangle-arbitrage-ftap`; frictionless trades, positive rates). A finite arbitrage-free
  smile (increasing strikes, non-increasing prices, non-decreasing secant slopes) admits a
  piecewise-linear interpolant that is itself convex and non-increasing on the whole quoted
  range (`mf-piecewise-linear-arbitrage-free-interpolation`, reduced core — the existence half of
  Kahalé's 2004 arbitrage-free interpolation problem for the simplest scheme; his own `C²`
  construction is not formalized).
- **Risk measures** (`risk_measures.json`, `actuarial.json`). Spectral risk on the quantile, with
  ES mixtures coherent (`mf-spectral-es-mixture-coherent`; step spectra only); expectiles strictly
  elicitable (`mf-expectile-elicitable`); the standard-deviation principle is VaR and ES at
  Gaussian loadings (`mf-sd-principle-gaussian-var-es`); log-utility acceptance on positive
  wealth is not a cone, so it induces no coherent risk measure (`mf-utility-acceptance-not-cone`,
  correcting a module that claimed the ADEH characterisation); Gaussian Euler allocation and the VaR gradient
  (`mf-component-var-gaussian-euler`); the discrete ES against the tail mean
  (`mf-discrete-es-vs-tail-mean`); Fissler–Ziegel joint elicitability
  (`mf-fissler-ziegel-joint-elicitability`); the SA-CCR effective notional as a standard deviation
  (`mf-saccr-effnotional-std-dev`); VaR of uncorrelated Gaussian positions through the Herfindahl
  index (`mf-uncorrelated-gaussian-var-herfindahl`); the life annuity-due at constant force
  (`mf-life-annuity-due-constant-force`).
- **Exotics** (`exotic_options.json`, `black_scholes.json`). Margrabe's formula as the expected
  exchange payoff under the two-GBM model (`mf-margrabe-exchange-expected-payoff`), and the
  better-of-two option as the second asset plus Margrabe (`mf-better-of-two-closed-form`, #57), which makes
  Kirk at zero strike exact (`mf-kirk-zero-strike-margrabe`) and gives Stulz's call-on-max its
  better-of-two value and right limit at zero strike under equal carries and positive spread variance
  (`mf-stulz-call-max-zero-strike`), and Stulz's call on the maximum
  for every strike `K > 0` as the discounted expected payoff (`mf-stulz-call-max-expected-payoff`);
  Margrabe under the `S²`-numéraire measure (`mf-margrabe-numeraire-measure`); the geometric Asian price below the arithmetic expected payoff
  (`mf-asian-geom-price-le-arith`); barrier in–out parity at the Black–Scholes price
  (`mf-barrier-inout-parity-bs`); a lookback above the call (`mf-lookback-call-ge-bs-call`); basket
  moments in the joint lognormal model (`mf-basket-moment-match-single-asset`,
  `mf-basket-lognormal-moments`); the chooser as an expected payoff (`mf-chooser-price-bs`, and with its Markov step derived on a
  Brownian filtration, `mf-chooser-brownian-markov`);
  Heynen–Kat under independent drivers as a vanilla value times the probability of no hit
  (`mf-heynen-kat-independent-bs-factor`, `full`); the normalised spread is standard normal
  (`mf-margrabe-normalized-spread-normal`); the GBM log return law (`mf-gbm-log-return-law`);
  the in–out identities of Haug's partial-time-start and Rubinstein–Reiner's binary barrier
  closed forms, the first reduced to the full-life down-and-out form at `t₁ = T`, the second's
  vanilla leg identified with the digital call contract's value
  (`mf-partial-time-barrier-down-add-up`, `mf-binary-barrier-inout-parity`, both `reduced_core`). Both
  closed forms are prices (`mf-partial-time-barrier-price`, `mf-binary-barrier-price`).
  `MargrabeGrounding`'s two existential theorems no longer claim to derive their hypothesis: they
  now exhibit the measure and driver. The Goldman–Sosin–Gatto continuous floating-strike lookback
  closed form dominates the vanilla call struck at the running minimum, via a Mills-ratio
  monotonicity argument on its removable-singularity carry term
  (`mf-continuous-lookback-floating-strike`, `reduced_core`).
  The Broadie–Glasserman–Kou shifted barrier for discretely monitored down-and-out calls
  (`mf-bgk-discrete-barrier-shift`, `reduced_core`) is proved to make the shifted-barrier
  expression tend to `ptDownOutCall` as `m → ∞` (for nonzero spot and barrier; a price reading
  needs `σ > 0`, `0 < T`, positive `S, K, H`, `1 ≤ m` and the shifted barrier at most `K` and
  below the spot). It is invariant under the `(r, σ, T) ↦ (cr, σ√c, T/c)` rescaling for `c > 0`.
  `ptDownOutCall` is spatially homogeneous in `(S, K, H)` for every real `c`. It equals its image
  form for positive `S, K, H, σ`, also with a dividend yield in the printed shape. At `H = 0` it
  is `0`, a junk value, and the BGK knock-in is the whole `bsCallFormula`, also a junk value. The closed
  form `bsCallFormula` obeys the same two rescalings (`bsCallFormula_scale`, `bsCallFormula_timeScale`).
  `mf-continuous-down-out-call` derives the continuous contract value by reflecting the drifted
  Brownian driver for `0 < H < S`, `H ≤ K`, positive volatility and maturity, and zero dividends
  and rebate. For constant yield `q`, `mf-barrier-down-out-image-form` applies the same
  reflection at carry `r − q` and discounts at `r`. Both vanilla terms are values of calls.
  The BGK entry supplies a limit of the shifted formula. The value of `β`, the rate
  of convergence and accuracy against a discretely monitored price remain open in that entry.
  For the discrete arithmetic average-strike Asian call, the signed exponential sum
  has a Gaussian positive-part formula under a separating slope and a root. The
  Black–Scholes specialization derives these and the conditional mean. The price
  exceeds or equals the conditioning bound and the gap is at most half the discounted
  mean absolute regression error. With one fixing the bound equals the forward-start
  market price at the given spot. The entries are `mf-asian-avgstrike-expsum-gaussian-positive-part`,
  `mf-asian-avgstrike-conditioning-lower-bound`, `mf-asian-avgstrike-one-fixing-market-price`
  and `mf-asian-avgstrike-bs-conditioning-bound`. The conditional-variance estimate
  remains open in #606.
- **Structural** (`black_scholes.json`, `binomial.json`). The American put is at least the
  Black–Scholes(–Merton) put (`mf-american-put-ge-bsm-european-put`; strictness is proved on a
  deep-in-the-money strip); its value is unchanged by null-set horizon changes
  (`mf-american-put-ae-horizon-invariance`); Monte Carlo on Mathlib's infinite product
  (`mf-monte-carlo-put-call-consistency`, `mf-monte-carlo-call-clt-variance`, and the draw-generic
  `mf-monte-carlo-sample-mean-consistency`); the rule of two for
  Dupire's ratio on a tilted smile (`mf-dupire-tilted-smile-local-skew`); the LSV coin-toss
  posterior as a conditional expectation (`mf-lsv-coin-toss-posterior-nonflat`; Gyöngy's
  mimicking theorem not proved); the BS PDE in the Brownian coordinate
  (`mf-bs-heat-equation-brownian-coordinate`, replacing `PDEFromIto`'s algebraic restatements; the
  local-martingale statement is not proved); binomial law of one price, American = European call
  on the tree and its CRR limit, and the CRR log-return moments' limit
  (`mf-binomial-law-of-one-price`, `mf-binomial-american-call-eq-european`,
  `mf-crr-american-call-tendsto-bs`, `mf-crr-log-return-moments-limit`).
- **Stochastic foundations** (`stochastic_foundations.json`). The Markov property of Brownian
  motion as conditional freezing (`mf-brownian-markov-condexp`); Doob's decomposition and optional
  sampling for the discrete Snell envelope (attainment only at time 0, in expectation) (`mf-snell-doob-decomposition`,
  `mf-snell-optional-sampling`); the binomial price as a path expectation
  (`mf-binomial-price-path-measure`); merged Poisson arrivals (one-time marginal) and thinning from
  i.i.d. marks, with the jump count of a Merton-type jump-diffusion split by a
  set of jump sizes (`pp-thm-3.3.9`, `mf-poisson-thinning-iid-marks`, `mf-merton-jump-count-split`); Picard iterates as an a.e.
  decomposition (removed on 2026-12-24 with the earlier theory); the Itô–drift expectation identity at
  every `τ ≤ T` for a process with bounded coefficients (`mf-ito-drift-expectation-constructed`;
  #290).
- **Portfolio and performance** (`portfolio_and_performance.json`). Markowitz first-order conditions
  are sufficient for the global minimum, by the convex-QP KKT hub (`mf-markowitz-lagrangian-sufficient`,
  `mf-markowitz-variance-random-returns`, `mf-markowitz-two-asset-variance-of-returns`,
  `mf-markowitz-gmv-equal-marginal-variance`; necessity `mf-markowitz-lagrangian-iff`); risk parity unique,
  for two assets in closed form and for N assets (`mf-risk-parity-two-asset-unique`,
  `mf-risk-parity-n-asset-unique`); Black–Litterman as GLS (`mf-black-litterman-gls-minimizer`);
  the single-index covariance and CAPM beta from returns (`mf-single-index-variance-from-returns`,
  `mf-single-index-beta-capm`); the sigmoid bet size at the z-statistic is the Kelly fraction
  (`mf-bet-size-sigmoid-zscore-kelly`); fractional-differencing weights as a binomial series, and the
  differenced drift estimator's law (`mf-frac-diff-binomial-series`,
  `mf-drift-estimator-differenced-law`); `E|Z| = √(2v/π)` (`mf-gaussian-mean-abs-deviation`); purged
  cross-validation leaves test labels independent of training labels when labels are functions of
  Brownian increments (`mf-purged-cv-no-leakage-brownian`, pairwise;
  `mf-purged-cv-sigma-algebra-independence`, σ-algebras).
- **DeFi and microstructure** (`defi.json`, `market_microstructure.json`). Lending indices as periodic
  compounding against the zero-coupon bond (`mf-compound-borrow-index-continuous-limit`,
  `mf-dai-stability-fee-continuous-rate`); Aave liquidation at `T` as the Merton/KMV default
  probability (`mf-aave-health-factor-terminal-liquidation-probability`; terminal only), and the
  multi-asset health factor bounded two ways (`mf-aave-health-factor-v2-liquidation-bounds`); the
  Compound exchange rate against the borrow index (`mf-compound-exchange-rate-vs-borrow-index`); impermanent
  loss nonpositive, zero iff the price is unchanged (`mf-cpmm-impermanent-loss-nonpositive`, #90);
  the Uniswap v3 position against a covered call, and its price bound
  (`mf-uniswap-v3-position-covered-call`, `mf-uniswap-v3-position-bs-price-bound`, #92); the LP
  value under a lognormal price (`mf-cpmm-lp-expected-value-lognormal`); an AMM arbitrage exists iff
  the pool price differs from the oracle (the direction of the profitable trade is a separate lemma) (`mf-cpmm-arbitrage-iff-price-divergence`); historical-simulation VaR of a v3
  concentrated-liquidity position never exceeds its current value and scales linearly with
  deployed liquidity. For nonnegative scenario square-root prices and `0 < α ≤ 1`, it equals
  the loss at their upper empirical `(1 − α)` quantile
  (`mf-uniswap-v3-concentrated-liquidity-historical-var`). Fees, re-ranging and horizon scaling
  of the historical scenarios are outside this result. Glosten–Milgrom
  quotes as conditional expectations, and the model's witness (`mf-glosten-milgrom-quote-condexp`,
  `mf-glosten-milgrom-model-witness`); Roll's spread from the autocovariance
  (`mf-roll-spread-autocovariance`). Fees, gas and block timing are not modelled.

### The contributor batch, #248–#284 (2026-10-21)

Thirty pull requests by Yang Ye, merged with their commits intact and adjusted in follow-up
commits after the values review of 2026-10-21 (`docs/values-review.md`). Seven entries added, all
`full`; corpus 537 → 544. Six pull requests of the batch are not merged (#270, #271, #275, #277,
#281, #284; the review says why).

- **Schwartz one-factor futures** (`mf-schwartz-futures-price`, `Models/Forwards/SchwartzOneFactor.lean`).
  For the log spot carried in its Ornstein–Uhlenbeck Wiener representation
  `ln S_T = m_T + σ∫₀ᵀ e^{−κ(T−s)} dB_s`, `E[S_T] = exp(m_T + v_T/2)` for `κ > 0`, with
  `m_T = vasicekSDEMean` and `v_T = vasicekSDEVariance` (`schwartzFuturesPrice_eq_integral`): Mathlib's
  `mgf_gaussianReal` at `1` composed with the derived Gaussian law of the representation
  (`vasicekShortRate_hasLaw_gaussian`). The Schwartz (1997) log-price equation is the Vasicek
  equation, solved in `mf-hull-white-rate-equation`. The long-maturity
  limit `tendsto_schwartzFuturesPrice_atTop` (through
  `tendsto_vasicekSDEVariance_atTop` in `Models/Rates/VasicekSDE`) is proved but not benchmarked.
  The expectation is under the given measure, read as the pricing measure; that the futures price
  is `E^Q[S_T]` is a textbook identification. Constant parameters only.
- **CreditMetrics** (`qrm-creditmetrics-default-absorbing-monotone`,
  `qrm-creditmetrics-gaussian-threshold-row-stochastic`, `Risk/Credit/CreditMetrics.lean`). A
  rating-transition matrix is `P ∈ Matrix.rowStochastic ℝ ι`; `P ^ k` stays row-stochastic
  (Mathlib's `Submonoid.pow_mem`), and for an absorbing state `d` the probability `(P ^ k) i d`
  is monotone in `k` (`monotone_pow_apply_absorbing`). Row-wise monotone thresholds
  `z : Fin (m + 1) → EReal` with `z 0 = ⊥` and `z (last) = ⊤` partition `ℝ` into buckets, so the
  bucket probabilities under any probability law sum to one and the threshold matrix is
  row-stochastic (`thresholdMatrix_mem_rowStochastic`); the CreditMetrics case is that theorem
  at `gaussianReal 0 1`. This is one obligor's threshold migration: no copula, no calibration of
  the thresholds to a target matrix, no correlated multi-obligor migration. (The coherence pass
  above adds the calibration and the two-obligor default covariance.)
- **Calendar-spread arbitrage** (`mf-calendar-arbitrage-total-variance`,
  `mf-svi-calendar-free-iff`, `Models/ModelFree/CalendarArbitrage.lean`; Gatheral–Jacquier 2014,
  Lemma 2.1). Calls on a real martingale are non-decreasing in maturity (conditional Jensen,
  `ConvexOn.map_condExp_le`); with zero rates the Black–Scholes call depends only on total
  variance and is strictly increasing in it, so call prices rise with maturity at every strike iff
  `t ↦ w(k, t)` rises at every `k`, and likewise for a raw-SVI family. Both are stated on
  maturities `t > 0` (`MonotoneOn … (Ioi 0)`), with total variance positive there and nothing
  assumed at `t ≤ 0`, so the flat `w = σ²t` is covered. Not proved: the local-variance
  characterisation, and the SSVI surface with its calendar-spread conditions (a single SSVI slice
  is `mf-ssvi-tail-condition`). The slice-crossing quartic is `mf-svi-crossing-quartic`.
- **SA-CCR** (`mf-saccr-ead-mono`, `mf-saccr-effnotional-diversification-bound`,
  `Risk/SACCRExposure.lean`). `EAD = α·(RC + PFE)` is nondecreasing in `RC` and in `PFE`
  for `α ≥ 0`, with `RC` and `PFE` free real numbers. `effNotionalIR D₁ D₂ D₃ =
  √(D₁² + D₂² + D₃² + 1.4·D₁·D₂ + 1.4·D₂·D₃ + 0.6·D₁·D₃)` is the Basel CRE52.57 interest-rate
  effective notional of a hedging set's three maturity buckets, and it never exceeds
  `|D₁| + |D₂| + |D₃|` (`effNotionalIR_le_abs_add`). With one bucket empty it is the two-bucket
  form `effNotionalPair` at `ρ = 0.7` or `0.3` (`effNotionalIR_third_zero`,
  `effNotionalIR_second_zero`). The bucket notionals themselves, the add-on and the PFE
  multiplier are not formalized.

Library modules the batch added without corpus entries, each stating its own scope (the coherence
pass the same day gave each a corpus entry or a library consumer; see the section above):
`Probability/Gaussian/BivariateNormalCDF` (the standard `N₂`, its law, margins, covariance, symmetries
and the `r = 0, ±1` cases), `Probability/Dependence/GaussianCopula`, `Probability/Laws/GammaPoissonMixturePgf`
(the Gamma MGF, which Mathlib lacks, and the Poisson–Gamma mixture as an iterated integral),
`Probability/Brownian/SDE/OUSpectral` (the OU generator on Hermite polynomials), `Models/StochVol/LSVLeverage`,
`Probability/Laws/Estimation`, `Probability/Brownian/Ito/ItoFormulaAdaptedDriftConstructed` (the integrated Itô–drift
identity for the constructed process, with no hypothesized `M`), `Models/LocalVol/ForwardSmile`,
`Models/BlackScholes/KirkSpreadApproximation`, `Models/BlackScholes/StulzTwoAssetRainbow`,
`Models/BlackScholes/HeynenKatTwoAssetBarrier`, `Models/BlackScholes/BasketMomentMatching`,
`FixedIncome/{Inflation, CVA, DefaultDensity, TimingAdjustment, VasicekMarketPriceOfRisk,
NelsonSiegelSvensson, ABCDVolatility, GSRPiecewiseVol}`, `RiskMeasures/{DiscreteVaR, TrancheLoss,
JointElicitability, ComponentVaR}`, `Portfolio/{SingleIndexModel, ConvexQPKKT}`,
`Markets/Microstructure/RollSpread`, `Performance/{FracDiffWeights, LabelUniqueness, BetSizeSigmoid,
PurgedCV}`, `DeFi/{UniswapMechanics, Aave, Compound, Dai}` and
`Commodities/{FisherSraffaOwnRate, TheoryOfStorage, AR1OUCalibration}`. The batch also reworked
`Models/Rates/Bootstrapping` (the induction at the prefix it is fed, instantiated with the FRA and
swap strips, on `Probability/Analysis/Bisection`) and deduplicated `HullWhiteCalibration` and
`ItoFormulaAdaptedDrift` against `VasicekSDEGaussian` and `AdaptedDrift`.

### The CIR loadings solve their term-structure equations (2026-10-14)

Two entries added, `mf-cir-bond-loading-riccati` and `mf-cir-bond-level-loading` (both `full`).
Corpus 535 → 537.

`Models/Rates/CIRRiccati.lean`, in the affine form `P(0,T) = exp(A(T) − B(T)·r₀)`: with
`γ = √(κ² + 2σ²)` and `D(T) = (γ + κ)(e^{γT} − 1) + 2γ`, the closed form `B(T) = 2(e^{γT} − 1)/D(T)`
satisfies `B(0) = 0` and `B' = 1 − κB − ½σ²B²` at every `T`, for `κ² + 2σ² > 0`
(`hasDerivAt_cirBondB`), and `A(T) = (2κθ/σ²)·log(2γe^{(κ+γ)T/2}/D(T))` satisfies `A(0) = 0` and
`A' = −κθB`, for `σ ≠ 0` (`hasDerivAt_cirBondA`). `A` is the log of the factor that `vasicekBondA`
calls `A`. Like `hasDerivAt_vasicekSDEMean`, this checks a closed form against its equation;
the Vasicek counterpart of `B` is `vasicekBondB`, which it equals at `σ = 0` (not yet stated). Only
these equations are proved here; that the closed form is the bond price was proved later
(`mf-cir-bond-expectation`).

### The variance swap on one process, under one measure (2026-10-08)

Five entries added and one restated, all `full`: `mf-jump-diffusion-terminal-law`,
`mf-jump-diffusion-log-contract-on-process`, `mf-jump-diffusion-log-contract-below-discrete-swap`,
`mf-black-scholes-log-contract-discrete-swap` and `mf-merton-log-contract-variance`; the headline
`mf-jump-diffusion-variance-swap-vs-log-contract` now states the log contract and the realized
variance of the same process under the same measure, at every sampling frequency. Corpus 530 → 535.
`Models/Jumps/JumpDiffusionProcess.lean` gains the law of `X_t`, and
`Models/Jumps/JumpDiffusionVarianceSwap.lean` the process section and the two models.

- The law of the process. `X_t` has the log-return law over `t`
  (`JumpDiffusionProcess.hasLaw`, Mathlib's `HasLaw.congr`), so statements about the law become
  statements about the process (`HasLaw.integral_comp`); `JumpDiffusionProcess.integral_exp` is
  now read off it.
- The log contract on the process. For a jump law whose moment-generating function is finite near
  `0` and at `1`, `S > 0` and `T > 0`, if `e^{−rt}Se^{X_t}` is a `P`-martingale, the log contract on
  `S_T = Se^{X_T}`, scaled as a variance rate, has expected payoff `σ² + 2ΛE[e^J − 1 − J]` under `P`
  (`JumpDiffusionProcess.integral_logContract_of_martingale`): the martingale forces the
  compensated drift (`martingale_iff`), and the law of `X_T` does the rest.
- At every sampling frequency. Under the same hypotheses, along `n + 1` equal steps of `[0, T]`,
  the log contract minus the expected realized variance per unit time, both under `P`, is
  `2ΛE[e^J − 1 − J − J²/2] − (b + ΛE[J])²T/(n + 1)`
  (`JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale`): the jump bias less a
  discrete-sampling term `≥ 0`. It tends to the jump bias
  (`tendsto_logContract_sub_realizedVariance_of_martingale`).
- The sign of `E[e^J − 1 − J − J²/2]`, the bias per unit of `2Λ`, as a fact about the jump law:
  `≤ 0` for jumps `≤ 0` (`integral_jumpBias_nonpos`), `< 0` if moreover `ν{J < 0} ≠ 0` and the
  moment-generating function is finite near `0` (`integral_jumpBias_neg`). So for
  downward jumps the log contract is at most the expected realized variance per unit time at every
  `n`, strictly if `Λ > 0` and `ν{J < 0} ≠ 0`
  (`logContract_le_realizedVariance_of_martingale`, `logContract_lt_realizedVariance_of_martingale`).
- Black–Scholes. For a filtered pre-Brownian motion and `S_t = Se^{(r − σ²/2)t + σB_t}`, the log
  contract is `σ²` and the difference is `−(r − σ²/2)²T/(n + 1)`
  (`IsFilteredPreBrownian.logContract_realizedVariance`), the case `Λ = 0` through
  `IsFilteredPreBrownian.jumpDiffusionProcess`.
- Merton, at the level of the law. With log-jumps `N(log(1 + k) − δ²/2, δ²)`, `k > −1`, at the drift
  `r − σ²/2 − Λk`, `S > 0` and `τ > 0`, the log contract is `σ² + 2Λ(k − log(1 + k) + δ²/2)` and the
  variance per unit time `σ² + Λ((log(1 + k) − δ²/2)² + δ²)` (`mertonJump_logContract_variance`); a
  Merton `JumpDiffusionProcess` is not constructed.

Safe wording: "for a jump-diffusion process (a hypothesis structure) under a measure that makes the
discounted price a martingale, with a jump law whose moment-generating function is finite near `0`
and at `1`, the log contract on the terminal price minus the expected realized variance per unit
time along `n + 1` equal steps is the jump bias `2ΛE[e^J − 1 − J − J²/2]` less
`(b + ΛE[J])²T/(n + 1)`, at every `n`; for downward jumps the log contract is at most the discretely
sampled swap at every `n`".
Not covered:
- the existence of a `JumpDiffusionProcess` with jumps;
- measures that move `Λ` or `ν`: `P` keeps the characteristics of `X`;
- the realized variance itself rather than its expectation.

### Variance swaps with jumps: the log contract against the variance (2026-10-08)

Eight entries added, all `full`: `mf-log-contract-any-law`, `mf-jump-diffusion-log-return-mean`,
`mf-jump-diffusion-log-return-variance`, `mf-jump-diffusion-log-contract`,
`mf-jump-diffusion-log-contract-jump-bias`, `mf-jump-diffusion-log-contract-downward-jumps`,
`mf-jump-diffusion-realized-variance` and `mf-jump-diffusion-variance-swap-vs-log-contract`.
Corpus 522 → 530. New files `Models/Jumps/JumpDiffusionMoments.lean` (the moments of the law) and
`Models/Jumps/JumpDiffusionVarianceSwap.lean`; `Models/ModelFree/VarianceSwap.lean` gains the
model-free log contract, and `Models/Jumps/JumpDiffusionProcess.lean` the law-level facts the
moments need (the exponential moments pass from the jumps to the log-return, the cgf is `κ(θ)τ`
near `0`, `κ` is differentiable, and the forward is the mean at the compensated drift), which
`JumpDiffusionIdentifiability`, `JumpDiffusionEsscher` and `JumpDiffusionIncompleteness` now use
in place of inline copies.

- Under any law. For a log-return `Y` with `E|Y| < ∞` and `E[e^Y] < ∞`, and `S > 0`, the log
  contract on the forward `F = Se^{rτ}` has expected payoff `rτ − E[Y] + (e^{−rτ}E[e^Y] − 1)`
  (`integral_logContract`); when the forward is the mean of `S_τ` the expected payoff is the gap
  `rτ − E[Y] = log F − E[log S_τ]` (`integral_logContract_of_integral_exp`).
- The moments of the jump-diffusion log-return, for a jump law with a moment-generating function
  finite near `0`. The first two cumulants per unit time are `κ'(0) = b + ΛE[J]`
  (`deriv_jumpDiffusionExponent_zero`) and `κ''(0) = σ² + ΛE[J²]`
  (`iteratedDeriv_two_jumpDiffusionExponent_zero`). The mean and the variance are the first two
  derivatives at `0` of the cumulant generating function `κ(θ)τ` (Mathlib's `deriv_cgf_zero` and
  `variance_tilted_mul`): `E[Y] = (b + ΛE[J])τ` (`integral_id_jumpDiffusionIncrementLaw`) and
  `Var[Y] = (σ² + ΛE[J²])τ` in Mathlib's `Var` (`variance_id_jumpDiffusionIncrementLaw`); the
  second moment follows as the variance plus the squared mean (`integral_sq_jumpDiffusionIncrementLaw`,
  Mathlib's `variance_eq_sub`).
- The log contract. At the compensated drift, with `E[e^J] < ∞`, `S > 0` and `τ > 0`,
  `(2/τ)·E[log(F/S_τ) + (S_τ − F)/F] = σ² + 2ΛE[e^J − 1 − J]` (`jumpDiffusion_logContract`); it
  differs from `Var[Y]/τ = σ² + ΛE[J²]` by the jump bias `2ΛE[e^J − 1 − J − J²/2]`
  (`jumpDiffusion_logContract_sub_variance`), which is `≤ 0` when the jumps are `≤ 0`
  (`jumpDiffusion_logContract_le_variance`, from `MathFinLib.exp_le_quadratic_of_nonpos`, the reverse of
  Mathlib's `Real.quadratic_le_exp_of_nonneg`; `E[e^J] < ∞` then follows), and `< 0` if moreover
  `Λ > 0` and `ν{J < 0} ≠ 0` (`jumpDiffusion_logContract_lt_variance`, from
  `MathFinLib.exp_lt_quadratic_of_neg`).
- The realized variance. For any process whose increments have laws that depend only on their
  length, the expected sum of `f` of the increments along `n + 1` equal steps of `[0, T]` is `n + 1`
  times the mean of `f` over one step (`integral_sum_comp_increment_equipartition`). For a
  `JumpDiffusionProcess` the expected realized variance is
  `(σ² + ΛE[J²])T + (b + ΛE[J])²T²/(n + 1)`
  (`JumpDiffusionProcess.integral_sum_sq_increment_equipartition`), which tends to `(σ² + ΛE[J²])T`
  whatever the drift (`tendsto_integral_sum_sq_increment_equipartition`). Black–Scholes is the case
  without jumps, from the same first identity (`VarianceSwapEquivalence`). So the log contract minus the
  expected realized variance per unit time tends to the jump bias, where Black–Scholes has `0`
  (`VarianceSwapEquivalence`); since corpus 535 this is stated on the process under one measure
  (the section above).

Safe wording: "for a jump law whose moment-generating function is finite near `0` and at `1`, the
log contract at the compensated drift has expected payoff `σ² + 2ΛE[e^J − 1 − J]` per unit time,
while the expected realized variance per unit time of a jump-diffusion process (a hypothesis
structure) along equipartitions tends to `σ² + ΛE[J²]` whatever the drift; the log contract misses
that limit by the jump bias `2ΛE[e^J − 1 − J − J²/2]`, is at most it for jumps `≤ 0`, and is
strictly below it when moreover `Λ > 0` and the jumps are negative with positive probability".
Not covered:
- the existence of a `JumpDiffusionProcess` with jumps: a hypothesis when this was written, proved
  since for every jump rate by `exists_jumpDiffusionProcess`;
- the log contract stated on the process (`S_T = Se^{X_T}` under `P`, with the discounted price a
  martingale): done at corpus 535 (the section above);
- pricing measures that change `Λ` or `ν`, such as the Esscher transform: the comparison keeps the
  jump characteristics of `X`;
- that the jump bias is nonzero for a general jump law: its integrand has the sign of `x`, so a
  two-sided jump law can cancel it;
- realized variance along arbitrary partitions, and its `L²` limit: with jumps that limit is the
  random quadratic variation `σ²T + Σ_{i≤N_T} J_i²`, not the constant `(σ² + ΛE[J²])T`
  (`E[(RV_n − (σ² + ΛE[J²])T)²] → ΛE[J⁴]T`), unlike Black–Scholes (`VarianceSwapDriftImmunity`);
- the pricing of the log contract by options: the pointwise Carr–Madan strip exists
  (`carrMadan_log_spanning`, `mf-carr-madan-log-contract`), but neither its expectation under the
  jump-diffusion law nor the hedging error with jumps is formalized;
- jump laws whose moment-generating function is infinite on one side of `0`: the mean needs only
  `E|J| < ∞` and the variance `E[J²] < ∞`, but the cumulant route needs the moment-generating
  function near `0`.

### Convexity in the strike under any law, strictly with a Gaussian part (2026-10-08)

Five entries added, all `full`: `mf-call-price-convex-in-strike`,
`mf-jump-diffusion-density-positive`, `mf-jump-diffusion-call-convex-strike`,
`mf-black-scholes-call-strictly-convex-strike` and `mf-merton-call-strictly-convex-strike`. Corpus
517 → 522. New file `Models/Jumps/JumpDiffusionStrikeConvexity.lean`;
`Models/BlackScholes/StrikeConvexity.lean`, `Models/Jumps/JumpDiffusionDensity.lean` and
`Models/BlackScholes/Call.lean` gain the general facts.

- Under any law. For an integrable `X` under a finite measure, `k ↦ ∫ (X − k)⁺ dμ` is convex
  (`convexOn_integral_call`, Mathlib's `integral_convexOn_of_integrand_ae` for the call payoff):
  the convexity of the payoff (`convexOn_call_payoff`) survives integration. It is strictly convex
  on a convex set of strikes `s` where `μ{k₁ < X < k₂} ≠ 0` for `k₁ < k₂` in `s`
  (`strictConvexOn_integral_call`): the butterfly payoff with distinct strikes is nonnegative and
  positive between its outer strikes.
- The Breeden–Litzenberger chain, no longer a loop through the closed-form sign.
  `convexOn_bsCallFormula_K` is now the first lemma for the standard normal law
  (`integral_bsCall_payoff_eq_bsCallFormula`, `integrable_bsTerminal_gaussianReal`), not the second-derivative
  test. So `lognormalTerminalPDF_nonneg_via_strike_convexity` derives the sign of the lognormal
  density from the convexity of the payoff and the positivity of the standard normal law (used as
  `ϕ ≥ 0` inside `bs_call_formula`); before, the convexity was proved from that sign. The direct
  proof `lognormalTerminalPDF_nonneg` uses the same positivity, so the two routes share their
  root.
- A positive density. With `σ ≠ 0` and `τ > 0` the log-return density of a jump-diffusion is
  positive, for any jump law (`jumpDiffusionDensity_pos`), so the price charges every interval of
  positive strikes (`jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero`).
- The jump-diffusion call. With a finite forward it is convex in the strike for every `σ`
  (`convexOn_jumpDiffusionCallPrice_strike`), and with `σ ≠ 0`, `τ > 0` and `S > 0` strictly convex
  on `(0, ∞)` (`strictConvexOn_jumpDiffusionCallPrice_strike`). The Black–Scholes price
  (`strictConvexOn_bsCallFormula_K`) and Merton's series at every expected jump count
  (`mertonCallFormula_strictConvexOn_strike`) inherit it through `jumpDiffusionCallPrice_zero` and
  `jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`. `StrictConvexOn.smul`, the strict
  counterpart of Mathlib's `ConvexOn.smul`, carries the discount factor.

Safe wording: "for any law with a finite mean the call price is convex in the strike, and strictly
convex where the law charges every interval of strikes; a jump-diffusion with a Gaussian part has a
positive density at every horizon `τ > 0`, so with a positive spot and a finite forward its call
price is strictly convex in the strike on `(0, ∞)` for any jump law, and so are the Black–Scholes
price and Merton's series". Not covered:
- the converse, that strict convexity on an interval forces the law to charge each subinterval;
- strict convexity without a Gaussian part (`σ = 0`), which depends on the jump law;
- the signs of the digital price, `0 < D < e^{−rτ}`.

### The law of the price, as a measure (2026-10-08)

Entries, all `full`: `mf-jump-diffusion-price-law`, `mf-black-scholes-price-law` and
`mf-merton-price-law`. The change of variables below had an entry of its own until 2026-12-25; it is
a step of the first. Files:
`Models/Jumps/JumpDiffusionDensity.lean` and `Models/Jumps/JumpDiffusionDigital.lean`.

- The change of variables. For any `f` and `S > 0`, the image of `f(y) dy` under `y ↦ Seʸ` is
  `f(log(K/S))/K dK` on `(0, ∞)` (`map_mul_exp_withDensity`, from Mathlib's
  `lintegral_image_eq_lintegral_abs_deriv_mul`; `y ↦ Seʸ` is a bijection of `ℝ` onto `(0, ∞)`
  with derivative `Seʸ`). Negative values of `f` count as density `0` on both sides.
- The jump-diffusion price. With `σ ≠ 0`, `τ > 0` and `S > 0` the price `Seʸ` has the law
  `f(log(K/S))/K dK` on `(0, ∞)` (`jumpDiffusionIncrementLaw_map_mul_exp`). The density of the
  price that the second strike derivative of the call reads off, strike by strike, is the density
  of the law of the price.
- Black–Scholes. Without jumps, at the drift `r − σ²/2` and with `σ > 0`, the price has the law
  `lognormalTerminalPDF(K) dK` on `(0, ∞)`, and the formula, nonnegative there, integrates to one
  (`jumpDiffusionIncrementLaw_zero_map_mul_exp`, `lognormalTerminalPDF_nonneg`,
  `lintegral_lognormalTerminalPDF_eq_one`). These are the two facts `BreedenLitzenberger.lean`
  states it does not prove.
- Merton. With Gaussian log-jumps (`k > −1`), `σ > 0` and any drift `b`, the price has the law
  `mertonTerminalPDF(K) dK` on `(0, ∞)` at the parameter `r = b + σ²/2 + Λk`, and the mixture,
  nonnegative there, integrates to one (`jumpDiffusionIncrementLaw_gaussian_map_mul_exp`,
  `mertonTerminalPDF_nonneg`, `lintegral_mertonTerminalPDF_eq_one`).

Each identification of densities is pointwise on `(0, ∞)` (the earlier sections), and two
`withDensity` measures agree when their densities agree almost everywhere (Mathlib's
`withDensity_congr_ae`); integrating to one is the mass of the image of a probability measure
(`lintegral_eq_one_of_map_eq_withDensity`). Each "integrates to one" is a lower Lebesgue integral
of `ofReal` of the formula, which is the integral of the formula because the formula is
nonnegative on `(0, ∞)`.

Safe wording: "the price `Seʸ` of a jump-diffusion with a Gaussian part has the density
`f(log(K/S))/K` on `(0, ∞)`; without jumps, at the drift `r − σ²/2`, this is the lognormal density
`lognormalTerminalPDF`, and with Gaussian log-jumps it is Merton's Poisson mixture
`mertonTerminalPDF` at `r = b + σ²/2 + Λk`, each a probability density". Not covered: moments of the price computed from these densities (the library computes
them from the log-return law, `mgf_id_jumpDiffusionIncrementLaw`).

### Kinks: the call price is differentiable in the strike exactly where the law has no atom (2026-10-08)

Four entries added, all `full`: `mf-call-strike-differentiable-iff-no-atom`,
`mf-jump-diffusion-call-differentiable-iff`, `mf-jump-diffusion-call-kink` and
`mf-cash-digital-strike`. Corpus 509 → 513. `Models/ModelFree/CallSpreadDigital.lean`,
`Models/Jumps/JumpDiffusionDensity.lean`, `Models/Jumps/JumpDiffusionDigital.lean` and
`Models/BlackScholes/StrikeGreeks.lean` gain the results.

- The left spread. For a measurable, integrable `X` under a finite measure, the call spread just
  below the strike, `(C(K − h) − C(K))/h`, tends to `μ{X ≥ K}` as `h ↓ 0`
  (`tendsto_call_spread_left`, dominated convergence as for `tendsto_call_spread`). So the left
  strike derivative is `−μ{X ≥ K}` and the right one `−μ{X > K}`.
- Differentiability iff no atom. The call price `C(k) = ∫ (X − k)⁺ dμ` is differentiable at `K` iff
  `μ{X = K} = 0` (`differentiableAt_integral_call_iff`): a derivative makes the two one-sided
  slopes equal (Mathlib's `HasDerivAt.tendsto_slope_zero_right` and `tendsto_slope_zero_left`),
  and they differ by the mass of the atom.
- The jump-diffusion call. For `S, K > 0` and a finite forward, the call price function is
  differentiable at `K` iff the log-return law has no atom at `log(K/S)`
  (`differentiableAt_jumpDiffusionCallPrice_strike_iff`; the call price is `e^{−rτ}` times the
  undiscounted call price of `Seʸ`, `jumpDiffusionCallPrice_eq_mul_callTransform`). Without a Gaussian part the law has an
  atom at `bτ` of mass at least `e^{−Λτ}`, the probability of no jump
  (`ofReal_exp_le_jumpDiffusionIncrementLaw_singleton`: given the jumps the law is a point mass,
  Mathlib's `gaussianReal_zero_var`). So with `σ = 0` the call price has a kink at the strike
  `Se^{bτ}` (`not_differentiableAt_jumpDiffusionCallPrice_strike`).
- The Black–Scholes digital in the strike. `∂_K (e^{−rτ}Φ(d₂)) = −e^{−rτ}ϕ(d₂)/(Kσ√τ)`
  (`hasDerivAt_bsCashDigitalFormula_K`), the strike Greek missing from `DigitalGreeks`. The second strike
  derivative of the call, `hasDerivAt_deriv_bsCallFormula_K`, is now this lemma negated, and Merton's
  digital series is the Poisson mixture of `bsCashDigitalFormula` (section below).

Safe wording: "for an underlying with a finite mean, the call price is differentiable in the
strike exactly where the law of the underlying has no atom, its one-sided strike derivatives being
minus the digitals of `X > K` and `X ≥ K`; a jump-diffusion with a finite forward and without a
Gaussian part has an atom at the no-jump outcome, so its call price has a kink at the strike
`Se^{bτ}`". Not covered:
- the other atoms of a law with `σ = 0` (at `bτ` plus the atoms of the convolution powers of `ν`);
- the size of the kink as a statement about the jump-diffusion call price (it follows from the
  general one-sided limits, applied to `Seʸ`).

### Merton's digital and Merton's density: the strike derivatives of Merton's series (2026-10-08)

Three entries added, all `full`: `mf-merton-strike-derivatives`, `mf-jump-diffusion-merton-digital`
and `mf-jump-diffusion-merton-density`. Corpus 506 → 509. New file
`Models/Jumps/MertonStrikeGreeks.lean`; `Models/Jumps/JumpDiffusionDigital.lean` gains the
identifications.

- The series in the strike. Merton's call series `C(K) = ∑ₙ wₙ C_BS(S·cₙ, K, σₙ)` is
  differentiated term by term in the strike, as the Merton Greeks differentiate it in the spot
  (`hasDerivAt_tsum_of_isPreconnected`). For `S, σ, T, K > 0` and `k > −1`:
  `∂C/∂K = −mertonDigitalFormula`, with `mertonDigitalFormula = ∑ₙ wₙ e^{−rT}Φ(d₂ⁿ)`
  (`hasDerivAt_mertonCallFormula_strike`, each term by `hasDerivAt_bsCallFormula_K`), the Poisson mixture of
  the Black–Scholes digitals `bsCashDigitalFormula`; and `∂²C/∂K² = e^{−rT}·mertonTerminalPDF`, with
  `mertonTerminalPDF = ∑ₙ wₙ·lognormalTerminalPDF(S·cₙ, r, σₙ, T, K)`
  (`hasDerivAt_mertonDigitalFormula_strike`, `hasDerivAt_deriv_mertonCallFormula_strike`, each term
  by `hasDerivAt_bsCashDigitalFormula_K`). The derivative bounds are `wₙe^{−rT}` and, on `(K/2, ∞)`,
  `wₙe^{−rT}/((K/2)σ√T)`; the Poisson weights sum to one (Mathlib's `hasSum_one_poissonMeasure`).
- Merton's digital. For `σ > 0`, `k > −1`, `S, K > 0` and `τ > 0`, with Gaussian log-jumps
  `N(log(1 + k) − δ²/2, δ²)` at the compensated drift `b = r − σ²/2 − Λk`, the jump-diffusion
  digital price is `mertonDigitalFormula` at the expected jump count `Λτ`
  (`jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalFormula`). The digital price
  is minus the strike derivative of the call price, and near `K` the call price is Merton's series
  (`jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`); `HasDerivAt.unique` compares the two
  derivatives.
- Merton's density. With the same jumps and any drift `b`, the density of the price at `K`,
  `f(log(K/S))/K`, is `mertonTerminalPDF` at the parameter `r = b + σ²/2 + Λk`
  (`jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF`): the strike derivative of the digital
  price discounted at `r` is `−e^{−rτ}f(log(K/S))/K`, and near `K` that digital price is Merton's
  digital series. The density does not involve `r`, and every drift `b` is the compensated drift
  for `r = b + σ²/2 + Λk`, so the identity holds at every drift; `r` is the interest rate only when
  `b` is the model's compensated drift.

Neither identification integrates a payoff against a Gaussian or convolves Gaussians: both are read
off Merton's call series. The only Gaussian computation in the chain is the Gaussian smoothing
behind that series, which the library had derived from the general jump-diffusion.

Safe wording: "Merton's call series has strike derivative minus the Poisson mixture of
Black–Scholes digitals and second strike derivative the discounted Poisson mixture of lognormal
density formulas; with Gaussian log-jumps `N(log(1 + k) − δ²/2, δ²)` (`k > −1`) and `σ > 0`, these
mixtures at maturity `τ` and expected jump count `Λτ` are the digital price (at the compensated
drift) and the density of the price (at every drift) of the jump-diffusion". Not covered:
- the put's strike derivatives and the put digital;
- strike derivatives for jump laws other than Gaussian, beyond the general
  `breedenLitzenberger_jumpDiffusion`.

### The density of a jump-diffusion log-return; Breeden–Litzenberger with jumps (2026-10-08)

Three entries added, all `full`: `mf-jump-diffusion-density`, `mf-breeden-litzenberger-jump-diffusion`
and `mf-black-scholes-lognormal-density`. Corpus 503 → 506. New file
`Models/Jumps/JumpDiffusionDensity.lean`, which holds the facts about the law; the option prices
are in `Models/Jumps/JumpDiffusionDigital.lean`. The no-atom lemma of the digital rung moved to the
density file, where it is a corollary of the density, and `mf-jump-diffusion-digital-strike-derivative`
now states it.

- The law is a Gaussian mixture. Given the jump count `n` and the jump sizes `j`, the log-return
  is `N(bτ + ∑_{i<n} jᵢ, σ²τ)` (Mathlib's `gaussianReal_map_const_mul` and
  `gaussianReal_map_const_add`). So the law is the mixture of these Gaussian laws over
  `Poisson(Λτ) ⊗ ν^ℕ` (`jumpDiffusionIncrementLaw_apply`, for every `σ`).
- The density. For `σ ≠ 0` and `τ > 0` the law is `f(y) dy`, with `f` the mixture of the normal
  densities (`jumpDiffusionDensity`, `jumpDiffusionIncrementLaw_eq_withDensity`, by Tonelli). `f`
  is continuous by dominated convergence, since a normal density is at most `1/√(2πv)`
  (`continuous_jumpDiffusionDensity`). The jump law is arbitrary and needs no moment condition; for
  lognormal jumps `f` is Merton's (1976) Poisson mixture of normal densities (stated in price form,
  `jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF`). So the law has no
  atoms (`nullSingletonClass_jumpDiffusionIncrementLaw`, from Mathlib's
  `nullSingletonClass_withDensity`).
- The tail of a law with a density. For any law `f(y) dy` with `f ≥ 0` integrable, `x ↦ P(Y > x)`
  has derivative `−f(a)` at every `a` where `f` is continuous
  (`hasDerivAt_measureReal_Ioi_withDensity`, from Mathlib's
  `intervalIntegral.integral_hasDerivAt_right`).
- Breeden–Litzenberger with jumps. For `S > 0` and `K > 0` the digital price has strike derivative
  `−e^{−rτ}f(log(K/S))/K` (`hasDerivAt_jumpDiffusionDigitalPrice_strike`). So `f(log(K/S))/K` is
  the derivative at `K` of the distribution function of the price `Seʸ`. With a finite forward the
  strike derivative of the call is `−D` at every strike, so
  `∂²C/∂K² = e^{−rτ}f(log(K/S))/K` (`breedenLitzenberger_jumpDiffusion`).
- The lognormal density, read off. Without jumps, at the drift `r − σ²/2` and with `σ > 0`, the call
  price function is `bsCallFormula` near `K` (`jumpDiffusionCallPrice_zero`), so its second strike
  derivative is also `e^{−rτ}·lognormalTerminalPDF` (`breedenLitzenberger`). The two derivatives
  are equal (`HasDerivAt.unique`), so `f(log(K/S))/K = lognormalTerminalPDF`
  (`jumpDiffusionDensity_div_eq_lognormalTerminalPDF`). The formula of `BreedenLitzenberger.lean`
  is therefore the density of the price, which `breedenLitzenberger` alone does not show.

Safe wording: "with a Gaussian part, the log-return law of a jump-diffusion has a continuous
density, the mixture over the jumps of normal densities, for any jump law; the strike derivative of
the digital price is minus the discounted density of the price, and with a finite forward the
second strike derivative of the call price is the discounted density of the price
(Breeden–Litzenberger with jumps); without jumps, at the drift `r − σ²/2`, that density is the
lognormal density of `breedenLitzenberger`". Not covered:
- smoothness of the density beyond continuity;
- `σ = 0` beyond the atom at `bτ` and the kink it causes (kinks section above).

### Digital options: minus the strike derivative of the call (2026-10-08)

Three entries added, all `full`: `mf-call-strike-derivative`,
`mf-jump-diffusion-digital-strike-derivative` and `mf-jump-diffusion-digital-black-scholes`. Corpus
500 → 503. New file `Models/Jumps/JumpDiffusionDigital.lean`; `Models/ModelFree/CallSpreadDigital.lean`
gains the general strike derivative.

- The strike derivative in general. Where a measurable, integrable `X` has no atom at `K`, the
  undiscounted call price `C(k) = ∫ (X − k)⁺ dμ` is differentiable at `K`, and
  `C'(K) = −μ{X > K}` (`hasDerivAt_integral_call`, by Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_lip`). At an atom only the right derivative is claimed
  here (`tendsto_call_spread`); the left one and the kink came later (kink section above).
- No atoms with a Gaussian part. For `σ ≠ 0` and `τ > 0` the jump-diffusion log-return law has no
  atoms (`nullSingletonClass_jumpDiffusionIncrementLaw`). Since the density rung (above) this is a
  corollary of the density; the first proof used that, given the jumps, the log-return is affine
  in the standard normal sample with slope `σ√τ`.
- The jump-diffusion digital. With a finite forward the call price function is therefore
  differentiable in the strike at every `K`, and `∂C/∂K = −D`
  (`hasDerivAt_jumpDiffusionCallPrice_strike`). Here `D = e^{−rτ}P(Se^Y > K)` is the price of the
  cash-or-nothing digital (`jumpDiffusionDigitalPrice`).
- Black–Scholes from the strike derivative. Without jumps, `D = e^{−rτ}Φ(d₂)`
  (`jumpDiffusionDigitalPrice_zero`). The function has two derivatives at `K`, `−D` and
  `−e^{−rτ}Φ(d₂)` (from `hasDerivAt_bsCallFormula_K`), and they are equal. `bs_cash_or_nothing_formula`
  computes the same value as a Gaussian integral, and the two derivations agree.

Safe wording: "where the law of the underlying has no atom at the strike, minus the strike
derivative of the call price is the digital price; a jump-diffusion with a Gaussian part has no
atoms, so with a finite forward its digital price is minus the strike derivative of its call price
at every strike; without jumps this gives the Black–Scholes digital `e^{−rτ}Φ(d₂)`". Merton's
series for the jump-diffusion digital came later (Merton section above).

### Incompleteness at one date: call prices determine the law, the law determines the characteristics (2026-10-08)

Four entries added, all `full`: `mf-call-spread-digital`, `mf-call-prices-determine-law`,
`mf-jump-diffusion-identifiability` and `mf-jump-diffusion-incompleteness`. Corpus 496 → 500.
Files: `Models/ModelFree/CallSpreadDigital.lean`, `Models/Jumps/JumpDiffusionIdentifiability.lean` and
`Models/Jumps/JumpDiffusionIncompleteness.lean`. The local uniqueness lemma of
`Probability/Laws/Esscher.lean` now holds for finite measures, not only probability laws, and the same
file has the unnormalized Esscher transform `(∫ e^f dμ)·μ.tilted f = e^f·μ`
(`ofReal_integral_exp_smul_tilted`).

- Call spreads and the digital. For a measurable, integrable `X` under a finite measure, the
  bull-call spread `(C(K) − C(K + h))/h` tends to `μ{X > K}` as `h ↓ 0` (`tendsto_call_spread`).
  The spread payoff is at most `1` in absolute value, because the call payoff is `1`-Lipschitz in
  the strike (`abs_call_payoff_sub_le`, from Mathlib's `abs_max_sub_max_le_abs`), and tends
  pointwise to the digital payoff. So
  call prices at every strike `K > 0` determine the law of a log-return with a finite forward
  (`measure_eq_of_integral_call_eq`): the first-order Breeden–Litzenberger, for any law with a
  finite forward. The second-order form is `breedenLitzenberger_jumpDiffusion` for jump-diffusions
  with a Gaussian part (density rung, above) and `breedenLitzenberger` for Black–Scholes.
- The law determines the drift, the Gaussian variance and the Lévy measure. The characteristic
  exponent is `ψ(u) = ibu − σ²u²/2 + ∫ (e^{iux} − 1) Π(dx)`, with `Π` the Lévy measure `Λν`
  restricted off `0` (`jumpDiffusionCharExponent_eq_levy`). With no condition on the jump laws, two
  log-return laws at one date `τ > 0` are equal iff their drifts agree, their Gaussian variances
  `σ²` agree and their Lévy measures agree off `0` (`jumpDiffusionIncrementLaw_eq_iff`). The sign
  of `σ`, the rate and the jump law are not determined separately. The proof lifts the equality of
  `exp(τψ)` to `ψ` (`eq_zero_of_continuous_of_exp_eq_one`), reads `b` and `σ²` off the unbounded
  polynomial part of `ψ₁ − ψ₂` (`eq_zero_of_abs_le`), and identifies the Lévy measures through the
  characteristic functions of the finite measures `Λ₁ν₁ + Λ₂δ₀` and `Λ₂ν₂ + Λ₁δ₀`. This is the
  Lévy–Khintchine uniqueness for compound-Poisson jumps.
- A change of drift gives an equivalent law. For `σ ≠ 0` and `τ > 0`, log-return laws that differ
  only in the drift are equivalent (`jumpDiffusionIncrementLaw_absolutelyContinuous`): on the
  canonical model a change of drift is a move of the standard normal sample, and the moved
  Gaussian `N(m, 1)` is the Esscher tilt of `N(0, 1)` (`gaussianReal_tilted_const_mul`), equivalent
  to it. This is static Girsanov on the Gaussian factor (`Models/BlackScholes/GaussianGirsanov.lean`).
- Incompleteness at one date. The Esscher transform multiplies the Lévy measure by `e^{θx}`
  (`smul_tilted_eq_withDensity`). Suppose `σ ≠ 0`, the jumps are nontrivial (`Λ > 0`, `ν` not the
  point mass at `0`), the exponential moments `∫ eˣ dν`, `∫ e^{θx} dν` and `∫ e^{(1+θ)x} dν` are
  finite, and the physical drift is off the compensated one. Then the Esscher law and the Merton
  measure's law (the same `σ`, `Λ`, `ν` and the compensated drift) are both equivalent to the
  physical law and both have the forward `∫ eʸ = e^{rτ}`, yet at some strike their call prices
  differ (`exists_call_esscher_ne_merton`).
  Equal prices at every strike would make the two laws equal, hence their Lévy measures, but
  `θ ≠ 0` and `e^{θx} ≠ 1` off `0`.

Safe wording: "call prices at every strike determine the law of the log-return; the law at one
date of a jump-diffusion determines its drift, its Gaussian variance and its Lévy measure off `0`
(for every jump law); and with
`σ ≠ 0`, nontrivial jumps and a physical drift off the compensated one, the Esscher law and the
Merton measure's law are two compensated laws, both equivalent to the physical law at one date,
that price some call differently". Not covered:
- that the Merton law is the law under a pricing measure of the process (such measures are in
  `MathFinLib.JumpDiffusionDrivers.exists_isPricingMeasure`; for the Esscher law see "The Esscher
  measure of a jump-diffusion process"); for `σ = 0` the Merton law need not be
  equivalent to the physical one (the physical law has an atom at `bτ`, which a change of drift
  moves);
- the set of all arbitrage-free call prices, or superreplication bounds.

### The Esscher transform: one tilt for static Girsanov and the jumps, one MGF identification shared with Brownian motion (2026-10-08)

Six entries added, all `full`: `mf-jump-diffusion-esscher-transform`,
`mf-jump-diffusion-esscher-pricing`, `mf-jump-diffusion-esscher-parameter`,
`mf-merton-esscher-pricing`, `mf-black-scholes-esscher-pricing` and `gir-gaussian-esscher-tilt`.
Corpus 490 → 496. The tilt lives in `Probability/Laws/Esscher.lean`, the jump-diffusion results in
`Models/Jumps/JumpDiffusionEsscher.lean`.

- One tilt. The Esscher transform with parameter `θ` of a law `μ` on `ℝ` is Mathlib's
  `μ.tilted (θ * ·)`. Its exponential moments are ratios of those of `μ`
  (`integral_exp_mul_tilted_const_mul`, Mathlib's `integral_exp_tilted` at linear exponents).
  A law is determined by its moment-generating function on a neighbourhood of `0`, when that
  function is finite there (`measure_eq_of_mgf_id_eventuallyEq`). The proof is the identity
  theorem on a vertical strip for Mathlib's complex moment-generating function, then the
  characteristic function on the imaginary axis. `measure_eq_of_mgf_id_eq` is the case of every
  exponential moment. A Gaussian law has its mean shifted: `N(m, v)` tilted is `N(m + θv, v)`
  (`gaussianReal_tilted_const_mul`).
- One file, three users. The static Girsanov change of measure
  `gaussianReal_withDensity_exp` (behind `BSCallHyp.exists_of_physical`) is the case `N(0, 1)`
  of the Gaussian tilt; its pdf proof `gaussian_esscher_pdf`, used nowhere else, is removed. The
  exponential-martingale characterization of Brownian motion (`ExpMartingaleQBrownian`)
  identifies the Gaussian increment law with `measure_eq_of_mgf_id_eq` instead of its own copy of
  the complex-MGF argument. The jump layer is the third user.
- The jump-diffusion law. When `∫ e^{θx} dν` is finite for the jump law `ν`, the tilted log-return
  law over `τ` is the jump-diffusion law with drift `b + θσ²`, the same `σ`, rate `Λ·∫e^{θx}dν` and
  the tilted jump law (`jumpDiffusionIncrementLaw_tilted`). The two laws have the same characteristic
  function, and the Laplace exponent of the tilted characteristics is `u ↦ κ(u + θ) − κ(θ)`
  (`jumpDiffusionExponent_tilted`). This covers jump laws whose moment-generating function is
  finite only on an interval, such as Kou's double-exponential jumps.
- Esscher pricing. The tilted characteristics are at their compensated drift exactly when
  `κ(θ + 1) − κ(θ) = r` (`compensated_tilted_iff`): the criterion `κ(1) = r`
  (`compensated_iff_exponent_one`, shared with the discounted-price martingale criterion) for the
  tilted Laplace exponent. The call against the tilted law is the call price function of the
  tilted characteristics (`integral_call_tilted_eq_jumpDiffusionCallPrice`). So at such a `θ`,
  with the moment at `1 + θ` finite, it is Merton's formula for the tilted jump law
  (`integral_call_tilted_eq_merton`). Tilting keeps Merton's jumps lognormal with the jump mean
  `(1 + k)e^{θδ²} − 1` (`mertonJump_tilted`), so in Merton's model it is Merton's 1976 series
  (`integral_call_tilted_eq_mertonCallFormula`).
- The Esscher parameter exists and is unique when `σ ≠ 0` and the jump law has every exponential
  moment (`existsUnique_esscher`). `θ ↦ κ(1 + θ) − κ(θ)` is the line `b + σ²/2 + σ²θ` plus `Λ`
  times the jump part `∫ e^{θx}(eˣ − 1) dν`, which is nondecreasing because
  `(e^{θ'x} − e^{θx})(eˣ − 1) ≥ 0` for `θ ≤ θ'`. So the map is strictly increasing, continuous
  (Mathlib's `continuous_mgf`) and unbounded both ways, and `Continuous.surjective` applies.
  Without jumps the parameter is `θ = (r − b − σ²/2)/σ²` (`jumpDiffusionExponent_zero_esscher`).
  The tilt there gives the risk-neutral law and the Black–Scholes price for every drift
  (`integral_call_tilted_zero_eq_bsCallFormula`, through `jumpDiffusionIncrementLaw_zero_tilted`).

Safe wording: "where the jump law's moment-generating function is finite at `θ`, the Esscher
transform of the log-return law at one date is again a jump-diffusion law, and at an Esscher
parameter with a finite moment of order `1 + θ` the call against it is Merton's formula for the
tilted jumps". The Esscher law is equivalent to the physical law at one date, but with
nontrivial jumps and `σ ≠ 0` it is not the only compensated law that is: when the physical drift is
not already compensated, the Merton measure's law is another, and the two price some call
differently (`exists_call_esscher_ne_merton`, section above, under its moment conditions); without
jumps the model is Black–Scholes. Not covered:
- the existence of an Esscher parameter without a Gaussian part (`σ = 0`), when the jump law's
  moment-generating function is finite only on an interval; with every exponential moment see "The
  Esscher measure of a jump-diffusion process";
- optimality properties of the Esscher measure.

### The Laplace exponent: the moment-generating function, exponential martingales, power claims (2026-10-08)

Four entries added, all `full`: `mf-jump-diffusion-scaling`, `mf-jump-diffusion-levy-exponent`,
`mf-jump-diffusion-exponential-martingales` and `mf-jump-diffusion-power-claim-every-date`.
Corpus 486 → 490. They live in `Models/Jumps/JumpDiffusionProcess.lean` (the moment-generating
function) and `Models/Jumps/JumpDiffusionExponent.lean` (scaling, martingales, power claims).

- The moment-generating function, at every `θ` with `∫ e^{θx} dν < ∞`:
  `∫ e^{θy} dμ_τ(y) = e^{κ(θ)τ}` with the Laplace exponent
  `κ(θ) = bθ + σ²θ²/2 + Λ(∫ e^{θx} dν − 1)` (`jumpDiffusionExponent`,
  `integral_exp_const_mul_jumpDiffusionIncrementLaw`). On the canonical model it is the Gaussian
  moment-generating function times the compound-Poisson one, by independence
  (`JumpDiffusionHyp.mgf_logReturn`: Mathlib's `mgf_gaussianReal` and `IndepFun.mgf_add'`, and
  `compoundPoisson_mgf_of_indepFun` from `Probability/Jumps/CompoundPoissonMGF.lean`). In Mathlib's terms
  `κ(θ)τ` is the cumulant generating function (`cgf_id_jumpDiffusionIncrementLaw`). The moment at
  `1`, which the discounted-price criterion uses, is now its corollary; it was derived from the
  pricing identity `discounted_terminal`.
- Scaling, `jumpDiffusionIncrementLaw_map_const_mul`: `θ` times a jump-diffusion log-return over
  `τ` is one with drift `θb`, volatility coefficient `θσ`, the same rate, and the jump law pushed
  forward by `x ↦ θx`. This is an identity of laws, with no integrability hypothesis. On the
  canonical model the drift and the Gaussian coefficient scale inside the log-return, and the
  jumps change only the jump law (`jumpDiffusionMeasure_map_jumps`, from Mathlib's
  `Measure.map_prod_map` and `Measure.infinitePi_map_pi`). On the process, `θX` is a
  `JumpDiffusionProcess` (`JumpDiffusionProcess.const_mul`).
- The exponential martingales `e^{θX_t − κ(θ)t}` (`JumpDiffusionProcess.martingale_exp_const_mul_sub`)
  are the discounted-price criterion `martingale_iff` applied to `θX` at the rate `κ(θ)`. The
  criterion itself reads `κ(1) = r` (`JumpDiffusionProcess.martingale_iff_exponent_one`). For
  `b = 0`, `σ = 1` and no jumps `κ(θ) = θ²/2`, the exponent of Wald's martingales; both families
  rest on `martingale_exp_sub_of_indep_increments`.
- Power claims at each date before maturity, `JumpDiffusionProcess.condExp_rpow`: for `S₀ > 0`,
  `∫ e^{px} dν < ∞` and `t ≤ T`, `𝔼[e^{−r(T−t)}S_T^p | 𝓕_t] = S_t^p e^{(κ(p) − r)(T − t)}`, almost
  surely. It goes through `condExp_comp`, as the put and the call do.

Safe wording: "where the jump law has the exponential moment of order `θ`, the log-return over `τ`
has moment-generating function `e^{κ(θ)τ}`, and `e^{θX_t − κ(θ)t}` is a martingale". "Price" for
the power claim holds only when `P` is a martingale measure for the discounted price
(`κ(1) = r`), and then it is an arbitrage-free price. With jumps it is in general not the
only one, which is not formalized for the process; at one date, compensated laws are already not
unique (`exists_call_esscher_ne_merton`). Not covered: `θ` with
`∫ e^{θx} dν = ∞`; the convolution semigroup `μ_s ∗ μ_t = μ_{s+t}`; the existence of the process with
jumps.

### One conditional freezing lemma; European payoffs at every date (2026-10-08)

Two entries added, both `full`: `ce-conditional-freezing-lemma` and
`mf-jump-diffusion-payoff-every-date`. Corpus 484 → 486.

- The conditional freezing lemma (Shreve's independence lemma), `condExp_comp_prodMk_of_indep`
  (`Probability/Analysis/IndepFreezing.lean`): for `X` measurable for a σ-algebra `𝒢` and `Y` independent
  of `𝒢`, `𝔼[g(X, Y) | 𝒢] = G(X)` with `G(x) = ∫ g(x, y) d(law Y)(y)`, for `g` strongly measurable
  with `g(X, Y)` integrable. On each event of `𝒢` the joint law of `(X, Y)` is a product
  (`map_restrict_prodMk_of_indep`), so Fubini gives the same integral over every such event. It
  replaces the bounded, real-valued case (`AmericanPut/Stopping/IndependentKernel.lean`, deleted):
  the American put's Brownian transitions and the jump-diffusion prices now use the same lemma.
- European payoffs at every date, `JumpDiffusionProcess.condExp_comp`:
  `𝔼[f(X_T) | 𝓕_t] = ∫ f(X_t + y) dμ_{T−t}(y)` for measurable `f` with `f(X_T)` integrable, with
  `μ_{T−t}` the log-return law over the remaining time. The put (for `S₀ ≥ 0`, any strike) and the
  call (for `∫ eˣ dν < ∞`, any `S₀` and `K`) are instances. The call no longer goes through
  put–call parity, the put no longer needs `K ≥ 0`, and the call no longer needs `S₀, K ≥ 0`.
- Coherence: put–call parity of the price functions comes from the payoff identity
  `max_zero_sub_max_neg_zero_eq_self` (Mathlib), the identity behind the finite-state parity. The
  canonical model's count–size independence comes from Mathlib's
  `indepFun_iff_hasLaw_prodMk_prod`; the repo's measure-preserving pull-back lemma is deleted.
  `[IsProbabilityMeasure P]` is derived from the process (`JumpDiffusionProcess.isProbabilityMeasure`)
  on six statements, and the log-return is a named function (`jumpDiffusionLogReturn`).

Safe wording: "given the information at `t`, a European payoff at `T` is the payoff averaged over
the remaining log-return, started from the current state; the step is Shreve's independence lemma,
proved for integrable payoffs". Not covered: path-dependent payoffs and random times (the strong
Markov property). The existence of the process with jumps is proved later
(`exists_jumpDiffusionProcess`, `mf-jump-diffusion-process-exists`).

### Coherence bridges: Brownian motion without jumps; Merton's model exists (2026-10-08)

Four entries added, all `full`: `mf-jump-diffusion-brownian-no-jumps`, `mf-bs-formulas-every-date`,
`gir-risk-neutral-drift-unique` and `mf-merton-model-exists`. Corpus 480 → 484.

- With rate `0` the jump-diffusion log-return is `N(bτ, σ²τ)` (`jumpDiffusionIncrementLaw_zero`),
  so for a filtered pre-Brownian motion `B` the log-price `bt + σB_t` is a `JumpDiffusionProcess`
  (`IsFilteredPreBrownian.jumpDiffusionProcess`, `Models/Jumps/JumpDiffusionBrownian.lean`). The
  Brownian motion constructed on path space for the American-put development
  (`brownian_filtered`) makes the structure satisfiable without jumps
  (`jumpDiffusionProcess_brownian`).
- The process-level jump results then specialize to the Black–Scholes model driven by a Brownian
  motion: the discounted price is a martingale if and only if `b = r − σ²/2`
  (`IsFilteredPreBrownian.martingale_discounted_iff`, whose "if" direction is
  `discountedGBM_isMartingale` of `gir-continuous-ftap`), and the conditional values of the call
  and the put before maturity are the Black–Scholes formulas at the current price and the
  remaining maturity (`IsFilteredPreBrownian.condExp_call_eq_bsCallFormula`,
  `IsFilteredPreBrownian.condExp_put_eq_bsPut`).
- A `JumpDiffusionHyp` model whose first log-jump is `N(log(1 + k) − δ²/2, δ²)` is a Merton model
  (the canonical model with that jump law, `jumpDiffusionHyp_canonical`, satisfies the Merton entries'
  hypotheses).

Safe wording: "Brownian motion with drift is a jump-diffusion process without jumps, so the
jump-diffusion process results contain the Black–Scholes model at every date before maturity, and
Merton's model exists". Not covered: a jump-diffusion process with jumps (`Λ > 0`).

### Gaussian smoothing; Merton's 1976 series from the general route, at every date (2026-10-08)

Three entries added, all `full`: `mf-bs-gaussian-smoothing`, `mf-merton-from-general-jump-law` and
`mf-jump-diffusion-merton-1976-every-date`. Corpus 477 → 480.

- Gaussian smoothing of the Black–Scholes price (`Models/BlackScholes/GaussianSmoothing.lean`): for
  `G ∼ N(m, v)`, `𝔼[C_BS(Se^G; σ)] = C_BS(Se^{m + v/2}; √(σ² + v/T))`
  (`integral_bsCallFormula_mul_exp_gaussianReal`, with the volatility characterised by `σ'²T = σ²T + v` in
  `integral_bsCallFormula_mul_exp_gaussianReal_of_sq`). The proof reads the average as a call through the
  mixing formula and adds the Gaussian log-shocks.
- Merton's series from the general route (`Models/Jumps/JumpDiffusionMerton.lean`): with
  log-jumps `N(log(1 + k) − δ²/2, δ²)` and the compensator `kΛ`, the general-law formula and
  Gaussian smoothing give `mertonCallFormula` (`JumpDiffusionHyp.call_eq_mertonCallFormula`). The
  former second Merton tower was removed on 2026-10-30 (see that entry).
- Merton's 1976 formula at every date: with Gaussian jumps at the compensated drift
  `b = r − σ²/2 − Λk`, the call price function is `mertonCallFormula` at the expected jump count
  `Λτ` (`jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`), and for `t < T` the conditional
  call value given `𝓕_t` is `mertonCallFormula` at `S_t`, `T − t` and `Λ(T − t)`
  (`JumpDiffusionProcess.condExp_call_eq_mertonCallFormula`). The put follows from the two
  put–call parities: `jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula` and
  `JumpDiffusionProcess.condExp_put_eq_mertonPutFormula` give `mertonPutFormula`.

Safe wording: "averaging a Black–Scholes call over a lognormal spot factor is a Black–Scholes call
at the shifted spot and the enlarged volatility; with lognormal jumps the general jump-diffusion
formula is Merton's 1976 series, and in a log-price process with independent jump-diffusion
increments, at the compensated drift `b = r − σ²/2 − Λk`, it is the conditional value of the call
and the put at every date before maturity". The existence of the process with jumps is proved later (`exists_jumpDiffusionProcess`,
`mf-jump-diffusion-process-exists`).

### Prices at every date; Merton's formula and the implied-volatility lift at every date (2026-10-08)

Five entries added, all `full`: `mf-jump-diffusion-price-parity`,
`mf-jump-diffusion-put-intermediate-date`, `mf-jump-diffusion-call-intermediate-date`,
`mf-jump-diffusion-merton-intermediate-date` and `mf-jump-diffusion-implied-vol-every-date`.
Corpus 472 → 477.

- The price functions (`Models/Jumps/JumpDiffusionOptionPrices.lean`): `jumpDiffusionPutPrice` and
  `jumpDiffusionCallPrice` are the discounted expected payoffs `e^{−rτ}(K − Se^Y)⁺` and
  `e^{−rτ}(Se^Y − K)⁺` against the log-return law over `τ`. They satisfy put–call parity
  `C = P + S·e^{(b + σ²/2 + Λ(𝔼[e^J] − 1) − r)τ} − Ke^{−rτ}` (`jumpDiffusionCallPrice_eq`), which
  is `C = P + S − Ke^{−rτ}` at the compensated drift (`jumpDiffusionCallPrice_eq_of_compensated`).
- Prices at an intermediate date, for any drift: given `𝓕_t`, the discounted put and call payoffs
  at `T` have conditional expectations `P(S_t, T − t)` and `C(S_t, T − t)`
  (`JumpDiffusionProcess.condExp_put`, `JumpDiffusionProcess.condExp_call`). Both are instances
  of `JumpDiffusionProcess.condExp_comp`, the conditional freezing lemma applied to the process
  (see the 484 → 486 section): `X_t` is known at `t`, and the increment is independent of `𝓕_t`.
  At the compensated drift `P` is a martingale measure, so these are arbitrage-free prices, the
  ones under `P`. With jumps they are in general not the only ones, which is not formalized for
  the process; at one date, compensated laws are already not unique
  (`exists_call_esscher_ne_merton`). At any other drift they are only
  `P`-conditional expectations.
- Merton's formula at every date: at the compensated drift the call price function is the call of
  the canonical model with expected jump count `Λτ` (`jumpDiffusionCallPrice_eq_canonical`), so it
  is the
  `Poisson(Λτ)` mixture of Black–Scholes prices averaged over `ν^ℕ`
  (`jumpDiffusionCallPrice_eq_merton`). For `t < T`, `𝔼[e^{−r(T−t)}(S_T − K)⁺ | 𝓕_t]` is that
  formula at `S_t` and `T − t` (`JumpDiffusionProcess.condExp_call_eq_merton`).
- The implied-volatility lift at every date: with `Λ > 0` and a jump law other than `δ₀`, the
  price function has a unique Black–Scholes implied volatility, above `σ`
  (`jumpDiffusionCallPrice_impliedVol_gt`, from `JumpDiffusionHyp.impliedVol_gt` on the canonical
  model). So for `t < T`, almost surely, the conditional call value has a unique implied
  volatility at `S_t` and `T − t`, above `σ` (`JumpDiffusionProcess.condExp_call_impliedVol_gt`).

Safe wording: "for a log-price process with independent jump-diffusion increments, the
conditional value of a European put or call at any date is its price function at the current
spot and the remaining maturity; at the compensated drift the call's is Merton's formula for the
jump law, and once jumps occur and move the price its implied volatility is almost surely above
`σ` at each date before maturity and each positive strike". Not covered: the existence of such a
process with jumps, its path regularity, and a measurable choice of the implied volatility as a
random variable (the statement holds path by path, almost surely, with a null set that may depend
on the strike and the dates).

### The jump-diffusion model exists; its price process (2026-10-08)

Five entries added, all `full`: `mf-jump-diffusion-model-exists`,
`mf-jump-diffusion-call-law-invariance`, `mf-jump-diffusion-log-return-mgf`,
`mf-jump-diffusion-discounted-price-martingale` and `mart-exp-indep-increments`. Corpus 467 → 472.

- The model exists, `jumpDiffusionHyp_canonical` (`Models/Jumps/JumpDiffusionCanonical.lean`):
  for every expected jump count `Λ` and every jump law `ν`, the coordinates of `ℝ × ℕ × (ℕ → ℝ)`
  under `N(0, 1) ⊗ Poisson(Λ) ⊗ ν^ℕ` satisfy `JumpDiffusionHyp`, with jumps of law `ν`.
  `JumpDiffusionHyp` can therefore be discharged for any `Λ` and `ν`; the remaining hypotheses on
  the model are `∫ eˣ dν < ∞` (`integrable_exp_canonical_jump`) and, for the implied-volatility
  result, `Λ > 0` and `ν ≠ δ₀`. The Gaussian-jump case was witnessed later (`jumpDiffusionHyp_canonical`).
- The call depends only on `Λ` and the jump law, `JumpDiffusionHyp.call_eq_integral_infinitePi`:
  on any model with `𝔼[e^{J₀}] < ∞`, for `S₀, K, σ, T > 0`, it is
  `∫ n, ∫ x, C_BS(S₀e^{−κ + ∑_{i<n} xᵢ}) dν^ℕ dPoisson(Λ)`, with `ν` the law of `J₀`.
- The price process, `Models/Jumps/JumpDiffusionProcess.lean`: a log-price `X` on `[0, ∞)`,
  adapted, started at `0`, with increments independent of the past and distributed as a
  jump-diffusion log-return over the elapsed time (`JumpDiffusionProcess`). The log-return's
  exponential moment is `e^{(b + σ²/2 + Λ(𝔼[e^J] − 1))τ}`
  (`integral_exp_jumpDiffusionIncrementLaw`), and the discounted price `e^{−rt}S₀e^{X_t}` is a
  martingale if and only if `b = r − σ²/2 − Λ(𝔼[e^J] − 1)` (`JumpDiffusionProcess.martingale_iff`).
  The engine is `Probability/Jumps/ExpMartingaleIndepIncrements.martingale_exp_sub_of_indep_increments`:
  `e^{X_t − ψ(t)}` is a martingale when the increments are independent of the past with
  `𝔼[e^{X_t − X_s}] = e^{ψ(t) − ψ(s)}`.

Safe wording: "the compound-Poisson jump-diffusion model exists for every expected jump count and
jump law, its call price depends only on the expected jump count and the jump law, and a log-price process with
independent jump-diffusion increments has a martingale discounted price exactly at the compensated
drift". Not covered: the existence of such a process (a Lévy process up to path regularity;
constructing it needs a Kolmogorov extension or a construction from a Brownian motion and a
compound Poisson process) and its path regularity. Prices at intermediate dates came in the next
phase.

### Jumps lift the implied volatility (2026-10-08)

Six entries added, all `full`: `mf-bs-call-strictly-convex-in-spot`,
`mf-bs-call-tends-to-spot-high-vol`, `mf-implied-vol-exists-above-reference`,
`mf-jump-diffusion-call-strict-bounds`, `mf-jump-diffusion-implied-vol-above-sigma` and
`mf-compound-poisson-implied-vol-above-sigma`. Corpus 461 → 467.

- Strict bounds, `bsCallFormula_lt_jumpDiffusion_call` and `jumpDiffusion_call_lt`: a compensated jump part
  `Y` (`𝔼[e^Y] = 1`) that is not almost surely `0` puts the call strictly between `C_BS(S₀; σ)`
  and `S₀`. The lower bound is Jensen's inequality made strict
  (`Probability/Analysis/AffineMinorant.lt_integral_of_affine_lt`): the Black–Scholes price is strictly
  convex in the spot (`strictConvexOn_bsCallFormula_S`, from positive gamma), so it lies strictly above
  its tangent away from `S₀` (`bsCallFormula_spot_tangent_lt`).
- The Black–Scholes side, in `Models/BlackScholes/ImpliedVolatility.lean`: the call tends to the spot as
  `σ → ∞` (`tendsto_bsCallFormula_sigma_atTop`), so a price strictly between the Black–Scholes price at
  some `σ₀ > 0` and the spot has a unique positive implied volatility, and it is above `σ₀`
  (`exists_impliedVol_gt_of_bsCallFormula_lt`).
- Together, `jumpDiffusion_impliedVol_gt`: the jump-diffusion call has a unique Black–Scholes
  implied volatility, and it exceeds `σ`, at every positive strike and maturity, for any
  compensated jump part that is not almost surely `0`. For the compound-Poisson model at the
  compensator, `JumpDiffusionHyp.impliedVol_gt` needs, beyond `𝔼[e^J] < ∞`, only a positive
  expected jump count and a jump law that is not the point mass at `0`; under these the jump part
  is not almost surely `0` (`JumpDiffusionHyp.not_jumpPart_ae_eq_zero`).

Safe wording: "for a compensated jump-diffusion whose jump part is not almost surely zero, with
any jump law, the call has a unique Black–Scholes implied volatility, and it is strictly above the
diffusion volatility, at every strike and maturity". Not covered: how the implied volatility
varies with the strike (the shape of the smile); the `σ → 0` limit of the Black–Scholes price,
and with it implied-volatility existence across the whole no-arbitrage range — now formalized,
see the straddle section below (2026-11-26); the put's implied
volatility (parity holds for the price functions, `jumpDiffusionCallPrice_eq_of_compensated`, but
the put's implied volatility is not stated).

### Jump-diffusions with an arbitrary jump law (2026-10-07)

Four entries added, all `full`: `mf-jump-diffusion-mixing-formula`,
`mf-jump-diffusion-call-dominates-bs`, `mf-jump-diffusion-compensator` and
`mf-merton-general-jump-law`. Corpus 457 → 461.

`Models/Jumps/JumpDiffusionMixing.lean` takes jumps of any law, not only Gaussian:

- the mixing formula, `jumpDiffusion_call_eq_integral_bsCallFormula`: for `Z ∼ N(0, 1)` and a jump part `Y`
  independent of `Z` with `𝔼[e^Y] < ∞`,
  `𝔼[e^{−rT}(S₀e^{(r−σ²/2)T + σ√T·Z + Y} − K)⁺] = 𝔼[C_BS(S₀e^Y)]`. With `Y` frozen at `y` the
  terminal price is a Black–Scholes terminal price at the spot `S₀e^y`, so the freezing lemma
  reduces the call to `bs_call_formula`.
- jump risk is never free, `bsCallFormula_le_jumpDiffusion_call` and `jumpDiffusion_call_le`: if
  `𝔼[e^Y] = 1`, the call lies between `C_BS(S₀)` and `S₀`, whatever the law of `Y`. The lower
  bound is Jensen's inequality for the Black–Scholes price, which is convex in the spot. Merton's
  lognormal case, `bsCallFormula_le_mertonCallFormula`, had needed a second (volatility) channel.
- the compensator, `JumpDiffusionHyp.discounted_terminal` and `discounted_terminal_eq_iff`: for
  the compound-Poisson jump part `−κ + ∑_{i<N} Jᵢ`, with i.i.d. `Jᵢ` of any law with
  `𝔼[e^J] < ∞`, `𝔼[e^{−rT}S_T] = S₀e^{−κ + Λ(𝔼[e^J] − 1)}`. This equals `S₀` exactly when
  `κ = Λ(𝔼[e^J] − 1)`.
- Merton's formula for a general jump law, `JumpDiffusionHyp.call_eq_integral_bsCallFormula` and
  `call_poisson_mixture`: the call is `𝔼[C_BS(S₀e^{−κ + ∑_{i<N} Jᵢ})]`, and with the count
  integrated out, `∫ n, 𝔼[C_BS(S₀e^{−κ + ∑_{i<n} Jᵢ})] ∂Poisson(Λ)`.

The model assumes the count independent of the diffusion sample and the jump sizes, and the
diffusion sample independent of the sizes. `Probability/Analysis/IndepFreezing.indepFun_prodMk_of_indepFun_prodMk`
re-associates this to "the diffusion sample is independent of the count and the sizes", so each
model-level statement is the single-jump-part theorem at `Y = −κ + ∑_{i<N} Jᵢ`. Integrating out a
countable variable is one lemma, `integral_comp_of_hasLaw_of_countable`, which the Merton prices,
the compound-Poisson MGF and the general-law formula all use (`Probability/Jumps/PoissonMaxima` still
conditions on its count by hand).

Safe wording: "the mixing formula, Black–Scholes and spot bounds for a compensated jump-diffusion
call, the compound-Poisson compensator, and Merton's Poisson-mixture formula for i.i.d. jumps of
any law with a finite exponential moment, at maturity". Not covered: closed forms for specific
non-Gaussian jump laws (Kou's double-exponential model needs its own integrals), the put and
put–call parity, the price process, and Lévy processes beyond compound Poisson. Merton's Gaussian case is derived from this file
(`JumpDiffusionMerton.lean`).

### The Merton Greeks (2026-10-07)

Five entries added, all `full`: `mf-merton-delta`, `mf-merton-gamma`, `mf-merton-vega`,
`mf-merton-call-convex-in-spot` and `mf-merton-call-increasing-in-vol`. Corpus 452 → 457. These
are the statements issue #129 asks for.

`Models/Jumps/MertonGreeks.lean` differentiates the Poisson series of Black–Scholes prices
`C(S) = ∑ₙ wₙ C_BS(S·cₙ, σₙ)` term by term (`hasDerivAt_tsum_of_isPreconnected`), with
`wₙ = e^{−Λ}Λⁿ/n!`, `cₙ = e^{−kΛ}(1 + k)ⁿ` and `σₙ = √(σ² + nδ²/T)`. For `K, σ, T > 0`, `k > −1`
and `S > 0`:

- delta: `∂C/∂S = ∑ₙ wₙ cₙ Φ(d₁ⁿ)`, with `0 < Δ < 1` (`hasDerivAt_mertonCallFormula_spot`,
  `mertonDelta_pos`, `mertonDelta_lt_one`). The upper bound is the compensation identity
  `∑ₙ wₙcₙ = 1` together with `Φ < 1`.
- gamma, stated for the price as the derivative of `deriv C`: `∑ₙ wₙ cₙ ϕ(d₁ⁿ)/(S σₙ √T) > 0`
  (`hasDerivAt_deriv_mertonCallFormula_spot`, `mertonGamma_pos`).
- vega: `∂C/∂σ = ∑ₙ wₙ S cₙ ϕ(d₁ⁿ) √T · σ/σₙ > 0` (`hasDerivAt_mertonCallFormula_sigma`,
  `mertonVega_pos`).
- shape: on `(0, ∞)` the price strictly increases and is strictly convex in `S`, and strictly
  increases in `σ` (`mertonCallFormula_strictMonoOn_spot`, `mertonCallFormula_strictConvexOn_spot`,
  `mertonCallFormula_strictMonoOn_sigma`).

Each term's derivative is dominated by `wₙcₙ` (delta), by `wₙcₙ/((S/2)σ√T)` near `S` (gamma,
since `ϕ ≤ 1` and `σₙ ≥ σ`), or by `wₙ S cₙ √T` (vega). These bounds are summable because the
weights `wₙcₙ` sum to one.

Safe wording: "the Merton call's delta, gamma and vega as Poisson mixtures of Black–Scholes Greeks,
with their signs and the shape of the price they imply". The Greeks are stated for
`mertonCallFormula`, which `JumpDiffusionHyp.call_eq_mertonCallFormula` identifies with the model's expectation at each
spot. Not covered: the put Greeks, theta and rho, and sensitivities to the jump parameters `k`,
`δ`, `Λ`.

### Merton's formula derived from the jump-diffusion (2026-10-07)

Five entries added, all `full`: `mf-merton-call-formula`, `mf-merton-put-formula`,
`mf-merton-discounted-terminal`, `mf-compound-poisson-mgf-random-count` and `ce-freezing-lemma`.
Corpus 447 → 452.

`mertonCallFormula` was a definition: the Poisson mixture `∫ n, C_BS(spot_n, vol_n) ∂Poisson(Λ)`.
It is the price of the model: with a standard normal `Z`, a jump count `N ∼ Poisson(Λ)` and i.i.d.
log-jumps `Jᵢ ∼ N(log(1+k) − δ²/2, δ²)`, mutually independent, the terminal price
`S_T = S₀ exp((r − σ²/2)T − kΛ + σ√T·Z + ∑_{i<N} Jᵢ)` has
`𝔼[e^{−rT}(S_T − K)⁺] = mertonCallFormula` (`JumpDiffusionHyp.call_eq_mertonCallFormula`), the put
analogue (`JumpDiffusionHyp.put_eq_mertonPutFormula`) and `𝔼[e^{−rT}S_T] = S₀`
(`JumpDiffusionHyp.discounted_terminal_merton`). (Originally proved in `MertonModel.lean` with its
own Poisson freezing; since 2026-10-30 these are corollaries of the general mixing formula.)

The freezing lemma is `Probability/Analysis/IndepFreezing.integral_comp_prodMk_of_indepFun`:
`𝔼[g(X, Y)] = ∫ x, 𝔼[g(x, Y)] d(law X)` for independent `X`, `Y`, from Mathlib's
`IndepFun.map_prod_eq_prod_map_map` and `integral_prod`. Its second consumer closes a gap
`Probability/Jumps/CompoundPoissonMGF.lean` used to declare: `compoundPoisson_mgf_of_indepFun` computes
`𝔼[exp(t·∑_{i<N} Xᵢ)] = exp(λ(M_X(t) − 1))` for a claim count that is a random variable
independent of the claims, where `mf-compound-poisson-mgf` integrated against the Poisson weights.

Safe wording: "Merton's 1976 option prices derived from the terminal law of the jump-diffusion".
Not covered: the price process `(S_t)` (a Brownian motion plus a compound-Poisson process) and the
martingale property of `e^{−rt}S_t` at intermediate dates; the conditional form of the freezing
lemma; closed forms for jump laws other than lognormal (the Poisson mixture for any law is
`mf-merton-general-jump-law`).

### Itô's formula for adapted coefficients (2026-10-05)

One entry added, `sc-ito-formula-adapted` (`full`). Corpus 446 → 447.

For `X_t = x₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dB` with `σ`, `b` bounded, adapted to the natural filtration of
`B` and with every path continuous, and `f ∈ C²` with `f'`, `f''` bounded,
`f(X_T) − f(x₀) = ∫₀ᵀ f'(X)σ dB + ∫₀ᵀ (f'(X) b + ½ f''(X) σ²) ds` almost surely
(`ItoFormulaAdapted.ito_formula_adapted`). This is the first Itô formula in the library for a
process that is not a function of `(t, B_t)`.

Safe wording: "Itô's formula at a fixed time for an Itô process with bounded adapted continuous
coefficients and `f` with bounded first and second derivatives". Not covered: unbounded `f'` or
`f''` (so not `exp` or `x²`), unbounded coefficients, time-dependent `f`, a random start, every
`t ≤ T` at once, a Brownian motion continuous only almost surely.

### The SVI tail condition (2026-10-05)

One entry added, `mf-svi-butterfly-free-sign-formula` (`full`). Corpus 445 → 446.

The strike-convexity certificate left out the large-strike behaviour. For raw SVI with `b ≥ 0`
and positive variance, `d₊(k) → −∞` as `k → ∞` exactly when the right wing slope `b(1+ρ)` is below
`2` (`tendsto_dpl_atBot_iff`), and the smiled call tends to `0` at large strikes exactly
when it is (`tendsto_bsSmile_zero_iff`). The call is also between `(1 − K)⁺` and `1`, tends to `1`
at strike `0`, and is nonincreasing once it is convex. So the strike-convexity formula with the
one further atom `2 − b(1+ρ) > 0` holds exactly when `σ ≥ 0`, `b ≥ 0`, `ρ² ≤ 1`, the variance is
positive and the smiled call is a normalised call price function (`IsNormalizedCallPrice`,
`butterflyFreeFormula_iff_isNormalizedCallPrice`). In the terms of Gatheral–Jacquier's Lemma 2.2
that is convexity of the call together with `d₊ → −∞` (`butterflyFreeFormula_iff`); convexity is
Durrleman's `g ≥ 0` for `σ > 0`, and at `σ = 0` only the convexity statement is proved.

The general pieces are in `Models/ModelFree/CallPriceFunction.lean` (the structure, and that a convex
function bounded above on a right-infinite interval is nonincreasing) and
`Probability/Gaussian/NormalTail.lean` (the Mills bound).

Not proved: that a normalised call price function is the call price of a nonnegative random
variable of mean one, the last step of Roper's Theorem 2.1.

### A polynomial-sign certificate for raw SVI (2026-10-04)

New benchmark file `benchmarks/svi_certificate.json`, three entries, all `full` (since 2026-12-05
`benchmarks/volatility_smile.json`, which gathers the smile cell). Corpus 442 → 445.
The development is Robert Martin's
[ButterflyFreeSVI](https://github.com/robertmartin8/ButterflyFreeSVI), ported to
`MathFinLib/Models/ModelFree/SVI/` (42 modules) with statements unchanged; it answers #174. (Since
2026-12-05 the tower sits in role folders `Parametrisation/`, `Durrleman/`, `Certificate/`, `Market/`,
and its general real-root algebra in `MathFinLib/Probability/Analysis/RealRoots/`.)

| Benchmark ID | Mathematical conclusion | Lean declaration |
|---|---|---|
| `mf-svi-durrleman-sign-formula` | For `σ > 0`: a fixed finite Boolean combination of signs of polynomials in `(a, b, ρ, m, σ)` holds exactly when `b ≥ 0`, `ρ² ≤ 1`, the variance is positive everywhere and Durrleman's `g ≥ 0` everywhere. | `MathFinLib.SVI.fullCertificateFormula_iff` |
| `mf-svi-call-convex-iff-durrleman` | For `σ > 0` and positive variance: the Black–Scholes call with the SVI volatility substituted strike by strike is convex in strike iff `g ≥ 0` everywhere. | `MathFinLib.SVI.bsSmile_convex_iff` |
| `mf-svi-strike-convexity-sign-formula` | For `σ ≥ 0`: a fixed finite sign formula holds exactly when `b ≥ 0`, `ρ² ≤ 1`, the variance is positive everywhere and that call is convex in strike. | `MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex` |

The route: rationalise `g` to a polynomial of degree at most ten on `(0, ∞)`; nonnegativity there
is two endpoint signs and no positive critical point with a negative value; four Tarski queries
count those; each query is a signature of a Hermite matrix, by Hermite's trace-form identity,
proved here for any nonzero polynomial with no squarefreeness assumed.

What is not covered:
- No tail condition in these three entries: they characterise the Durrleman / strike-convexity
  domain. The tail condition is `mf-svi-butterfly-free-sign-formula`, above.
- Slices with zero variance at some log-strike are excluded.
- The formula is defined structurally and never expanded; its size is not stated.
- Nothing about calendar-spread arbitrage or surfaces.

### Riemann–Stieltjes sums against an Itô integral (2026-10-04)

One entry added, `sc-riemann-stieltjes-against-ito` (`full`). Corpus 441 → 442.

For `M = φ●B` and a bounded predictable weight `w` whose paths are almost surely continuous on
`[0, T]`, the sums `∑ₖ w(tₖ)(M_{tₖ₊₁} − M_{tₖ})` along the uniform partition of `[0, T]` converge
in mean square to `∫ w dM`, and `∫ w dM` is the Itô integral against `B` of a class equal to `φ·w`
almost everywhere (`Probability/Brownian/AdaptedRiemannStieltjes.lean`). This is the martingale part of the
first-order term of the planned adapted Itô formula, with `w = f'(X)`.

The route goes through `L²(⟨M⟩)` and does not freeze the driver. Each sum is the integral against
`M` of the left-endpoint step process of `w`. The step processes converge to `w` in `L²(⟨M⟩)` by
dominated convergence, and the isometry against `M` carries that to the integrals. So `φ` needs no
path regularity. Two lemmas of the adapted Riemann bridge, the step process's bound and its
convergence along a continuous path, were extracted so that both proofs share them.

Scope. Only uniform partitions and bounded weights are covered, and `M` is an `L²` class at each
time. The same change relaxes `sc-thm-7.4.5-adapted` and
`tendsto_weighted_qv_process_of_ae_continuous` once more, to weights whose paths are almost surely
continuous on `[0, T]` only: the library proves `itoContinuousMod` continuous on `[0, T]`, not
beyond.

### Quadratic variation of an Itô process with adapted coefficients (2026-10-03)

One entry added, `sc-thm-7.4.5-adapted` (`full`). Corpus 440 → 441.

`sc-thm-7.4.5` proves Theorem 7.4.5 for constant `σ`. The new entry proves it for `σ` bounded,
adapted to the natural Brownian filtration and continuous in time: for `X = X₀ + A + σ●B` with a
drift path `A` Lipschitz in time with one constant for every path, the squared-increment sums of `X`
along the uniform partition of `[0, T]` converge in `L¹` to `∫₀ᵀ σ_s² ds`. The weighted form,
`∑ₖ w(tₖ)(ΔXₖ)² → ∫₀ᵀ w σ² ds` for a bounded adapted weight whose paths are almost surely
continuous on `[0, T]`, is re-exported alongside. It has the shape of the second-order term of the planned adapted
Itô formula, and since 2026-10-04 its weight hypothesis is the one that formula's weight `f''(X)`
meets: adapted, with paths almost surely continuous on `[0, T]`. These are steps B1 and B2 of that
formula
(`docs/specs/2026-07-05-adapted-ito-formula-design.md`).

The proof splits `(ΔXₖ)²` around the frozen increment `σ(tₖ)ΔBₖ`. The freezing defects
`Dₖ = ΔMₖ − σ(tₖ)ΔBₖ` of `M = σ●B` are orthogonal Itô integrals whose sum is the error of the frozen
Riemann–Itô sum, so `∑ₖ ‖Dₖ‖² → 0` (`Probability/Brownian/Ito/AdaptedStochasticIntegralFreezing.lean`). What the
defects leave is the weighted quadratic variation of `B` with weight `w σ²`, which the tower already
had (`tendsto_weighted_qv_process`).

Scope. The convergence is in `L¹`, where `sc-thm-7.4.5` has `L²`: an `L²` bound on the freezing part
would need fourth moments of `σ●B`, which the tower does not have. Only uniform partitions are
covered, and the drift rate must be bounded. The drift is not assumed measurable; the integrals are
Bochner integrals, so the statement has content when its increments are. `X` need only agree with
`X₀ + A + σ●B` almost surely at each time of `[0, T]`.

### The integral against an Itô integral is a stochastic integral, in BrownianMotion's sense (2026-10-02)

One entry added, `sc-ito-is-stochastic-integral` (`full`). Corpus 439 → 440.

BrownianMotion's `StochasticIntegral.lean` characterises a stochastic integral axiomatically:
Riemann–Stieltjes values on elementary processes, linearity, indistinguishability and dominated
convergence (`IsRiemannStieltjesExtension`), plus agreement with every other such extension on the
common domain (`IsStochasticIntegral`). `Probability/Brownian/Ito/StochasticIntegralCharacterisation.lean` proves
that the integral against `M = φ●B` is one, for `M` stopped at `T` and the natural Brownian
filtration. BrownianMotion does not instantiate the predicate anywhere at the pin.

The domain is the processes indistinguishable from a predictable process square-integrable against
the bracket. That is forced rather than chosen: the predicate asks for a domain closed under
indistinguishability, and a process indistinguishable from a predictable one need not be
predictable, or even jointly measurable, whatever the filtration. The uniqueness clause is the
substantive part. An extension in the upstream sense is not assumed `L²`-continuous, so
`itoIntegralAgainst_unique` does not reach it; the proof is a monotone-class argument from
dominated convergence, through a Dynkin argument over the predictable rectangles, and it uses
nothing about `M`. Dominated convergence in `L^p`, which Mathlib at the pin has only for `p = 1`,
is proved on the way for every `p < ∞` and every measure
(`tendsto_eLpNorm_sub_of_dominated_convergence`).

Scope. The integrator is an Itô integral against a Brownian motion. The integral against a
continuous semimartingale, for locally bounded integrands, is `sc-semimartingale-integral`; the one
against a semimartingale with jumps is `sc-general-semimartingale-integral`.
As in the upstream `SIntegral`, the integral is the terminal value; the process `t ↦ ∫₀ᵗ` is not
part of the statement. The driver and the domain are `L²` objects: the localised domain
(`∫ X² d⟨M⟩ < ∞` almost surely) is not covered, and no maximality of the domain is claimed. `itoIntegralAgainst_unique`, uniqueness among continuous linear maps on
`L²(⟨M⟩)`, stays as a separate theorem with a different hypothesis.

### Quantitative risk management: quantiles, VaR for every law, ES for every integrable loss (2026-10-01)

New benchmark file `benchmarks/quantitative_risk_management.json`, drawn from McNeil, Frey and
Embrechts, *Quantitative Risk Management* (2015) and its exercise book (Hofert, Frey and McNeil,
2020). Every entry carries `formalization_status: full`.

The base layer is `Probability/Laws/Quantile.lean`, the generalized inverse of a CDF, which Mathlib
does not have. Value-at-risk (`Risk/ValueAtRisk.lean`) is defined for every law, atoms included. The
expected-shortfall theorems hold for every integrable loss. The library's earlier Gaussian closed forms, which take a quantile
parameter `z`, are now theorems about the law at `z = Φ⁻¹(α)` (`qrm-gaussian-var-is-var`,
`qrm-gaussian-es`).

What is not covered:
- Sklar's theorem is proved for continuous margins only.
- The Clayton tail-dependence limit is a statement about the copula function. The Clayton measure
  is constructed in `Probability/Dependence/ClaytonCopula.lean` (`qrm-clayton-copula`).
- Fisher–Tippett–Gnedenko and Pickands–Balkema–de Haan are not formalized. The extreme-value
  entries prove domain-of-attraction memberships by computation, max-stability, and the exact
  Poisson–GPD maximum law.
- The Basel IRB limit assumes the one-factor Gaussian threshold model with pairwise independent
  idiosyncratic terms.

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `qrm-quantile-transform` | For every probability measure μ on ℝ, its quantile function (the generalized inverse p ↦ inf{x | p ≤ F(x)} of the CDF) has law μ under the uniform law on (0, 1). | `MathFinLib/Probability/Laws/Quantile.lean`, `MathFinLib.hasLaw_quantile` | `full` |
| `qrm-quantile-galois` | For p ∈ (0, 1) and any measure μ on ℝ, quantile μ p ≤ x ↔ p ≤ F_μ(x): the generalized inverse of the CDF is its lower adjoint, with no continuity or strict-monotonicity assumption. | `MathFinLib/Probability/Laws/Quantile.lean`, `MathFinLib.quantile_le_iff` | `full` |
| `qrm-probability-integral-transform` | If X has law μ and the CDF F of μ is continuous, then F(X) is uniformly distributed on (0, 1). | `MathFinLib/Probability/Laws/Quantile.lean`, `MathFinLib.hasLaw_cdf` | `full` |
| `qrm-quantile-equivariance` | For a probability measure μ, a monotone lower-semicontinuous h (e.g. continuous increasing) and p ∈ (0, 1): the p-quantile of the image law μ∘h⁻¹ is h(quantile μ p). | `MathFinLib/Probability/Laws/Quantile.lean`, `MathFinLib.quantile_map` | `full` |
| `qrm-gaussian-quantile` | For p ∈ (0, 1), the p-quantile of N(m, v) is m + √v · Φ⁻¹(p), where Φ⁻¹ is the standard normal quantile function. | `MathFinLib/Probability/Gaussian/NormalQuantile.lean`, `MathFinLib.quantile_gaussianReal` | `full` |
| `qrm-error-function` | The error function erf(x) = 2Φ(√2 x) − 1, defined through the standard normal CDF, equals (2/√π)∫₀ˣ e^{-t²} dt; erf + erfc = 1; erfinv is a two-sided inverse of erf on (−1, 1). Also proved in the module: erf odd, strictly increasing, continuous, limits ±1, derivative (2/√π)e^{-x²}. | `MathFinLib/Probability/Gaussian/ErrorFunction.lean`, `MathFinLib.erf_eq_integral` | `full` |
| `qrm-var-comonotone-additive` | For a loss factor Z and monotone lower-semicontinuous f, g, VaR_α(f(Z) + g(Z)) = VaR_α(f(Z)) + VaR_α(g(Z)) for every α ∈ (0, 1) (comonotone additivity in its common-factor form). | `MathFinLib/Risk/ValueAtRisk.lean`, `MathFinLib.valueAtRisk_add_of_comonotone` | `full` |
| `qrm-var-additive-linear-dependence` | For an a.e.-measurable loss X, α ∈ (0, 1), a ≥ 0 and b ∈ ℝ: VaR_α(X + (aX + b)) = VaR_α(X) + VaR_α(aX + b). | `MathFinLib/Risk/ValueAtRisk.lean`, `MathFinLib.valueAtRisk_add_affine` | `full` |
| `qrm-gaussian-var-is-var` | For a loss X ~ N(m, v) and α ∈ (0, 1), VaR_α(X) = gaussianVaR m √v (Φ⁻¹(α)) = m + √v·Φ⁻¹(α): the library's quantile-parametrized Gaussian closed form is the value-at-risk of the law. | `MathFinLib/Risk/GaussianValueAtRisk.lean`, `MathFinLib.valueAtRisk_of_hasLaw_gaussianReal` | `full` |
| `qrm-rockafellar-uryasev` | For an integrable loss X and α ∈ (0, 1), expected shortfall ES_α(X) = (1−α)⁻¹∫_α^1 VaR_u(X) du is the least value of c ↦ c + (1−α)⁻¹E[(X − c)⁺], and that value is attained (the minimizer c = VaR_α(X) is `rockafellarUryasev_valueAtRisk`). No continuity of the law is assumed. | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.isLeast_rockafellarUryasev` | `full` |
| `mf-compound-poisson-cvar` | For an aggregate loss L = ∑_{i<N} Xᵢ with claim count N ~ Poisson(λ) independent of identically distributed integrable claim sizes Xᵢ on a probability space: L is integrable; for α ∈ (0, 1), ES_α(L) is the least value of c ↦ c + (1−α)⁻¹E[(L − c)⁺] and equals VaR_α(L) + (1−α)⁻¹E[(L − VaR_α(L))⁺]; and E[(L − c)⁺] = ∫ n, E[(∑_{i<n} Xᵢ − c)⁺] d Poisson(λ) (the mixture over the claim count). | `MathFinLib/Risk/CompoundPoissonCVaR.lean`, `MathFinLib.integrable_compoundPoisson` | `full` |
| `qrm-es-subadditive` | For integrable losses X, Y on one probability space and α ∈ (0, 1): ES_α(X + Y) ≤ ES_α(X) + ES_α(Y). | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.expectedShortfall_add_le` | `full` |
| `qrm-es-coherent` | For α ∈ (0, 1), X ↦ ES_α(X) satisfies the four coherence axioms (monotonicity, translation invariance, positive homogeneity, subadditivity) on the integrable losses of any probability space. | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.expectedShortfall_isCoherentRiskMeasure` | `full` |
| `qrm-es-acerbi-tasche` | For an integrable loss X, α ∈ (0, 1) and q = VaR_α(X): ES_α(X) = (1−α)⁻¹(E[X·1{X > q}] + q·(1 − α − P(X > q))), the correction term accounting for an atom at q. | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.expectedShortfall_eq_acerbiTasche` | `full` |
| `qrm-es-tail-mean` | For an integrable loss X whose law has a continuous CDF and α ∈ (0, 1), with q = VaR_α(X): the tail {X > q} has probability exactly 1 − α, and ES_α(X) = (1−α)⁻¹ E[X·1{X > q}], the mean of X over that tail. The Acerbi–Tasche correction term vanishes. | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.expectedShortfall_eq_setIntegral_tail` | `full` |
| `qrm-es-dual-representation` | For an integrable loss X and α ∈ (0, 1), ES_α(X) is the greatest value of E[D·X] over densities D with 0 ≤ D ≤ (1−α)⁻¹ a.s. and E[D] = 1; the maximum is attained. | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.isGreatest_integral_mul_expectedShortfall` | `full` |
| `qrm-es-monotone-level` | For an integrable loss X and 0 < α ≤ β < 1, ES_α(X) ≤ ES_β(X). | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.expectedShortfall_mono_level` | `full` |
| `qrm-es-adeh-representation` | On a finite probability space, ES_α is a coherent risk measure of losses (IsCoherentRiskMeasure), so ES_α(L) is the least upper bound of the expected losses ∑ qᵢ Lᵢ over its representing probability vectors, those q with ∑ qᵢ Zᵢ ≤ 0 on every loss Z with ES_α(Z) ≤ 0. That this representing set is the set of probability vectors with qᵢ ≤ (1 − α)⁻¹ P{i} is the separate entry `mf-expected-shortfall-representing-set`. | `MathFinLib/Risk/ExpectedShortfall.lean`, `MathFinLib.expectedShortfall_isLUB_representingSet` | `full` |
| `qrm-gaussian-es` | For a loss X ~ N(m, v) with v > 0 and α ∈ (0, 1): ES_α(X) = gaussianCVaR m √v (Φ⁻¹(α)) α = m + √v·ϕ(Φ⁻¹(α))/(1 − α). | `MathFinLib/Risk/GaussianExpectedShortfall.lean`, `MathFinLib.expectedShortfall_of_hasLaw_gaussianReal` | `full` |
| `qrm-var-bisection` | For any loss X, α ∈ (0, 1) and a bracket with P(X ≤ lo) < α ≤ P(X ≤ hi), bisection on x ↦ P(X ≤ x) against α converges to VaR_α(X) (with error at most (hi − lo)/2^(n+1) after n steps, abs_bisectMid_sub_valueAtRisk_le). | `MathFinLib/Risk/ValueAtRiskBisection.lean`, `MathFinLib.tendsto_bisectMid_valueAtRisk` | `full` |
| `qrm-var-superadditive-bernoulli` | For d independent Bernoulli(p) losses Y₁,…,Y_d (values in {0,1}, p ∈ (0,1)) and α ∈ (0, 1): ∑ VaR_α(Yᵢ) < VaR_α(∑ Yᵢ) if and only if (1 − p)^d < α ≤ 1 − p. So VaR is superadditive for such losses whenever d ≥ 2 and α lies in that range. | `MathFinLib/Risk/VaRSuperadditivity.lean`, `MathFinLib.valueAtRisk_sum_bernoulli_superadditive_iff` | `full` |
| `qrm-var-superadditive-pareto` | For independent L₁, L₂ with Pareto law F(x) = 1 − x^(−1/2) on [1, ∞) and every α ∈ (0, 1): VaR_α(L₁) + VaR_α(L₂) < VaR_α(L₁ + L₂). | `MathFinLib/Risk/VaRSuperadditivity.lean`, `MathFinLib.valueAtRisk_add_gt_of_paretoHalf` | `full` |
| `qrm-var-gaussian-subadditive-iff` | For a jointly Gaussian pair (X₁, X₂) whose covariance is strictly below √Var X₁·√Var X₂ and α ∈ (0, 1): VaR_α(X₁ + X₂) ≤ VaR_α(X₁) + VaR_α(X₂) if and only if α ≥ 1/2. | `MathFinLib/Risk/VaRSuperadditivity.lean`, `MathFinLib.valueAtRisk_add_le_iff_of_hasGaussianLaw` | `full` |
| `qrm-es-exponential` | For X ~ Exp(r) (r > 0) and α ∈ (0, 1): ES_α(X) = (1 − log(1 − α))/r (the VaR is `valueAtRisk_of_hasLaw_expMeasure`: −log(1 − α)/r). | `MathFinLib/Risk/RiskClosedForms.lean`, `MathFinLib.expectedShortfall_of_hasLaw_expMeasure` | `full` |
| `qrm-es-var-ratio-exponential` | For X ~ Exp(r), ES_α(X)/VaR_α(X) → 1 as α → 1⁻ (light tail). | `MathFinLib/Risk/RiskClosedForms.lean`, `MathFinLib.tendsto_expectedShortfall_div_valueAtRisk_expMeasure` | `full` |
| `qrm-es-lomax` | For X with Lomax law F(x) = 1 − (κ/(κ + x))^θ, θ > 1, κ > 0 and α ∈ (0, 1): ES_α(X) = κ(θ/(θ − 1)·(1 − α)^(−1/θ) − 1). | `MathFinLib/Risk/RiskClosedForms.lean`, `MathFinLib.expectedShortfall_of_hasLaw_lomaxMeasure` | `full` |
| `qrm-es-var-ratio-pareto` | For X with Lomax law (θ > 1, κ > 0), ES_α(X)/VaR_α(X) → θ/(θ − 1) as α → 1⁻: the heavy tail is visible in the shortfall-to-quantile ratio. | `MathFinLib/Risk/RiskClosedForms.lean`, `MathFinLib.tendsto_expectedShortfall_div_valueAtRisk_lomaxMeasure` | `full` |
| `qrm-median-shortfall` | For a loss with continuous CDF and α ∈ (0, 1), the median of the conditional law of X given X > VaR_α(X) equals VaR_{(1+α)/2}(X). | `MathFinLib/Risk/RiskClosedForms.lean`, `MathFinLib.medianShortfall_eq_valueAtRisk` | `full` |
| `qrm-var-elicitable` | For α ∈ (0, 1), the pinball loss (𝟙{y ≤ x} − α)(x − y) strictly elicits the α-quantile on the probability measures with finite mean whose α-quantile is unique (CDF > α right after it): the quantile is the unique minimizer of the expected score. | `MathFinLib/Risk/Elicitability.lean`, `MathFinLib.strictlyElicits_pinballLoss` | `full` |
| `qrm-es-not-elicitable` | For every α ∈ (0, 1), no scoring function with finite expected score under every law in the class elicits ES_α on the probability measures with finite mean: δ₀ and ((1+α)/2)δ₋₁ + ((1−α)/2)δ₁ both have ES_α = 0 while their mixture (1−α)δ₀ + α·(second law) has ES_α = α/2, so the level set is not convex. | `MathFinLib/Risk/Elicitability.lean`, `MathFinLib.not_isElicitable_expectedShortfall_integrable` | `full` |
| `qrm-frechet-lower-not-copula` | For an index type with at least three elements, no copula (probability measure on ℝ^ι with uniform coordinates) has distribution function u ↦ max(∑ uᵢ − (d − 1), 0) on [0, 1]^ι. | `MathFinLib/Probability/Dependence/Copula.lean`, `MathFinLib.not_exists_isCopula_frechetLower` | `full` |
| `qrm-frechet-hoeffding-lower` | For every copula C on ℝ^ι and u ∈ [0, 1]^ι: ∑ uᵢ − (d − 1) ≤ C(U ≤ u). | `MathFinLib/Probability/Dependence/Copula.lean`, `MathFinLib.IsCopula.sum_sub_le_measureReal_Iic` | `full` |
| `qrm-sklar-existence-copula` | For a random vector X whose marginal CDFs are continuous, the joint law of the probability-integral transforms (F₁(X₁), …, F_d(X_d)) is a copula (probability measure with uniform coordinates). | `MathFinLib/Probability/Dependence/Sklar.lean`, `MathFinLib.isCopula_copulaOf` | `full` |
| `qrm-sklar-representation` | For a random vector X with continuous marginal CDFs F_i: P(X ≤ x) = C(F₁(x₁), …, F_d(x_d)) for all x, where C is the copula of X (continuous-margins case of Sklar's theorem). | `MathFinLib/Probability/Dependence/Sklar.lean`, `MathFinLib.measureReal_le_eq_copulaOf` | `full` |
| `qrm-sklar-general-existence` | For any random vector X on a probability space, with arbitrary marginal CDFs F_i (atoms allowed), there is a copula C (a probability measure on the cube with uniform coordinates) such that P(X ≤ x) = C(F₁(x₁), …, F_d(x_d)) for all x. Existence only: uniqueness holds for continuous margins (qrm-sklar-uniqueness) and is not proved for general margins. | `MathFinLib/Probability/Dependence/Sklar.lean`, `MathFinLib.exists_isCopula_measureReal_le_eq` | `full` |
| `qrm-sklar-uniqueness` | For a random vector X with continuous marginal CDFs, any copula C with P(X ≤ x) = C(F₁(x₁), …, F_d(x_d)) for all x equals the copula of X. | `MathFinLib/Probability/Dependence/Sklar.lean`, `MathFinLib.eq_copulaOf_of_measureReal_le` | `full` |
| `qrm-copula-invariance` | For a random vector X and strictly increasing T₁, …, T_d, the joint law of the probability-integral transforms of (T₁(X₁), …, T_d(X_d)) (copulaOf, a copula when the margins are continuous) equals that of X. | `MathFinLib/Probability/Dependence/Sklar.lean`, `MathFinLib.copulaOf_comp_strictMono` | `full` |
| `qrm-fgm-copula` | The function uv + θuv(1 − u)(1 − v) is the distribution function on [0, 1]² of some bivariate copula if and only if |θ| ≤ 1. | `MathFinLib/Probability/Dependence/CopulaFamilies.lean`, `MathFinLib.exists_isCopula_fgm_iff` | `full` |
| `qrm-fgm-spearman` | For |θ| ≤ 1, Spearman's rho (12E[U₀U₁] − 3) of the FGM copula is θ/3, so the family only reaches rank correlations in [−1/3, 1/3]. | `MathFinLib/Probability/Dependence/CopulaFamilies.lean`, `MathFinLib.spearmanRho_fgmCopula` | `full` |
| `qrm-clayton-tail-dependence` | For θ > 0 the Clayton copula function C_θ(u, u) = (2u^(−θ) − 1)^(−1/θ) satisfies C_θ(u, u)/u → 2^(−1/θ) as u → 0⁺ (lower tail dependence coefficient), proved at the level of the copula function. | `MathFinLib/Probability/Dependence/CopulaFamilies.lean`, `MathFinLib.tendsto_claytonCopulaFun_diag_div` | `full` |
| `qrm-clayton-copula` | For θ > 0 the measure claytonCopula θ is a bivariate copula whose distribution function equals C_θ(u, v) = (u^(−θ) + v^(−θ) − 1)^(−1/θ) for u, v ∈ (0, 1]. | `MathFinLib/Probability/Dependence/ClaytonCopula.lean`, `MathFinLib.isCopula_claytonCopula`, `MathFinLib.claytonCopula_real_Iic` | `full` |
| `qrm-hoeffding-covariance` | For square-integrable X, Y: cov(X, Y) = ∫∫ (P(X ≤ s, Y ≤ t) − P(X ≤ s)P(Y ≤ t)) ds dt. | `MathFinLib/Probability/Dependence/HoeffdingCovariance.lean`, `MathFinLib.covariance_eq_integral_cdf` | `full` |
| `qrm-covariance-ordering` | For two square-integrable pairs with the same marginal laws whose joint distribution functions are pointwise ordered, their covariances are ordered the same way. | `MathFinLib/Probability/Dependence/HoeffdingCovariance.lean`, `MathFinLib.covariance_le_covariance_of_cdf_le` | `full` |
| `qrm-default-correlation-bound` | For events A, B: cov(1_A, 1_B) ≤ min(P(A), P(B)) − P(A)P(B) (the comonotone Fréchet bound for default indicators). | `MathFinLib/Probability/Dependence/HoeffdingCovariance.lean`, `MathFinLib.covariance_indicator_one_le` | `full` |
| `qrm-marshall-olkin-survival` | For independent exponential T₁, T₂, T₃ with rates λ₁, λ₂, λ₃ and Xⱼ = min(Tⱼ, T₃): P(X₁ > s, X₂ > t) = exp(−λ₁s − λ₂t − λ₃ max(s, t)) for s, t ≥ 0. | `MathFinLib/Probability/Dependence/MarshallOlkin.lean`, `MathFinLib.marshallOlkin_survival` | `full` |
| `qrm-marshall-olkin-ftd` | In the Marshall–Olkin model with all three rates positive, the first-to-default spread −log P(min(X₁, X₂) > t)/t (equal to λ₁ + λ₂ + λ₃, `marshallOlkin_firstToDefault_spread`) is strictly below the sum of the single-name spreads (λ₁ + λ₃) + (λ₂ + λ₃). | `MathFinLib/Probability/Dependence/MarshallOlkin.lean`, `MathFinLib.marshallOlkin_firstToDefault_spread_lt` | `full` |
| `qrm-correlation-fallacy` | There exist random variables Z, Y, both N(0, 1), with cov(Z, Y) = 0 that are not independent, not jointly Gaussian, and whose sum is not Gaussian (Y = V·Z with an independent random sign V). | `MathFinLib/Probability/Dependence/CorrelationFallacies.lean`, `MathFinLib.exists_gaussian_uncorrelated_not_indepFun` | `full` |
| `qrm-evt-poisson-approximation` | For a nonnegative F, thresholds uₙ and h > 0: F(uₙ)ⁿ → h if and only if n(1 − F(uₙ)) → −log h. | `MathFinLib/Probability/Laws/ExtremeValue.lean`, `MathFinLib.tendsto_pow_iff_tendsto_nat_mul_tail` | `full` |
| `qrm-gev-max-stable` | For every shape ξ, x and n ≥ 1: H_ξ(cₙx + dₙ)ⁿ = H_ξ(x) with the explicit normalizations gevNormScale ξ n and gevNormLoc ξ n. | `MathFinLib/Probability/Laws/ExtremeValue.lean`, `MathFinLib.gevCDF_max_stable` | `full` |
| `qrm-exponential-gumbel-mda` | For r > 0 the exponential CDF lies in MDA(H₀) (witnessed by cₙ = 1/r, dₙ = log n/r): F(x/r + log n/r)ⁿ → exp(−e^(−x)). | `MathFinLib/Probability/Laws/ExtremeValue.lean`, `MathFinLib.cdf_expMeasure_inMDA` | `full` |
| `qrm-gpd-mda` | For β > 0 and every ξ ∈ ℝ, the generalized Pareto distribution function G_{ξ,β} lies in MDA(H_ξ). | `MathFinLib/Probability/Laws/GeneralizedPareto.lean`, `MathFinLib.gpdCDF_inMDA` | `full` |
| `qrm-gpd-mean-excess` | For the GPD law with ξ < 1, β > 0 and a threshold u ≥ 0 in the support: E[X − u | X > u] = (β + ξu)/(1 − ξ), linear in u. | `MathFinLib/Probability/Laws/GeneralizedPareto.lean`, `MathFinLib.integral_sub_cond_gpdMeasure` | `full` |
| `qrm-poisson-gpd-gev` | For N ~ Poisson(λ) independent of iid GPD(ξ, β) losses Yᵢ (ξ ≠ 0), and x ≥ 0: P(max_{i<N} Yᵢ ≤ x) = H_ξ((x − μ)/σ) with σ = βλ^ξ, μ = β(λ^ξ − 1)/ξ. | `MathFinLib/Probability/Jumps/PoissonMaxima.lean`, `MathFinLib.measureReal_poisson_max_gpd` | `full` |
| `qrm-quantile-convergence` | If Xₙ → Y almost surely and the α-quantile of Y is unique (F_Y(x) > α for every x above it), then the α-quantiles of the laws of Xₙ converge to the α-quantile of the law of Y. | `MathFinLib/Probability/Laws/QuantileConvergence.lean`, `MathFinLib.tendsto_quantile_of_tendsto_ae` | `full` |
| `qrm-glivenko-cantelli` | For pairwise independent, identically distributed real random variables with law μ (atoms allowed), almost surely the empirical distribution function converges to the CDF of μ uniformly on ℝ. | `MathFinLib/Probability/Laws/QuantileConvergence.lean`, `MathFinLib.tendstoUniformly_empiricalCDF_ae` | `full` |
| `qrm-quantile-convergence-in-distribution` | If Xₙ converges in distribution to Z and the quantile function of the law of Z is continuous at α ∈ (0, 1), then the α-quantiles of the laws of Xₙ converge to the α-quantile of the law of Z. The converse direction is not proved. | `MathFinLib/Probability/Laws/QuantileConvergence.lean`, `MathFinLib.tendsto_quantile_of_tendstoInDistribution` | `full` |
| `qrm-bernoulli-mixture-moments` | For defaults Yᵢ = 1{Uᵢ ≤ Q} with Q ∈ [0, 1], Uᵢ iid uniform and independent of Q: the probability that every obligor in a set s defaults is E[Q^|s|]. | `MathFinLib/Risk/Credit/BernoulliMixture.lean`, `MathFinLib.measureReal_iInter_default_eq_integral_pow` | `full` |
| `qrm-default-correlation` | In the exchangeable Bernoulli mixture, the default correlation of two distinct obligors equals Var(Q)/(E[Q](1 − E[Q])) (hence is nonnegative, defaultCorrelation_nonneg). | `MathFinLib/Risk/Credit/BernoulliMixture.lean`, `MathFinLib.defaultCorrelation_eq` | `full` |
| `qrm-one-factor-default-covariance` | In the one-factor Gaussian threshold model (F and ε₁, …, εₙ independent standard normals, asset correlation ρ < 1, default when √ρ F + √(1 − ρ) εᵢ ≤ Φ⁻¹(π)), two distinct obligors satisfy P(Dᵢ ∩ Dⱼ) − P(Dᵢ)P(Dⱼ) = Var(p(F)), with p(f) = Φ((Φ⁻¹(π) − √ρ f)/√(1 − ρ)) the default probability given the factor. | `MathFinLib/Risk/Credit/BernoulliMixture.lean`, `MathFinLib.oneFactor_measureReal_inter_default_sub_mul` | `full` |
| `qrm-one-factor-pd` | For independent N(0, 1) factor F and idiosyncratic ε, π ∈ (0, 1) and ρ ∈ [0, 1]: P(√ρ F + √(1 − ρ) ε ≤ Φ⁻¹(π)) = π. | `MathFinLib/Risk/Credit/BernoulliMixture.lean`, `MathFinLib.oneFactor_measureReal_default` | `full` |
| `qrm-large-portfolio-lln` | In the one-factor Gaussian threshold model with pairwise independent N(0, 1) idiosyncratic terms (any factor F, any π, ρ < 1), the default fraction of the first m obligors converges almost surely to p(F) = Φ((Φ⁻¹(π) − √ρ F)/√(1 − ρ)). | `MathFinLib/Risk/Credit/VasicekIRB.lean`, `MathFinLib.tendsto_oneFactorLossFraction_ae` | `full` |
| `qrm-basel-irb-formula` | In the one-factor Gaussian threshold model (standard normal factor, pairwise independent standard normal idiosyncratic terms, α ∈ (0, 1), ρ < 1), VaR_α of the default fraction of the first m obligors converges as m → ∞ to Φ((Φ⁻¹(π) + √ρ·Φ⁻¹(α))/√(1 − ρ)) (asrfQuantile), the worst-case default rate at the core of the Basel IRB formula. Loss given default, expected-loss subtraction and the maturity adjustment are not modelled. | `MathFinLib/Risk/Credit/VasicekIRB.lean`, `MathFinLib.tendsto_valueAtRisk_oneFactorLossFraction` | `full` |
| `qrm-equicorrelation-psd` | For d ≥ 2, the matrix with ones on the diagonal and ρ off it is positive semidefinite if and only if −1/(d − 1) ≤ ρ ≤ 1. | `MathFinLib/Choice/Portfolio/Equicorrelation.lean`, `MathFinLib.posSemidef_equicorrelationMatrix_iff` | `full` |
| `qrm-var-optimal-is-markowitz` | For a Gaussian random vector X, α ∈ (1/2, 1) and a set S of weights with a common expected portfolio loss, w₀ minimizes VaR_α(∑ wᵢXᵢ) over S if and only if it minimizes the portfolio variance wᵀΣw over S. | `MathFinLib/Risk/GaussianRiskMarkowitz.lean`, `MathFinLib.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec` | `full` |
| `qrm-es-optimal-is-markowitz` | For Gaussian factors and α ∈ (0, 1), expected shortfall and variance have the same minimizers on a common-mean set. For fully invested portfolios with a prescribed mean, optimality is equivalent to the portfolio's covariance with each asset being affine in that asset's mean loss. | `MathFinLib.isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec`, `MathFinLib.isMinOn_expectedShortfall_iff_lagrangian_FOC` | `full` |
| `qrm-var-subadditive-gaussian-portfolios` | For a Gaussian random vector X, α ∈ [1/2, 1) and weight vectors w, w': VaR_α(⟨w, X⟩ + ⟨w', X⟩) ≤ VaR_α(⟨w, X⟩) + VaR_α(⟨w', X⟩). | `MathFinLib/Risk/GaussianRiskMarkowitz.lean`, `MathFinLib.valueAtRisk_portfolio_add_le` | `full` |
| `qrm-systematic-floor` | For a covariance kernel with variance v ≥ 0 and common covariance ρv (ρ ≤ 1) and fully invested weights, the portfolio variance is at least ρv (the identity Var(w) = v((1 − ρ)·HHI(w) + ρ) is `dotProduct_mulVec_equicorrelated_of_sum_eq_one`). | `MathFinLib/Risk/EquicorrelationConcentration.lean`, `MathFinLib.mul_le_dotProduct_mulVec_equicorrelated` | `full` |
| `qrm-square-root-of-time` | For a geometric Brownian motion S_t = S₀exp((μ − σ²/2)t + σB_t) driven by a pre-Brownian motion and σ ≥ 0: the h-period log-loss −log(S_{t+h}/S_t) has VaR_α = −(μ − σ²/2)h + σ√h·Φ⁻¹(α), so the volatility term scales with √h. | `MathFinLib/Risk/SquareRootOfTime.lean`, `MathFinLib.valueAtRisk_gbm_loss` | `full` |
| `qrm-expectile-exists-unique` | For an integrable loss Y and α ∈ (0, 1) there is exactly one e with α·E[(Y − e)⁺] = (1 − α)·E[(e − Y)⁺] (the α-expectile). | `MathFinLib/Risk/Expectile.lean`, `MathFinLib.existsUnique_expectileGap_eq_zero` | `full` |
| `qrm-expectile-monotone` | For an integrable loss Y and 0 < α ≤ β < 1, the α-expectile is at most the β-expectile. | `MathFinLib/Risk/Expectile.lean`, `MathFinLib.expectile_mono` | `full` |
| `qrm-covariance-cauchy-schwarz` | For square-integrable X, Y on a probability space: cov(X, Y) ≤ √Var X · √Var Y. | `MathFinLib/Probability/Analysis/FiniteMeasureCauchySchwarz.lean`, `MathFinLib.covariance_le_sqrt_mul_sqrt` | `full` |
| `qrm-sd-principle-subadditive` | For k ≥ 0 and square-integrable X, Y: E[X + Y] + k·sd(X + Y) ≤ (E[X] + k·sd(X)) + (E[Y] + k·sd(Y)). | `MathFinLib/Insurance/StandardDeviationPrinciple.lean`, `MathFinLib.stdDevPrinciple_add_le` | `full` |
| `qrm-sd-principle-not-monotone` | For k ≥ 0 and a loss B ≤ 0 equal to −1 with probability q > 0 and 0 otherwise, if q(1 + k²) < k² then E[B] + k·sd(B) > 0 = the principle's value at the zero loss, although B ≤ 0. | `MathFinLib/Insurance/StandardDeviationPrinciple.lean`, `MathFinLib.stdDevPrinciple_not_monotone` | `full` |

Verification:
- The default `lake build` passed, including the curated `AxiomAudit.lean`, which gained 17
  headline guards, and the regenerated `AxiomAuditGen.lean` (450 guards).
- `lake lint` passed.
- The ledger reports 438 fresh, 0 stale and 0 missing entries; all 65 new entries were verified
  through the daemon.
- `pytest` passed 57/57.
- A three-agent values review (2026-10-01, `docs/values-review.md`) found ten prose overclaims,
  all corrected before verification.

### A price with a drift, and the integral against it (2026-09-29)

One entry added, `sc-ito-integral-against-drifted-price` (`full`). Corpus 373 → 374.

`Pricing/PricePathDrift.lean` adds `S = S₀ + ∫b ds + (σ●B)` next to the driftless
`MarketCompletenessInPrice.pricePath`, which is unchanged, so nothing downstream of it moves.
The drift is `AdaptedDrift.driftPath`, the pathwise integral of the representative of `b`, stopped
at `T`. `∫ψ dS` is `gainsDrift`, the drift integral of `ψb` plus
`itoIntegralAgainstCLM`.

`gainsDrift_eq_setIntegral`, the entry, proves the gains are a.e. `∫₀ᵀ ψ(s,ω) b(s,ω) ds + ∫ψ dM`.
The Itô half holds by definition. The work is on the drift half: `ae_slice_of_ae_trim` moves the
`trim`-a.e. identity `toLp (ψb) = ψb` onto a.e. path. Predictability makes the set measurable,
which is what lets the two a.e. quantifiers swap. `pricePathDrift_eq_setIntegral` reads the
price the same way.

`b = 0` recovers the driftless objects a.e. (`pricePathDrift_zero_drift`,
`gainsDrift_zero_drift`), not definitionally: the representative of `0` vanishes only almost
everywhere.
`memLp_mul_zero_drift` shows the side condition holds for every holding at `b = 0`, so
`gainsDrift_zero_drift` discharges it rather than assuming it.

Scope. `ψb ∈ L²(trim)` is a hypothesis. Square-integrability against the bracket does not imply
it, and `L²` is more than a pathwise integral needs. The drift term also reads `ψ` where the bracket does not: a holding in `L²(σ²·trim)` is
determined only where `σ ≠ 0`, while `∫ψb ds` reads it wherever `b ≠ 0`. On `{σ = 0, b ≠ 0}` the
gains depend on the representative, not only on the class. That is the set where a drift can be
collected without risk. For a discounted price, no arbitrage forces `b = σλ` and then it is
null; nothing here assumes it.
With `b ≠ 0`, `S` is not a martingale under `μ`, and neither completeness in the drifted price
nor a pricing-measure statement is claimed.

### Library wrappers: the upstream theorems are axiom-pinned (2026-09-25)

No statement or proof changed. The 18 `library_wrapper` entries re-export a Mathlib or
BrownianMotion theorem and count as delivered, but both axiom audits skipped names declared
outside `MathFinLib/`. BrownianMotion has `sorry`s at the pin (314f04a, and the same eight below
at 0d5b6eb, the 2026-10-02 bump), and two wrapper
snippets import modules that contain one. `cm-thm-4.3.7` imports LocalMartingale, whose import
closure has six sorried declarations: `isStable_submartingale` (LocalMartingale),
`Submartingale.stoppedValue_min_ae_le_condExp` (OptionalSampling), and
`Submartingale.uniformIntegrable_stoppedValue`, `Martingale.ae_tendsto_limitProcess` and both
`Martingale.condExp_limitProcess_ae_eq` lemmas (UniformIntegrable). `cm-thm-4.3.9` imports
DoobLp, which has two: `integral_iSup_le_norm_rpow_le` and `integral_iSup_norm_rpow_le`. The
other wrapper snippets reach no sorried BrownianMotion module. Importing a module with a `sorry`
does not make a theorem depend on it; `#print axioms` settles that.

The 29 upstream constants that wrapper proofs cite are now listed in `UPSTREAM_CITATIONS`
(`tools/verify/axiom_audit_gen.py`) and pinned in `MathFinLib/AxiomAuditGen.lean`. In build.yml
run 36151826318, 24 matched the standard three axioms and five reported fewer. None depends on
`sorryAx`:

| Entry | Upstream theorem | Axioms |
|---|---|---|
| `cm-thm-4.3.7` | `MeasureTheory.Martingale.stoppedProcess_indicator` (BrownianMotion) | the standard three |
| `cm-thm-4.3.9` | `ProbabilityTheory.maximal_ineq_nonneg` (BrownianMotion) | the standard three |
| `bm-thm-5.1.5` | `ProbabilityTheory.IsPreBrownianReal.isMartingale` (BrownianMotion) | the standard three |
| `bm-thm-5.3.2` | `ProbabilityTheory.IsPreBrownianReal.memHolder_mk` (BrownianMotion) | the standard three |

The other 25 come from Mathlib or Lean core. Twenty use the standard three; `min_eq_left` uses
only `propext`, and `Eq.symm`, `LT.lt.ne'`, `Pi.add_apply` and `inferInstance` use none.

Five scope notes described BrownianMotion as it was at an older pin. Four cited that pin
(51807683), `cm-thm-4.3.7` and `cm-thm-4.3.9` cited `#print axioms` checks made there, and
`bm-thm-5.1.5` said "Axioms-clean." They now cite the guards and the current names (`IsPreBrownian`
became `IsPreBrownianReal`). `bm-prop-5.1.2` now cites Mathlib, where
`IsGaussianProcess.isPreBrownianReal_of_covariance` has moved. Reading the five against their
statements turned up four older imprecisions, now fixed:

- `bm-thm-5.1.5` holds for any filtration carrying `IsFilteredPreBrownian`. The natural
  filtration is one of them, but the entry does not instantiate it.
- `bm-thm-5.3.2`'s almost-sure path claim needs `IsBrownianReal.mk_ae_forall_eq`, not only
  `mk_ae_eq`.
- `cm-thm-4.3.7`'s indicator form agrees with M<sub>t∧τ</sub> on {τ > 0}.
- `cm-thm-4.3.9`'s description now states the sharp form the Lean proves.

A follow-up brought the Lean docstrings of four of these snippets (`bm-thm-5.3.2`,
`bm-prop-5.1.2`, `cm-thm-4.3.7`, `cm-thm-4.3.9`) in line with their scope notes. It also fixed
`bm-thm-5.3.2`'s description, which allowed β = 0, and `sc-thm-7.1.1`, whose description said
f ∈ C². That theorem assumes f′, f″ and f‴ exist and are bounded, and the description now says
so. Its scope now uses the current names. It notes that `ito_formula_unrestricted` proves the
localization to C³ in local-martingale form, and it cites `ito_formula_L2_bddDeriv_mk` for the
path-continuity hypothesis.

`test_library_wrapper_citations_are_pinned` keeps the list in step with the corpus. Every wrapper
entry needs a row, each listed name must still appear in its proof, and each must be pinned. The
test cannot see a name that a row leaves out; that is still a review item.

### Girsanov: independent increments, proved (2026-09-25)

The first of the two gaps named in the next section, joint independence of the increments, is
closed in Lean; the second, path continuity, is not. `isBrownianOn_of_expMartingale` now
concludes, for the process `Y` under `Q` on `[0, T]`:

1. `Y_0 = 0` almost surely;
2. `Y_t − Y_s ~ N(0, t − s)` for `s ≤ t ≤ T`;
3. `HasIndepIncrements (fun t : Set.Iic T ↦ Y t) Q`: for any `t₀ ≤ ⋯ ≤ tₙ` in `[0, T]`, the
   increments are jointly independent (Mathlib's definition).

Together these fix every finite-dimensional law of `Y` on `[0, T]` to that of a Brownian motion.
That implication is not itself proved here; on the whole time axis `ℝ≥0` it is Mathlib's
`HasIndepIncrements.isPreBrownianReal_of_hasLaw`. Neither path continuity nor independence of the
increments from `𝓕_s` is stated.

Each increment `Y_t − Y_s` is independent of `𝓕_s` (`indep_increment_of_expMartingale`: integrate
the deterministic conditional MGF over `A ∈ 𝓕_s`), and adaptedness with increments independent of
the past gives `HasIndepIncrements` (`hasIndepIncrements_of_indep_past`, then
`hasIndepIncrements_of_expMartingale`). (An earlier proof ran an MGF induction over the increments
and a characteristic-function computation, `increments_iIndepFun_of_expMartingale`; both are
removed.) The pairwise lemmas `increments_indepFun_of_expMartingale`
and `Btheta_increments_indepFun`, and the two-increment code they used, are removed: pairwise
independence is `iIndepFun.indepFun` of the joint statement. One lemma,
`map_eq_gaussianReal_of_mgf`, replaces three copies of the MGF-to-law argument.

The four Girsanov entries get the stronger conclusion through that one theorem. `gir-const-theta-qbm`,
`gir-simple-adapted`, `gir-thm-9.1.8` and `gir-thm-9.1.8-predictable` now state `HasIndepIncrements`
in place of the pairwise property, and their names, descriptions and scope notes say so. They stay
`full`, revising the criterion recorded in the next section, whose Brownian conclusion included
path continuity. Each derives from primitives zero start, `N(0, t − s)` increments and
`HasIndepIncrements` on `[0, T]`, which fix the finite-dimensional laws of a Brownian motion. That
is the level at which these entries assume Brownian motion for `B` itself (`IsPreBrownianReal` or
`IsFilteredPreBrownian`), and `bm-prop-5.1.2` counts `IsPreBrownianReal` as a Brownian motion
modulo continuity. Each description says that path continuity is not stated. `sc-thm-9.1.8`, the
general case under Novikov's condition, stayed `reduced_core` then and is `full` since 2026-12-10.

Seven structure entries encoded "independent increments" the same pairwise way, and each now uses
`HasIndepIncrements`: the definitions `bm-def-5.1.1` (Brownian motion) and `cv-poisson-def`
(Poisson process), whose scope notes call them faithful encodings; the specifications
`bm-thm-5.1.7`, `bm-cor-5.3.4` and `bm-thm-5.3.5`, which assume the Brownian axioms (all three are
proved from `IsBrownianReal` since, `bm-thm-5.3.5` on 2026-12-25);
`sc-thm-9.1.1`, whose assumed conclusion is Gaussian independent increments; and `sc-thm-9.1.8`,
which has both. The two definitions also move from the index `ℝ` to `ℝ≥0`: indexed by `ℝ`, the
Brownian increment law constrained negative times as well. The specifications keep the index `ℝ`,
over which their conclusions are stated. `pp-prop-3.3.6` kept its pairwise hypothesis until it was
restated on `IsPoissonProcess` (see the 2026-12-10 section below).

### Girsanov: what the increment statements prove (2026-09-25)

*Partly superseded the same day by the section above: joint independence is now proved, path
continuity is still not stated, and the status question at the end of this section is settled
there.*

No statement or proof changed. Four `full` entries described their conclusion as "`B^θ` is a
`Q`-Brownian motion", two of them "in full". Each proves three properties of the drift-corrected
process under `Q`, on `[0, T]`:

1. `B^θ_0 = 0` almost surely;
2. `B^θ_t − B^θ_s ~ N(0, t − s)` for `s ≤ t ≤ T`;
3. `B^θ_t − B^θ_s` and `B^θ_v − B^θ_u` are independent for `s ≤ t ≤ u ≤ v ≤ T`.

The third is independence of two increments at a time. A Brownian motion also has jointly
independent increments, which fix its finite-dimensional law, and continuous paths. Neither is
stated. All four entries read the three properties off `isBrownianOn_of_expMartingale`
(`Probability/Brownian/ExpMartingaleQBrownian.lean`), whose conclusion has the same form.

| Benchmark ID | θ | Lean declaration |
|---|---|---|
| `gir-const-theta-qbm` | constant | `Btheta_isBrownianOn` |
| `gir-simple-adapted` | bounded, piecewise-constant adapted | `Btheta_simple_isBrownianOn` |
| `gir-thm-9.1.8` | bounded, continuous adapted | `Btheta_isBrownianOn_adapted` |
| `gir-thm-9.1.8-predictable` | bounded, predictable | `Btheta_isBrownianOn_predictable_of_bdd` |

Their names, descriptions, scope notes and snippet docstrings now state the three properties, and
so do the docstrings of the five Lean modules involved. The two Theorem 9.1.8 entries say in
`description` that the textbook conclusion is not derived in full. The same wording in the scope
of `gir-const-theta-marginal` and in the description and scope of `sc-thm-9.1.8` was corrected
with them, as were the notes further down this file. The declarations are named for the conclusion
(`isBrownianOn_of_expMartingale`, `Btheta_isBrownianOn*`).

The four entries stay `full` for now. By the vocabulary above, the two Theorem 9.1.8 entries are
narrower than the textbook theorem, whose conclusion is a Brownian motion, so they meet the
`reduced_core` definition unless the gap is closed in Lean. The hypothesis `IsExpQMartingale`
already fixes the conditional MGF of `Y_t − Y_s` given all of `𝓕_s`, so the missing step is to
show that a deterministic conditional MGF makes the increment independent of `𝓕_s`. Joint
independence of the increments over any partition then follows by induction, since the earlier
increments are `𝓕_s`-measurable.

### Higher derivatives are stated for the price (2026-09-18)

No entries were added. Twenty `full` entries now state a stronger theorem:

- the Greeks: the put, Black-76, Bachelier, digital and BS-Merton gammas, vanna, volga,
  charm, and both speeds;
- the call and put second strike derivatives, and Breeden–Litzenberger;
- the two bond second-order entries, the zero-coupon duration and convexity, and the
  Almgren–Chriss Euler–Lagrange equation;
- the gamma conjunct of `sc-bs-pde`.

Each used to differentiate an explicit lower-order formula, for example `∂_S Φ(d₁)`
rather than `∂²V/∂S²`. Its description named the higher derivative through a composition
with another result. The zero-coupon pair was weaker still: each stated a cancellation,
`(c·B)/B = c`, and was described as a derivative. Now each states the derivative of the
price itself: `HasDerivAt (deriv V) …`, `s ↦ deriv (V s) y` for a mixed partial, or
`deriv` inside the ratio. One congruence lemma, `hasDerivAt_deriv_of_eventually` in
`Probability/Analysis/DerivOfDeriv.lean`, carries each formula-level result over. It applies because
the formula is the lower derivative on a neighbourhood of the point.

Charm now also assumes `K > 0` and `S > 0`, which its delta needs. Almgren–Chriss no
longer assumes `sinh(κT) ≠ 0`, which no derivative ever used.

Most formula lemmas are now private. `hasDerivAt_bsCallFormula_SS`, shared across three files, is
renamed `hasDerivAt_Phi_bsd1_S` for what it states. The names `breedenLitzenberger`,
`almgrenChrissPath_satisfies_EL` and `bondPortfolio_immunization_second_order` now label
the genuine theorems.

`convexOn_bsCallFormula_K` and `convexOn_bsCallFormula_S` use the new lemmas in place of four private
transport helpers. `lognormalTerminalPDF_nonneg_via_strike_convexity` now takes its sign
from the strike convexity it is named for. Before, its convexity step was an unused
`have`, so the `docs/open-problems.md` entry calling that route "already proved" was not
true until now.

The native default `lake build` passed (9215 jobs), including `AxiomAuditGen.lean` with
333 guards. Each changed snippet elaborated with no errors, warnings or `sorry`: the
twenty restated entries and `sc-bs-pde-feynman-kac`, whose module changed. `pytest`
passed 52/52 in the verify container. The change restaled 94 ledger rows, and
`ledger-sweep.yml` (`scope: stale`) re-verifies them on runners.

### Implied volatility by bisection: convergence (2026-09-18)

The new entry below carries `formalization_status: full`. The bisection
iteration is a (noncomputable) definition in the library, not an assumed
sequence, and the entry proves an explicit rate, not only a limit. The generic
method lives in `MathFinLib/Probability/Analysis/Bisection.lean`. Its convergence theorem
takes the limit point as an input, in the form bisection uses: `σ ∈ [lo, hi]` is
the threshold of `f` against the target, `f x < C ↔ x < σ` on the bracket. It
assumes neither continuity nor strictness. A strictly increasing `f` with
`f σ = C` satisfies it, and then `σ` is the root. For the Black–Scholes call
price,
`bsCallFormula_continuousOn_sigma` and the intermediate value theorem supply the root;
`strictMonoOn_bsCallFormula_sigma` makes it the threshold and the only positive implied
volatility.

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `mf-impliedvol-bisection` | For `K, S, T > 0`, any `r`, and a bracket `0 < σ_lo < σ_hi` with `bsCallFormula(σ_lo) < C_obs < bsCallFormula(σ_hi)`: an implied volatility `σ ∈ (σ_lo, σ_hi)` exists and is the only positive one; after `n` halvings (`n = 0` is the midpoint of `[σ_lo, σ_hi]`) the bisection estimate is within `(σ_hi − σ_lo)/2ⁿ⁺¹` of `σ`, and the estimates converge to `σ` | `MathFinLib/Models/BlackScholes/BisectionIV.lean`, `MathFinLib.impliedVol_bisection_converges` (generic core: `MathFinLib/Probability/Analysis/Bisection.lean`) | `full` |

The lemma that the bracket contains exactly one root had an entry of its own,
`mf-impliedvol-bracket`, until 2026-12-25; it is a step of this one. Its proof now consumes Mathlib's `intermediate_value_Ioo` for
existence and uses strict monotonicity only for uniqueness; the statement is
unchanged. The textbook bisection theorem for a merely continuous `f` with a
sign change (convergence to *some* root) is now formalized — see the
straddle section below (2026-11-26).

The native default `lake build` passed, including `AxiomAuditGen.lean` (now
333 guards), and `lake lint` passed. Both bisection entries re-verified through
the daemon; the ledger reports 373 fresh, 0 stale, and 0 missing entries. The
arithmetic is exact over `ℝ`: no floating-point error analysis or stopping rule
is claimed.

### American put option boundary: geometric contribution (#175)

The two new entries below carry `formalization_status: full`. Their hypotheses
are only `K > 0`, `r > 0`, `σ > 0`, and `0 ≤ q ≤ r`. They concern the
actual stopping boundary on the constructed completed usual Brownian
filtration, not an assumed pricing-equation solution. Their time domain is
`Set.Ioi 0`. See [the declaration and definition map](american-put-boundary.md)
for the model, proof, and source provenance.

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `mf-american-put-log-boundary-convex` | `log(B(τ)/K)` is convex in positive time-to-expiry | `MathFinLib/Models/BlackScholes/American/Stopping/Regularity/PhysicalBoundaryConvexity.lean`, `MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn` | `full` |
| `mf-american-put-stock-boundary-strict-convex` | `B(τ)` is strictly convex in positive time-to-expiry | Same module, `MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn` | `full` |

The native default `lake build` passed, including `AxiomAuditGen.lean` and
the curated audit. Both new benchmark statements passed native verification;
the ledger reports 372 fresh, 0 stale, and 0 missing entries. These checks
support the formal statements, not independent mathematical peer review. No `C²`
boundary regularity, classical curvature, strict log-convexity, or `q > r`
result is claimed by these entries. The dated baseline below records the
prior corpus audit, not a verification of this addition.

### American put option boundary: analyticity, hypertranscendence, and the classical solution

The hypertranscendence entry carries `formalization_status: full`. Its hypotheses are
`K > 0`, `r > 0`,
`q ≥ 0` and `σ > 0`, with no upper bound on the dividend yield. It concerns the same constructed
boundary as the two convexity entries above. See
[the reference page](american-put-boundary.md#analyticity-and-hypertranscendence).

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `mf-american-put-boundary-hypertranscendental` | `0 < B(τ) < K`; `B` and `log(B/K)` are real analytic on `(0, ∞)`; a nonzero complex polynomial in `τ` and the derivatives of orders `0..n` of either has finitely many zeros on each compact subset of `(0, ∞)` | `MathFinLib/Models/BlackScholes/American/Hypertranscendence/Boundary/MarketStatement.lean`, `MathFinLib.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_hypertranscendental` | `full` |
| `mf-american-put-canonical-classical-solution` | The canonical market price and logarithmic boundary satisfy `DividendPutSolution` for `k > 0` and `0 ≤ h ≤ k` | `MathFinLib/Models/BlackScholes/American/Hypertranscendence/Boundary/MarketStatement.lean`, `MathFinLib.BlackScholes.AmericanPut.Hyper.canonicalMarketPrice_dividendPutSolution` | `full` |

The default `lake build` passed, including `AxiomAuditGen.lean`, which pins the
headline to `[propext, Classical.choice, Quot.sound]`, and `lake lint` passed. The
entry's snippet was verified natively (`ledger verify --use-exec` with `LEDGER_EXEC_LOCAL`). That
the boundary satisfies no algebraic differential equation over `ℂ(τ)` follows by clearing
denominators and is not stated separately. Nothing is claimed about the boundary at `τ = 0`.
The result is new and has not been refereed.

### Positive-maturity regularity of the canonical American put price

`mf-american-put-canonical-market-price-c1` records the joint `C¹` theorem at
`k > 0` and `0 ≤ h ≤ k`. `canonicalMarketPrice_contDiffOn_one` transfers Martin's
stopping-price theorem to the normalized usual-filtration market price, with log spot
and time to expiry as the two variables. The domain is the full positive-time half-plane.

`mf-american-put-boundary-late-strict-convexity` records strict convexity of the market
exercise boundary and its normalized logarithm on the open ray beyond the explicit
physical deadline. `mf-american-put-boundary-gap-complete-monotonicity-obstruction`
records Martin's low-rate obstruction for both normalized gaps on every nonnegative
tail, with `0 < k ≤ 1/529` and `0 ≤ h ≤ k`. Both are full statements of the cited
results in the pinned `AmericanPutConvexity` proof development.

### Implied volatility for every arbitrage-free price; the straddle form of bisection (2026-11-26)

Three new entries carry `formalization_status: full`, closing issue #317's first
two acceptance criteria. (1) **The `σ → 0⁺` limit** (`mf-bsV-sigma-zero-limit`,
`MathFinLib/Models/BlackScholes/ImpliedVolExistence.lean`,
`MathFinLib.tendsto_bsCallFormula_sigma_zero`): for `S, K, T > 0` the call price tends to
`max(S − K·e^{−rT}, 0)` as `σ → 0⁺`, by three cases on the forward offset
`log(S/K) + rT` — positive (both `Φ` terms tend to 1), negative (both tend to
0), zero (both tend to `1/2`, and the price vanishes with the forward). This is
the missing piece the module docstring of `ImpliedVolatility.lean` and the
`mf-implied-vol-exists-above-reference` entry named as unproved; both now scope
the sentence to themselves and point here. `BisectionIV.lean`'s
`impliedVol_bisection_converges` already converged the estimates on a straddled
bracket through strict monotonicity; the threshold form adds the endpoint case
`σ = σ_hi` and the root equation at the named threshold. (2) **Existence on the whole range** (`mf-implied-vol-existence`,
`MathFinLib.exists_impliedVol_of_lt`, the function `MathFinLib.impliedVol` with its
defining equation `impliedVol_defining_eq` and the junk disclosure
`impliedVol_eq_zero_iff`, sharpened to `impliedVol_eq_zero_iff_not_mem_Ioo`): every price in `((S − K·e^{−rT})⁺, S)` has a unique
positive implied volatility. The limit supplies a volatility pricing below `C`;
above it is the `σ → ∞` route of `exists_impliedVol_gt_of_bsCallFormula_lt`. Outside the range no
positive volatility prices to `C`: the strict lower bound `bsCallFormula_gt_intrinsic`
(`bsCallFormula > (S − K·e^{−rT})⁺` for `σ > 0`, from strict monotonicity and the `σ → 0⁺` limit) and
the strict upper bound `bsCallFormula_lt_S` make `impliedVol` the junk `0` exactly outside
the range for `S, K, T > 0`. (3) **The straddle form of bisection**
(`mf-bisection-straddle`; generic engine in
`MathFinLib/Probability/Analysis/BisectionStraddle.lean`): a step preserves the
straddle `{I | f I.1 < C ∧ C ≤ f I.2}`, and with `f` continuous on the bracket
the nested endpoints converge to a root `f r = C` at rate `(b − a)/2ⁿ⁺¹`, no
monotonicity (`bisect_tendsto_root`) — the textbook theorem the 2026-09-18
section above records as open; the threshold theorem of
`Probability/Analysis/Bisection.lean` becomes the corollary
`bisect_threshold_root` (continuity makes the limit an actual solution:
`f σ = C`). The bisection entry restates `bisect_tendsto_root` itself and the market-level specialization
`marketCallPrice_bisect_threshold_root`, which transfers the theorem to the Girsanov price of
the Black–Scholes market through `price_europeanCall_constGirsanovMeasure`; the existence entry
restates `exists_impliedVol_of_lt`, the market corollary `impliedVol_eq_model_vol` (which needs no
range hypothesis: the model volatility is the only positive volatility pricing to the call) and
`impliedVol_eq_zero_iff_not_mem_Ioo`; the limit entry restates the market corollary
`tendsto_marketCallPrice_sigma_zero`. A safeguarded Newton iteration and the rename of the
generic bracket lemma moved to a follow-up issue (#661), delivered in the section below.

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `mf-bsV-sigma-zero-limit` | `bsCallFormula K r σ S T → max(S − K·e^{−rT}, 0)` as `σ → 0⁺` (`S, K, T > 0`) | `MathFinLib/Models/BlackScholes/ImpliedVolExistence.lean`, `MathFinLib.tendsto_bsCallFormula_sigma_zero` | `full` |
| `mf-implied-vol-existence` | `C ∈ ((S − K·e^{−rT})⁺, S)` admits a unique positive implied volatility, realized by `impliedVol` | Same module, `MathFinLib.exists_impliedVol_of_lt` (existence and uniqueness) the market corollary `MathFinLib.impliedVol_eq_model_vol` and `MathFinLib.impliedVol_eq_zero_iff_not_mem_Ioo` (zero exactly outside the range), all pinned by the snippet; `impliedVol_defining_eq` module-only | `full` |
| `mf-bisection-straddle` | continuity plus an initial straddle converge bisection to a root at rate `(b−a)/2ⁿ⁺¹` (pinned: `bisect_tendsto_root`); at a Black–Scholes interior threshold the limit prices the option (pinned: `marketCallPrice_bisect_threshold_root`, the market specialization) | `MathFinLib/Probability/Analysis/BisectionStraddle.lean`, `MathFinLib.bisect_tendsto_root`; specialization in `ImpliedVolExistence.lean`, `MathFinLib.marketCallPrice_bisect_threshold_root` (pinned); `MathFinLib.bsCallFormula_bisect_threshold_root` (module-only) | `full` |

The blueprint node
`thm:implied-vol-existence` is delivered (frontier entry removed,
`MathFinLib.exists_impliedVol_of_lt` tagged). `lake build` and `lake lint` pass;
the ledger rows come from the hosted sweep on the branch.

### Bracketed iteration with a Newton proposal; the generic bracket lemma moved and renamed (2026-11-29)

One new entry, `mf-implied-vol-safeguarded-newton` ("Bracketed Iteration with a Newton Proposal:
Enclosure and Bisection Rate"), with `formalization_status: reduced_core`. The iteration splits a
straddling volatility bracket at a proposed point (`splitStep`), replaces a proposal outside the
open bracket by the midpoint, then takes one bisection step. Proved for an arbitrary proposal
`g : ℝ × ℝ → ℝ` (`MathFinLib.bsCallFormula_safeguarded_tendsto_root`,
`MathFinLib/Models/BlackScholes/ImpliedVolNewton.lean`, on the generic
`MathFinLib/Probability/Analysis/SafeguardedBisection.lean`): every bracket stays in `[σ_lo, σ_hi]`
and contains the unique positive volatility `σ` pricing to `C`, every step at least halves the
bracket, the width after `n` steps is at most `(σ_hi − σ_lo)/2ⁿ`, the midpoint estimate is within
half the current width of `σ` (an a posteriori bound, `abs_safeguardedMid_sub_le`), and the iterates
converge to `σ`, within `(σ_hi − σ_lo)/2ⁿ` after `n` steps. The Newton case is a corollary
(`MathFinLib.impliedVol_safeguardedNewton_converges`, giving the width bound, the convergence of the
iterates and the limit `impliedVol` from the bracket alone): the proposal is the Newton step of
`bsCallFormula − C` from the bracket midpoint with the vega as derivative. `hasDerivAt_bsCallFormula_sub_bsVega`
justifies that the proposal is the Newton step with the actual vega; the convergence guarantee does
not use it. The nested-bracket limit argument of
`bisect_tendsto_root` is generalized to a sequence of straddling brackets
(`exists_root_of_nested_straddle`), which bisection and the safeguarded iteration both use. The
bracket step of both is one `splitStep` (`bisectStep_eq_splitStep`), and the invariant and
monotone endpoints of both are `iterate_straddle_invariant`, `monotone_iterate_fst`,
`antitone_iterate_snd`. The guaranteed rate is one halving per step; a step uses up to three
evaluations of `f` (midpoint for the Newton step, the proposal, the new midpoint), so per
evaluation the guarantee is weaker than bisection's. Not derived: the
local quadratic rate of Newton's method for the iteration (`newtonStep_quadratic_error` stays the
only quadratic-rate statement), so the entry is `reduced_core`: what is proved is the bisection
rate and the enclosure. The rename: `impliedVol_bracket_exists` is now
`existsUnique_root_Ioo_of_strictMonoOn` (generic in `f`, with neutral binders `a b c`, in
`MathFinLib/Probability/Analysis/BisectionStraddle.lean` next to `exists_root_of_nested_straddle`);
its corpus entry `mf-impliedvol-bracket` is retitled "Unique Root in a Bracket for a Continuous
Strictly Increasing Function" and moves with it, and no alias is left. The blueprint node
`thm:implied-vol-newton` ("Bracketed iteration with a Newton proposal: enclosure and bisection
rate") is delivered (frontier entry removed, `MathFinLib.impliedVol_safeguardedNewton_converges`
tagged).

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `mf-implied-vol-safeguarded-newton` | enclosure, per-step halving and convergence to the unique positive implied volatility for the bracketed iteration, for any proposal (pinned: `bsCallFormula_safeguarded_tendsto_root`) and for the vega Newton proposal with limit `impliedVol` (pinned: `impliedVol_safeguardedNewton_converges`) | `MathFinLib/Models/BlackScholes/ImpliedVolNewton.lean`, `MathFinLib.bsCallFormula_safeguarded_tendsto_root` and `MathFinLib.impliedVol_safeguardedNewton_converges`; the snippet also pins `hasDerivAt_bsCallFormula_sub_bsVega`, and a market-price corollary (`impliedVol_safeguardedNewton_market_thm`, through `MathFinLib.impliedVol_eq_model_vol`, which needs no range hypothesis on the price) | `reduced_core` |

> **Live status (2026-09-18):** corpus
> **373**, **342 full + 18 wrappers = 360/373 delivery-ready**, 13 reduced cores, 0 placeholders.
> Ledger 373 fresh / 0 stale / 0 missing; `lake build MathFinLib` and `lake lint` green, `pytest`
> 59/59, `AxiomAuditGen` at 333 guards (243 curated). **Implied volatility by bisection** (above)
> is the newest round; the **American put exercise-boundary geometry** and the **Glosten–Milgrom
> spread** below precede it; the bracket
> compensator, the conditional bracket, the unconditional one, the **contracts tower**, the
> **Itô chain rule**, and its coherence pass follow.
>
> **2026-09-01 — adverse selection alone sets the spread (369 → 370).** A new section
> `MathFinLib/Execution/` opens with Glosten–Milgrom (1985). `Execution.spread_pos_of_model` proves
> `∫ V ∂μ[|buy] > ∫ V ∂μ[|sell]` from the trader mix — the informed event independent of the
> value, an informed trader buying exactly when the value is high, an uninformed trader tossing a
> coin. Corpus entry `mf-glosten-milgrom-spread-positive`.
>
> **The trade probabilities are derived, not posited.** `P(buy | V_H) = (1+p)/2` and
> `P(buy | V_L) = (1−p)/2` follow from the four primitives — the prior, the informed event
> independent of the value, informed traders trading on the value, uninformed traders tossing a
> coin — which is what makes this `full` rather than a restatement. They are stated on `μ.real`
> (`(μ[|H]).real B = (1 + p)/2`, `(μ[|Hᶜ]).real B = (1 − p)/2`). The quotes are honest Bochner
> integrals: with the payoff written as
> a constant plus an indicator, integrability is one line and the asset cancels, leaving
> `(V_H − V_L)` times the gap between the posteriors.
>
> **The seam is the load-bearing part.** `cond_real_eq` is Bayes in `ℝ` (on `μ.real`) once
> and generically; it is what identifies the model's `μ[H | B]` with the real function `postBuy`
> the closed form is about, and the buy and sell sides are then the same lemma applied twice with
> the likelihoods swapped. Without it the measure-theoretic half and the real-analysis half are
> true statements about unrelated objects. Conditioning on a null event is the zero
> measure and `x/0 ↦ 0`, so every step carries its non-nullity condition.
>
> **`0 < θ < 1` is a hypothesis issue #107's acceptance criterion omits, and the prior's two
> endpoints fail differently.** With `p < 1` a degenerate prior leaves nothing to be adversely
> selected: the posteriors coincide, the spread is exactly `0`, and `ask − bid > 0` is false. A
> degenerate prior with `p = 1` is worse, in two ways both machine-checked here: one trade event
> is null, and `quote_eq_zero_of_null` shows `cond` then returns the *zero measure*, whose
> integral is `0` — not a bad price but no price; and `spread_junk_at_corner` evaluates the closed
> form at `θ = 1, p = 1`, where it returns the **entire** `V_H − V_L`, the largest spread there
> could be, at the one point where the true spread is `0`, because `0/0 = 0`. Nothing errors in
> either case. `p = 1` on its own is admitted, not excluded — `spread_pos_of_model` derives
> `p ≤ 1` rather than assuming it, and at `p = 1` with `0 < θ < 1` both trade events still carry
> positive mass. It is the prior's endpoints that go. The derivation demands the hypothesis
> independently: the two trade probabilities need `μ H ≠ 0` and `μ Hᶜ ≠ 0`, so their hypotheses
> cannot be jointly satisfied without it. Two further hypotheses proved unnecessary and were
> removed rather than shipped:
> `p ≤ 1` is forced by `μ (H ∩ I) ≤ μ H`, and `μ H ≠ 0` in `postSell_eq` is forced by the trade
> probability itself.
>
> **The hypotheses are satisfiable, and that is a theorem.** A conjunction of measure-theoretic
> constraints proves nothing if no model meets it — the same failure this round is about, one
> level up. `MathFinLib/Markets/Microstructure/GlostenMilgromModel.lean` exhibits a six-point space (value high or
> low × informed or not × the uninformed trader's coin) discharging every hypothesis, symbolically
> in `θ` and `p`, so `spread_pos_witness` states the conclusion with no measure-theoretic
> hypothesis in front of it.
>
> **Not claimed, and this is the important half.** The competitive market maker is *not*
> formalized: `ask = E[V | buy]` and `bid = E[V | sell]` are posited by the shape of the
> conclusion, and Glosten–Milgrom's derivation of them from zero expected profit under competition
> is the assumed part. The sell event is modelled as `Bᶜ`, so there is no no-trade outcome — under
> the standard extension that admits one, `E[V | Bᶜ]` is not the bid. Nothing dynamic: no sequence
> of trades, no convergence of quotes to the true value. The model is two-valued and one-period,
> as in the paper's opening section.
>
> **2026-08-28 — the bracket is adapted, and it compensates `M²` (368 → 369).**
> `BracketCompensator.condExp_sq_sub_bracket` proves
> `𝔼[M_b² − ⟨M⟩_b | 𝓕_a] =ᵐ M_a² − ⟨M⟩_a` for `M = φ●B` on `[0,T]` — the property that makes
> `⟨M⟩` *the* compensator of `M²` rather than a formula with a suggestive name. Corpus entry
> `sc-bracket-compensator`.
>
> **The blocker it had to clear.** The 2026-08-27 entry below explicitly declined to claim the
> bracket adapted, because `⇑φ` is strongly measurable for the *predictable* σ-algebra, which
> mixes every `𝓕_s`. What is true is a **trace** statement: intersected with a band `(a,b] × Ω`,
> every predictable set is `Borel(ℝ≥0) ⊗ 𝓕_b`-measurable — on a generator `(c,d] × F` the *left*
> endpoint decides, either `c ≤ b` and `F ∈ 𝓕_c ⊆ 𝓕_b`, or `c > b` and the intersection is empty.
> Clamping the squared representative to the band makes it product-measurable at `b`; integrating
> the time variable out leaves an honestly `𝓕_b`-measurable function of `ω`
> (`measurable_bracketRep`, `bracketProcess_adapted`). With `⟨M⟩_a` adapted it splits off a
> conditional expectation, and the conditional bracket identity rearranges into the compensator
> statement.
>
> **Still not claimed.** No pathwise quadratic variation: nothing here takes a limit of sums along
> partitions, so `⟨M⟩` is `∫φ²`, not `[M]` (since 2026-12-23 `ItoBracket` proves the limit along
> dyadic grids and the bundled martingale). And no bundled `Martingale` structure for
> `t ↦ M_t² − ⟨M⟩_t`: the `Lp`-valued `M` supplies only a.e. adaptedness, which `Martingale` does
> not accept. This is also not Doob–Meyer — existence and uniqueness of a compensator for a
> general submartingale is untouched. Also landed this round: `bracketRep_bandGen`, which
> evaluates the pathwise bracket of a band generator as `Z²·(d−c)` and so retires the one
> "true by inspection, not formalised" caveat the previous round shipped.
>
> **2026-08-27 — the bracket is conditional (367 → 368).**
> `PointwiseBracket.condExp_band_second_moment` proves
> `𝔼[(M_b − M_a)² | 𝓕_a] =ᵐ 𝔼[⟨M⟩_b − ⟨M⟩_a | 𝓕_a]` for `M = φ●B` on `[0,T]` and `a ≤ b ≤ T`,
> the refinement the 2026-08-24 entry below left open. The bracket increment is `bracketRep`,
> the ω-wise `∫_a^b φ_u(ω)² du` of the class's own predictable representative — nonnegative,
> band-additive (`bracketRep_add`), monotone. Corpus entry `sc-bracket-conditional`.
>
> **What it does not claim, stated where the claim is made.** `bracketRep` is **not** asserted
> adapted: predictability of the representative does not give progressive measurability at this
> pin, so the bracket is delivered through its increments' *conditional expectations*, not as an
> adapted increasing process — which is also why the right-hand side is `𝔼[⟨M⟩_b − ⟨M⟩_a | 𝓕_a]`
> rather than `⟨M⟩_b − ⟨M⟩_a` (that is the classical statement, the increment being
> `𝓕_b`-measurable). No pathwise quadratic variation is constructed in this file (`ItoBracket` does
> it): nothing in the file takes a
> limit of sums along partitions.
>
> **The route, because it replaced the planned one.** The design of record (2026-08-25, part 1)
> was pair identity → density of the post-`a` generators → ε-extension, roughly 800 lines. It was
> dropped: the identity *is* the Itô isometry localised. A conditional-expectation identity is an
> identity of `𝓕_a`-set integrals; on such a set `𝟙_F` is a bounded `𝓕_a`-measurable factor, so
> `itoIntegralCLM_smulAdapted` folds it back inside the integral, `𝟙_F² = 𝟙_F` costs nothing,
> and both set-integrals meet at `∫_{(a,b]×F} φ² d trim_T` — one side by the isometry, the other
> by Tonelli through the trim. About 200 lines, no density argument and no ε. The band generators
> and conditional Brownian kernels from part 1 stay: they state the classical facts the general
> theorem abstracts, and reach coefficients it cannot (integrable rather than bounded).
>
> **2026-08-24 — the bracket earns its name (#200; corpus unchanged at 367).**
> `ItoIntegralAgainstMartingale.norm_sq_increment_eq_bracket` proves the unconditional second
> moment `𝔼[(M_b − M_a)²] = ⟨M⟩((a,b] × Ω)` for `M = φ●B` — the defining property quadratic
> variation is for, at the level of expectations, so the `d⟨M⟩ = φ²·trim_T` reading of
> `bracketMeasure` is no longer only motivation. The conditional refinement
> (`𝔼[(M_b−M_a)² | 𝓕_a] = 𝔼[⟨M⟩_b − ⟨M⟩_a | 𝓕_a]`) was the next rung on this seam and landed
> 2026-08-27 (entry above); an *adapted* bracket process, and any pathwise quadratic variation,
> stay unclaimed. Supporting change:
> `itoIntegralCLM_bandRestrict` (`∫ 𝟙_{(a,b]}·φ dB = M_b − M_a`) extracted from
> `itoIntegralAgainst_elementary`, which now consumes it.
>
> **FIXED — the CRR→BS convergence theorems were vacuous as stated
> (found 2026-08-19, fixed 2026-08-20).** All three carried
> `hna : ∀ n, BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)`,
> and no `(r, σ, T)` satisfies it: at `n = 0`, `crrStep T 0 = T / 0 = 0` (Lean
> division by zero), so `u = d = Real.exp 0 = 1` and `BinomialNoArb 1 1 0`
> demands `Real.exp 0 < 1`. Every theorem carrying it was vacuously true.
> Machine-checked: `¬ ∀ n, BinomialNoArb …` is provable for arbitrary `r σ T`.
>
> The hypothesis is now `∀ n, 0 < n → …`, which is all the limit ever consumed —
> both identity steps in the proof were already established eventually-in-`n`,
> and the only place needing `n = 0` was the `0 ≤ p ≤ 1` bound, which survives
> the degenerate step on its own (`crrProb_zero`). Restricting a hypothesis is
> not by itself evidence it can be met, so `MathFinLib.binomialNoArb_crr`
> (`MathFinLib/Models/Binomial/CRRConvergence.lean`) proves it can: whenever
> `|r|·√T < σ`, every step with `n ≥ 1` is arbitrage-free, since
> `√(T/n) ≤ √T` bounds all of them at once. Both restrictions are necessary —
> `n = 0` is degenerate, and for a fixed `n` a large enough `|r|` pushes
> `e^{rΔt}` outside `[d, u]`. Affected
> `binomialPrice_call_tendsto_bs_closed`, `binomialPrice_call_tendsto_bs`,
> `tendsto_integral_put`, the entry `mf-crr-bs-call-convergence` (which keeps
> its `full` tier — the proof was always a real derivation; it is the statement
> that asserted nothing) and the README landmark row.
>
> Worth recording *why* nothing caught it: the proof never exploited the
> vacuity, so every gate passed honestly. The axiom audit, kernel replay, ledger
> freshness, the `sorry` scan, `lake build`, `lake lint` and even the
> prose-vs-statement gate are all satisfied by a vacuous statement — the last
> one compares prose against a statement that is itself empty. Soundness gates
> ask whether the proof is valid, and it was. Nothing asked whether the
> hypothesis was inhabited. It surfaced only because the Palomar submission
> (`docs/palomar.md`) forced the statement to be restated for an outside
> auditor in Mathlib alone.
>
> **2026-08-17 — the contracts tower: a reified payoff language, closed to Black–Scholes (358 →
> 367).** Five new modules under `MathFinLib/Contracts/`, nine entries `mf-contract-*`. `Core.lean`
> reifies a payoff as data — `Payoff ι` / `Contract ι` inductives over a **typed** underlying
> index `ι` (`ι = Unit` for the single-asset instances below), not the inline lambda every other
> payoff in the library is written as. `Adapted.lean` proves the reification pays for itself:
> `Payoff.measurable_eval_of_obsList_le` is the adaptedness hypothesis a `Payoff` will need to
> be a legitimate stochastic-integral integrand — `𝓕 u`-measurability follows from every
> observation date in `obsList` (a syntactic, sufficient-not-necessary over-approximation)
> being `≤ u`; **it still has no consumer**, since `Pricing.lean` integrates against a fixed
> measure, never a filtration. Its a.e.-measurable sibling `Payoff.aemeasurable_eval` does have
> one as of 2026-08-19: `CappedCall.lean`'s `integrable_europeanCall_pathPV` calls it directly,
> needing exactly the `AEMeasurable` strength `BSCallHyp` supplies rather than the `Measurable`
> its own unconditional sibling `Payoff.measurable_eval` proves — that one stays consumed only
> internally, by `aemeasurable_eval` on measurable representatives, not by `CappedCall.lean`.
> `Pricing.lean` integrates `pathPV` against a measure into `Contract.value`, proves it linear
> (`value_scale` unconditional, `value_both` needing both integrability hypotheses —
> `integral_add` is false without them), and proves `value_deliverAsset` /
> `value_process_martingale` from `Martingale.condExp_ae_eq` and `martingale_condExp` alone —
> deliberately **no** `IsEMM` hypothesis anywhere in the file, since neither theorem touches the
> mutual-absolute-continuity content (`ac`/`ac'`) that turns a martingale measure into an
> *equivalent* one. `BlackScholes.lean` and `CappedCall.lean` close the loop: `value_pay_eq`
> reduces `Contract.value` on any single-cashflow contract to exactly the payoff integral, so
> `value_europeanCall`/`value_europeanPut`/`value_digitalCall` reach `bs_call_formula` /
> `bs_put_formula` / `bs_cash_or_nothing_formula` by one `rw` each, and `value_cappedCall` reaches
> the bull-spread difference by **composing** `value_europeanCall` twice through
> `Contract.value_both`/`value_scale` — no third integral. `cappedCall_payoff_eq` is a separate
> theorem (`mf-contract-capped-call`) transporting the existing pointwise identity
> `cappedCall_eq_bull_spread` onto the composed contract's `pathPV`; it, not the definition's
> name, is what earns `cappedCall` its name, and the corpus keeps the payoff and value claims as
> two entries (`mf-contract-capped-call` / `mf-contract-capped-call-value`) rather than one that
> would silently attach the pricing result to whichever entry a reader opens first.
>
> **The honest ceiling, stated once for the whole tower.** `Payoff` is a finite inductive walked
> by `List`-valued `obsList`, so every instance here is a payoff kernel over a **finite**
> observation grid — no continuously-monitored barrier is expressible. Rung (c) (the
> `BlackScholes.lean`/`CappedCall.lean` reductions) is **single-asset**, `ι = Unit`, under the
> `BSCallHyp` hypothesis bundle each closed form already needed; nothing here prices under a
> model that is not separately assumed. The martingale rung (`value_deliverAsset`,
> `value_process_martingale`) is the **value process**, not the hedge: it does not identify
> `Contract.value` with the initial wealth of a replicating strategy (that primitive,
> `MarketCompletenessInPrice.exists_replicating_strategy_in_price`, landed on `main` the day
> before this round and is the natural next rung, deferred). And none of it is a term-sheet
> formalisation — no calendar, business-day convention, disruption, corporate action or issuer
> credit exists at any instantiation, and no entry's `description` or `formalization_scope`
> claims one. Consulted as a source, not a template: Bilokon, *The Contract Is Not the Model*
> (working paper, 2026); see `docs/sources.md` for what was taken and what was not. All nine
> entries axioms-clean, `full`. Net: corpus 358 → **367**, **327 full → 336 full** + 18 = 354/367
> delivery-ready, 13 reduced, 0 placeholders.
>
> **2026-08-17 — coherence pass over the chain-rule tower (corpus unchanged at 358).** No new
> entries; the round is about what the previous one asserted rather than proved.
>
> * **The uniqueness clause now says what it should.** The band identity is summed over a whole
>   simple process (`itoIntegralAgainst_simpleProcess`), so
>   `itoIntegralAgainst_unique_of_riemannStieltjes` takes agreement with the *written-out* sums
>   `∑ₚ V(p)·(M_{p.2} − M_{p.1})` — a hypothesis naming no stochastic integral — rather than
>   agreement with the object being characterised. Closes #195.
> * **A theorem that may have been vacuous is now known not to be.** `Martingale` requires
>   adaptedness pointwise; `pricePath`, built from `Lp` classes, supplies only its a.e. version,
>   so `PricingMeasureL2Density`'s martingale hypothesis had **no exhibited witness**. The
>   statements are now carried on an abstract adapted `S` agreeing a.e. with the price — the form
>   `IsEMM` already used, for the same reason — and
>   `exists_density_price_martingale` supplies the witness via `pricePathCondExp`, the price
>   rebuilt from `μ[· | 𝓕_t]`. This is the price-side counterpart of `pricesGainsAtZero_self`.
>   Nothing in the gate stack could see this: the theorem was true, axiom-clean and green.
> * **A duplicated proof removed and a definition deduplicated.**
>   `ItoIntegralL2.uncurry_ae_eq_sum_rectTerm_of_ae_fst_ne_zero` states the band decomposition for
>   *any* measure charging the time origin nothing — generalised over the `MeasurableSpace` too,
>   which is the part that lets a trimmed measure reuse it. `elemIntegrand` became the primitive
>   and `rectTerm` its `rfl`-equal instance. Closes #197.
> * **A hypothesis deleted and one weakened.** `hDmeas : Measurable ⇑D` was derivable
>   (`Lp.stronglyMeasurable`) and was carried through five theorems and out into the corpus;
>   `hD` is now a.e. rather than pointwise. `lake lint` then found `bracketMeasure_mulLI`'s
>   `[IsProbabilityMeasure μ]` unused.
> * **`d⟨ψ●M⟩ = ψ² d⟨M⟩`** (`bracketMeasure_mulLI`): the construction is closed under itself.
> * **Prose corrected.** `bracketMeasure` is *defined* as `φ²·trim_T`; the repo constructs no
>   quadratic variation, so the identification with `d⟨M⟩` is motivation, and the docstrings and
>   `leaps.md` now say so. Earning the name is #200; #199 and #201 carry the other deferrals.
>
> **2026-08-16 — the chain rule, the integral against a price, and the pricing measure
> (353 → 358).** For a predictable `L²` driver `φ` and `M = φ●B`, the integrands
> square-integrable against `M` are the bracket-weighted `L²(φ²·trim_T)`, and
> `ItoIntegralAgainstMartingale.itoIntegralAgainstCLM` is `itoIntegralCLM` precomposed with
> multiplication by `φ`. Both factors are isometries, so `‖∫ψ dM‖ = ‖ψ‖_{L²(⟨M⟩)}` — the Itô
> isometry against `M`, and the reason the weighted space is the right domain. Five entries:
> `sc-ito-chain-rule` (`∫ψ dM = ∫ψφ dB`), `sc-ito-integral-band`
> (`∫ Z·1_{(a,b]} dM = Z·(M_b − M_a)`, the Riemann–Stieltjes agreement that identifies the
> construction), `sc-simple-dense-bracket` (simple processes dense in the weighted `L²`),
> `gir-replication-in-price`, `gir-pricing-measure-density`.
>
> **What changed for the pricing measure.** `gir-pricing-measure-unique` (2026-08-07) assumed
> `PricesGainsAtZero`. `gir-pricing-measure-density` **derives** it: for `S = S₀ + (σ●B)` with
> `σ ≠ 0` a.e., a probability measure `Q = D·μ` with `D ∈ L²(μ)` under which `S` is a
> martingale prices the traded gains at zero, hence agrees with `μ` on all of `𝓕ᴮ_T`. The
> functional `ψ ↦ 𝔼_Q[∫ψ dS]` is an inner product against the density composed with an
> isometry, so continuity is `innerSL`'s; it vanishes on a band because that integral is a
> bounded predictable weight against a `Q`-martingale increment, then on simple processes by
> linearity and the `Lp` band decomposition, then everywhere by density.
>
> **Scope, stated plainly, and unchanged where it was already honest.** Square-integrability of
> the density is not removable by this argument — it is exactly what buys continuity. The price
> is **driftless** by construction; a drift term is additive and is what the HJM bond dynamics
> need. `σ ≠ 0` a.e. is required (only that — no uniform lower bound; the weighted norm
> rescales). Only `complete ⟹ unique` is delivered, the Jacod–Yor converse being untouched, and
> the agreement `Q = μ` is **on `𝓕ᴮ_T`**, saying nothing off that σ-algebra. The single-band
> identity does **not** come with a stated summed version over a general simple process: what
> exists is the `Lp` decomposition `simpleAssemblyOfMeasure_eq_sum_bands` it would follow from,
> and `itoIntegralAgainst_unique` correspondingly takes agreement on simple processes rather
> than on written-out sums. Degenne's axiomatic `IsStochasticIntegral` characterisation is the
> right frame for that uniqueness clause but exists only on `v4.33.0-rc1`, so instantiating it
> waits for a stable pin. *(2026-10-02: both have moved. The summed identity landed as
> `itoIntegralAgainst_simpleProcess`, and the integral is now an instance of
> `IsStochasticIntegral`, `sc-ito-is-stochastic-integral` above
> ([#196](https://github.com/formal-applied-math/mathfinlib/issues/196)).)*
>
> **Superseded status (2026-08-07):** corpus
> **353**, **322 full + 18 wrappers = 340/353 delivery-ready**, 13 reduced cores, 0 placeholders.
> Ledger 353 fresh / 0 stale / 0 missing; `lake build` and `lake lint` green with no `#guard_msgs`
> failure. The round covered martingale representation + market completeness, then the localized Itô
> formula naming its integrand, then the description-semantics fix below; the last two entries are
> the downside-performance-metrics work of
> [#173](https://github.com/formal-applied-math/mathfinlib/pull/173) and the von Neumann–Morgenstern
> lotteries of [#178](https://github.com/formal-applied-math/mathfinlib/pull/178).
> `itoIntegralCLM` was already a `LinearIsometry` from the predictable `L²(dt⊗dμ)` integrands into
> `L²(μ)`. `MathFinLib/Probability/Brownian/MartingaleRepresentation.lean` identifies its image exactly:
> `itoIntegralCLM_surjective_onto_centered` says the Itô integrals together with the constants
> exhaust `lpMeas ℝ ℝ 𝓕ᴮ_T 2 μ`, and `itoIsometryEquiv` bundles the isometry as an equivalence onto
> the centered part. The route is orthogonal decomposition against the (closed, because isometric)
> range, plus totality of the step-integrand Doléans exponentials
> (`VectorExponentialTotality.eq_zero_of_orthogonal_prod_stepDoleans`,
> `DoleansStepRepresentation.exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one`), settled on the dyadic cylinder
> σ-algebras of `BrownianCylinderGeneration`, whose supremum is the natural filtration
> (`iSup_cylinderFiltration_eq_natFiltration`). No Malliavin calculus and no adapted-integrand Itô
> formula. Centering, `𝔼[∫₀ᵀ φ dB] = 0`, is proved a floor down as
> `FilteredIto.integral_itoIntegralCLM`, not assumed.
> **`gir-thm-9.3.4` flips `reduced_core → full`** (14 → 13 reduced cores): it had been a `Prop`
> structure whose conclusion was a bundled field read off by projection, and it now re-exports
> `martingale_representation`, the process form the entry states.
> Three new entries. `gir-mrt-range-surjective` is the submodule form above.
> `gir-market-completeness` (`MathFinLib/Pricing/MarketCompleteness.lean`,
> `exists_replicating_strategy`) is the finance reading: every `L²` `𝓕ᴮ_T`-claim is the terminal
> wealth `𝔼_μ[H] + ∫₀ᵀ φ dB` of a strategy, with a *unique* hedge. `gir-pricing-measure-unique`
> (`measure_eq_of_pricesGainsAtZero`) is uniqueness of the pricing measure on the Brownian
> filtration, for measures that price the traded gains at zero.
>
> **Scope of the Brownian uniqueness result.** See [the trading-limit converse](ftap.md)
> for continuous prices. The earlier `gir-pricing-measure-unique` is **not** the
> unconditional second FTAP, and it does **not** follow from `IsEMM` alone. The textbook argument
> needs the replicating wealth to be a stochastic integral against the price `S`, hence a martingale
> under every EMM; the wealth process martingale representation builds is an integral against `B`,
> and `S` and `B` share only a filtration. That fair-game step is therefore a named hypothesis,
> `PricesGainsAtZero Q`: every terminal Itô integral is `Q`-integrable with zero `Q`-mean. What is
> hypothesised is step (i) of the textbook proof; what is proved is step (ii). The hypothesis is
> guarded by two proved facts rather than asserted: `pricesGainsAtZero_self` (`μ` satisfies it, so
> nothing here is vacuous) and `pricesGainsAtZero_of_gains_martingale` (it follows from the textbook
> gains-martingale condition). The corollary `emm_unique_of_complete` consumes only the `isProb` and
> `ac` fields of `IsEMM`; its `martingale` field rides along unused, kept so the statement stays in
> the vocabulary a reader looks it up under. Only `complete ⟹ unique` is delivered — the converse
> needs the Jacod–Yor extreme-point characterisation and is out of scope.
> The companion `superReplication_eq_emm_price` is the continuous-time superreplication duality, and
> its "EMM price" is `𝔼_μ[H]`. It does **not** close
> [#39](https://github.com/formal-applied-math/mathfinlib/issues/39): `Pricing/SuperhedgingDuality`
> is a finite-state one-period matrix model whose Farkas gate is untouched. The two equalities hold
> for structurally different reasons, separation there and martingale representation here, and
> neither implies the other. The hedging strategy class is the Itô-integrable predictable integrands,
> wider than `ContinuousMarket.SimpleStrategy`; the widening is forced, since a general `L²` claim is
> not the terminal value of any piecewise-constant holding. `ContinuousMarket` itself is untouched
> apart from a scope paragraph. All four entries axioms-clean.
>
> **The localized Itô formula now names its integrand**
> ([#183](https://github.com/formal-applied-math/mathfinlib/issues/183), closed 2026-08-07; no corpus
> entries added, five strengthened). The chain
> `ito_formula_td_L2_bddDeriv → cutoff_bddDeriv → ito_formula_td_localized → ito_formula_itoProcess →
> ito_formula_gbm`/`ito_formula_expBrownian → discountedGBM_eq_itoIntegral` was a run of bare
> existentials, so no consumer could identify the diffusion coefficient — the library could not say
> "the delta is `σŜ`". Every link now carries `gfx =ᵐ [the integrand]`, ending at `gfx =ᵐ [σ·Ŝ(·)]`
> for the discounted GBM, and `sc-thm-7.1.2`, `sc-ito-formula-localized`, `sc-ito-formula-gbm`,
> `sc-discounted-gbm-ito` and `sc-ito-formula-ito-process` state it. **This closed a fidelity gap, not
> just a convenience one:** all five entries' `description` and docstring already wrote the integral as
> `∫₀ᵀ f_x(s,B_s) dB_s` / `∫₀ᵀ σŜ(s) dB_s` while the Lean said only `∃ gfx` — the prose was ahead of
> the statement. The identification argument is a general `Lp` fact
> (`ae_eq_of_tendsto_Lp_of_tendsto`: an `L²` limit agrees a.e. with a pointwise limit of a.e.
> representatives, via subsequence a.e. convergence) applied to the observation that each cutoff's
> chain-rule integrand is *eventually constant* at `f_x(·, B)` at every point. `L²` membership of
> `f_x(·, B_·)` comes out of the identification rather than being a prerequisite. The forgetful wrapper
> `ito_formula_td_L2_bddDeriv`, whose only job was to drop the conjunct
> `ito_formula_td_L2_bddDeriv_explicit` already carried — the mechanism that created the gap — is
> merged away: the two are one theorem under the shorter name.
>
> **The audit that followed** (2026-08-07, corpus unchanged). Two overstatements in one day stopped
> being a one-off, so the class was swept repo-wide. `sc-thm-7.1.1` had the identical defect one tower
> over — description writing `∫₀ᵗ f'(B_s) dB_s` over an `∃ gf'` — now fixed through
> `itoIntegralCLM_of_bdd_cont → ito_formula_L2_bddDeriv → _mk`. Four descriptions corrected where
> they claimed the textbook theorem and the entry delivers less (`cm-thm-4.3.10` no `L^p` convergence,
> `sc-thm-8.2.5` uniqueness not existence, `sc-thm-7.4.5` constant `σ`, `sc-thm-9.2.1` the Feynman–Kac
> identification not PDE uniqueness). The README's landmark row for `ito_formula_unrestricted` was
> rendering a local-martingale theorem as an integral identity. And
> `ae_fst_mem_Ioc_trimMeasure` existed six times across five files; five retired. The mechanical
> slice is now gated (`test_prose_does_not_outrun_statement`, negative-controlled against the three
> conjuncts it exists to protect); the judgment slice is a standing first pass in the values-review
> protocol and in `CLAUDE.md`.
>
> **`description` now has one job** (2026-08-07, closing that open item). All 36 textbook-framed
> descriptions were read against their statements and **15 — 42% — claimed more than the Lean
> proved**. Beyond the five already corrected: a sign error (`mart-prop-2.5.5` wrote `(X_n−a)⁻`
> where the theorem proves the submartingale `(X_N−a)⁺`); a stale description contradicting its own
> status (`gir-thm-9.1.8` said "Kept reduced_core" on a `full` entry); a multivariate claim delivered
> only in 1-D (`dist-thm-B.1.2-affine`); `[B,B]_t = t` where the theorem proves the L¹-mean
> `E[Σ(ΔB)²] → t` (`sc-thm-6.1.1`); plus local-vs-global Hölder, one of two tower equalities,
> unclaimed continuity of a stopped process, and two Poisson entries stating increment laws for a
> pair where the prose said "process" and "family".
>
> The rule is now: **`description` states the theorem as this entry proves it**; where an entry
> delivers less than the source theorem it is named after, the description says so. The structural
> cause was an asymmetry — `formalization_scope`, the honest per-entry disclosure, exists on every
> entry and was **not** exported, while `description` was. The claim shipped and the disclosure
> stayed home. `tools/verify/hf_dataset.py` now publishes both.
>
> **Record correction (2026-08-04, drafter attribution — no theorem changed):** corpus
> **348**, **316 full + 18 wrappers = 334/348 delivery-ready**, 14 reduced cores, 0
> placeholders — all unchanged; this touched `metadata.provenance` only, and the ledger
> stayed 348 fresh because the input-hash covers snippet + imports + pins, not metadata.
> `mf-performance-gain_to_pain` and `mf-performance-upside_capture` recorded
> `statement_source: magistral-autoform`. They landed **2026-07-31**; Magistral left the
> drafter on **2026-07-27** (foundry `17ac296`), so they cannot have been drafted by it.
> The name was baked in at ENQUEUE rather than written by the stage that ran — the defect
> `assemble.py::sanitize_provenance` exists to stop, added after these had already merged.
> Both are scrubbed to the drafter-agnostic `autoform` via that same function, so their
> `formalization_scope` prose now reads "autoformalized statement" rather than
> "magistral-drafted statement". `mf-fixedincome-swap` (#66) and
> `mf-insurance-premium-principles` (#85) landed 2026-07-18, genuinely in the Magistral
> era, and **keep** their attribution — the correction is not a rename.
> `formalization.yaml` had a second fault of the same family: it derived the drafter from
> provenance correctly and then attached it to the TOTAL, crediting one drafter with all
> four entries. It now tallies per drafter ("Magistral (2) and an unnamed drafter (2)"),
> with `test_the_disclosure_does_not_generalize_one_drafter_to_every_entry` asserting the
> property. Full rationale in [`values-review.md`](values-review.md).
>
> **Prior (2026-07-31, speed greeks + caplet/floorlet parity — closes #8, #27):** corpus
> **348**, **316 full + 18 wrappers = 334/348 delivery-ready**, 14 reduced cores, 0 placeholders.
> Three entries finishing two contributions that had been open since June (#36, #38, mertunsall)
> and had gone stale against the pin bump.
> `mf-bs-speed` (`Models/BlackScholes/HigherGreeks`): **speed** `∂³V/∂S³ = ∂Γ/∂S =
> -ϕ(d₁)(d₁ + σ√τ)/(S²σ²τ)`. Placed beside vanna/volga/charm rather than in the PDE file —
> gamma *is* the quotient `ϕ(d₁)/(S σ √τ)` (`hasDerivAt_bsCallFormula_SS`), so speed is one quotient rule
> away, with `ϕ'(d₁) = -d₁ϕ(d₁)` supplying the numerator derivative. The contribution also
> corrected the formula in issue #8, which was algebraically wrong.
> `mf-black76-speed` (`Models/Forwards/Black76Greeks`): the discount factor is `F`-independent, so the
> Black-76 speed is a bare-term `const_mul` of the `r = 0` BS speed, with `e^{-rT}` live in both
> the function and the value — matching the sibling greeks, so the `r` binder is load-bearing.
> `mf-caplet-floorlet-parity` (`Models/Forwards/Black76`): `V^caplet - V^floorlet = α·(F - K)`, derived by
> *applying* `swaption_payer_receiver_parity` rather than re-running the same `Phi`-symmetry
> argument — `blackCaplet_eq_blackPayerSwaption` records that a caplet is the payer swaption's
> formula with the accrual factor where the annuity sits. The caplet and floorlet price
> definitions carry no benchmark entry of their own: price-equals-definition closes by `rfl`, so
> they are exercised through the parity identity and the ledger instead, and the
> definitional-`rfl` allowlist stays empty. Axioms-clean.
>
> **Prior (2026-07-31, forward-rate agreement — closes #67):** corpus **345**,
> **313 full + 18 wrappers = 331/345 delivery-ready**, 14 reduced cores, 0 placeholders.
> `mf-fixedincome-fra` (`Models/Rates/FRA`, closes #67; the first outside contribution to the
> corpus): the simple forward rate `F = (P(0,T₁)/P(0,T₂) - 1)/δ`, FRA value
> `V = δ·P(0,T₂)·(F-K)`, its expanded discount-factor identity, and the fair-rate equivalence
> `V = 0 ↔ K = F`. The generic discount-factor algebra is stated once and instantiated on the
> existing `zcbPrice` curve; `P(0,T₂) ≠ 0` is *derived* from `zcbPrice_pos` rather than assumed, leaving
> `δ ≠ 0` as the only hypothesis — the natural-generality discipline applied without prompting.
> The proof structurally consumes `MathFinLib.zcbPrice`; it does not encode the conclusion in a `let`
> binding or close a benchmark with `rfl`.
>
> **Prior (2026-07-31, gain-to-pain + upside capture — closes #161, #162):** corpus
> **344**, **312 full + 18 wrappers = 330/344 delivery-ready**, 14 reduced cores, 0 placeholders.
> `mf-performance-gain_to_pain` and `mf-performance-upside_capture`
> (`Choice/Performance/RatiosExtended`): the two realised-path ratios join the four moment ratios
> already in that module. `gainToPain` is written on Mathlib's positive/negative parts
> (`r⁺`, `r⁻`) rather than open-coded `max _ 0`, which buys `posPart_sub_negPart` and hence
> `one_le_gainToPain_iff` — the ratio clears 1 exactly when the period was profitable, the
> statement that makes the definition worth having. `upCapture_smul` is degree-one
> homogeneity in the portfolio leg.
>
> Both landed as **one** refined change consolidating four duplicate autoform PRs
> (#163/#165 for #161, #164/#167 for #162 — the pipeline drafted each target twice). Each
> draft carried a **spurious division guard** (`0 < ∑ r⁻`, `∑ b ≠ 0`) that neither issue
> asked for and neither proof needs: in Lean `x / 0 = 0`, so nonnegativity and homogeneity
> both hold unconditionally. The guards are dropped, so the merged statements are strictly
> *stronger* than the drafted ones. Each draft also created a new one-lemma module instead of
> the `RatiosExtended` module both issues named; consolidated. Axioms-clean.
>
> **Prior (2026-07-18, in-out barrier parity — closes #53):** corpus
> **342**, **310 full + 18 wrappers = 328/342 delivery-ready**, 14 reduced cores, 0 placeholders.
> `mf-barrier-inout-parity` (`Models/BlackScholes/BarrierParity`, closes #53): knock-in / knock-out
> **in-out parity** `V_in + V_out = V_vanilla` — the barrier-hit event `A` and its complement
> partition every path, so the discounted expected payoffs add to the vanilla price (pure
> linearity of expectation; no barrier density, in the register of `chooser_integral_decomp`).
> The proof lifts the pathwise payoff split `barrier_payoff_partition`
> (`𝟙_A·f + 𝟙_{Aᶜ}·f = f`, `Set.indicator_self_add_compl`) through `integral_indicator` +
> `integral_add_compl`. New def `discountedValue D Q g = D·E_Q[g]` — the present-value functional
> the pricing files had only ever written inline, now named so the three barrier values
> (`knockInValue` / `knockOutValue` / `vanillaValue`) are thin specialisations and parity reads as
> an identity about *values*. Axioms-clean. Provenance: the target the autoform pipeline repeatedly
> failed to draft (depth-gate, then a hallucinated `MathFinLib.zcbPrice`); authored by hand as the
> bottleneck-locating control.
>
> **Prior (2026-07-18, second refined autoform PR — loaded premium principles):** corpus
> **341**, **309 full + 18 wrappers = 327/341 delivery-ready**, 14 reduced cores, 0 placeholders.
> `mf-insurance-premium-principles` (`Insurance/ActuarialInsurance`, closes #85; the second
> autoform-pipeline PR — the generalization run's output, Leanstral-drafted and -proved,
> human-refined at review): the three classical **loaded premium principles** — expected-value
> `(1+θ)·μ`, variance `μ + α·σ²`, standard-deviation `μ + β·σ` — each with its own named
> nonnegative-loading bound (`expectedValuePremium_ge_mean` via `le_mul_of_one_le_left`,
> `variancePremium_ge_mean` / `stdDevPremium_ge_mean` via one-term `mul_nonneg` certificates), and
> the bundle `premium_ge_mean` assembled from them. The loadings sit on top of the net premium of
> `Insurance/Insurance.lean` (prose seam; the net-premium algebra there is Mathlib's `eq_div_iff`
> consumed directly, same certificate family as the swap par identity). Refinery diff vs the draft:
> signature-bound def arguments + docstrings (the `docBlame` red), the never-used coupling
> hypothesis `hσ_eq : σ = √σ²` dropped, the unused `Insurance` import dropped, per-principle lemmas
> extracted so the bundle is a `⟨…, …, …⟩` of certificates rather than three `nlinarith` calls.
>
> **Prior (2026-07-18, first refined autoform PR — the vanilla swap par identity):** corpus
> **340**, **308 full + 18 wrappers = 326/340 delivery-ready**, 14 reduced cores, 0 placeholders.
> `mf-fixedincome-swap` (`Models/Rates/InterestRateSwap`, closes #66; the first autoform-pipeline PR
> to land — Leanstral-drafted and -proved, human-refined at review): the **par identity**
> `payerSwapValue P₀ Pₙ K A = 0 ↔ K = parSwapRate P₀ Pₙ A`, proved abstractly for any nonzero
> annuity (`payerSwapValue_eq_zero_iff`, a two-rewrite `sub_eq_zero`/`eq_div_iff` certificate) and
> instantiated on the `zcbPrice` curve (`payerSwapValue_zcbPrice_eq_zero_iff`) where positivity is discharged
> by `zcbPrice_pos` + `annuity_pos` — assumed nowhere. New defs `annuity` (`A = δ·∑ P(0,Tᵢ)` — the
> numéraire slot `blackPayerSwaption` consumes), `payerSwapValue`, `parSwapRate`. The refinery diff
> vs the drafted statement: derivable positivity hypothesis dropped, member-witness binders replaced
> by `s.Nonempty`, flat-curve specialization demoted from theorem to corollary, snake_case def names
> and missing docstrings fixed (the classes the pipeline now gates itself).
>
> **Prior (2026-07-18, jump calculus — the Itô–Lévy integral CLM):** corpus **339**,
> **307 full + 18 wrappers = 325/339 delivery-ready**, 14 reduced cores, 0 placeholders. The
> **jump/Lévy axis** now carries the compensated-Poisson (Itô–Lévy) stochastic integral all the way
> to a continuous linear operator and its `L²` isometry on the closure of the marked simple
> integrands (`sc-levy-integral-clm-isometry`,
> `Probability/Jumps/PoissonCompensatedIntegralOperator`). The integral `H ↦ ∫ H dÑ` is built on marked
> simple integrands (`levySimpleModule`, a `Finsupp` submodule of adapted bounded space-time-box
> coefficients), shown an isometry there (`assembly_isometry`, summing the overlapping-box bilinear
> pairing `sc-levy-bilinear-pairing`: `𝔼[(φa·Ñ(boxa))(φb·Ñ(boxb))] = 𝔼[φa·φb]·ν̂(boxa∩boxb)`), then
> extended by continuity (`LinearMap.extendOfNorm`) to its whole `L²(dP⊗dν̂)` closure —
> `itoLevyIntegralL2 : levyClosure N →L[ℝ] L²(P)` with `‖itoLevyIntegralL2 H‖ = ‖H‖`. **Design win**:
> defining the target *as* `topologicalClosure(range emb)` makes the density hypothesis a soft
> `IsInducing.subtypeVal.dense_iff` fact — no from-scratch marked-predictable `σ`-algebra (the route
> the continuous Itô CLM needed a bespoke trimmed measure for). The simple-integrand rungs
> `sc-levy-isometry-compensated-simple` (the grid double sum
> `𝔼[(∑ⱼ∑ₗ φⱼₗ·Ñ((tⱼ,tⱼ₊₁]×Aₗ))²] = ∑ⱼ∑ₗ 𝔼[φⱼₗ²]·(tⱼ₊₁−tⱼ)·ν(Aₗ)`,
> `Probability/Jumps/PoissonCompensatedIntegralL2`) and `sc-levy-isometry-normform` (norm form
> `𝔼[(∫ H dÑ)²] = ‖H‖²_{L²(dP⊗dt⊗dν)}`) established the isometry at the simple level via the
> independent-scattering PRM field `indep_of_disjoint_region` (with the diagonal Poisson second
> moment `𝔼[Ñ(B)²]=ν̂(B)`, a Mathlib gap-fill via the pmf index-shift `(n+1)·c_r(n+1)=r·c_r(n)`); the
> integral CLM **closes their declared dense-extension follow-up**. **Honest scope**: all four
> `sc-levy-*` entries are axiom-clean `full`; PRM *existence* (LevyStochCalc's axiom #2 — Mathlib has
> no PRM substrate) remains a declared, deferred Summit.
>
> **Upstream update.** Christian Garry proves the compensated-Poisson process isometry in
> [LevyStochCalc v0.1.1](https://github.com/cgarryZA/LevyStochCalc/blob/v0.1.1/LevyStochCalc/Poisson/Compensated.lean#L207-L238).
> The package states its result for the càdlàg integral process. The MathFinLib CLM above uses
> the `L²` closure of the library's marked simple integrands.
>
> **Prior (2026-07-16, multi-asset matrix Riccati):** the two matrix-Riccati `full` entries
> `mf-mm-matrix-riccati` (part of the next since 2026-12-25) / `mf-mm-matrix-value` (`Markets/Microstructure/MatrixMarketMakingRiccati`, BEGV
> Proposition 2): the spectral-reduction closed form `a(t) = U·diag(riccatiCoeff(λᵢ))·Uᴴ` solving
> `a'(t) = a(t)·a(t) − Â·Â` and its market-making instantiation `A' = 2·A·D₊·A − (γ/2)·Σ`; the
> `B`/`C` coefficients, general-`d` value verification, and optimal-control substrate remain deferred.
>
> **Prior (2026-07-16, single-asset market-making Riccati):** corpus **333**,
> **301 full + 18 wrappers = 319/333 delivery-ready**, 14 reduced cores, 0 placeholders. Three new
> `full` entries open optimal **market making** (`Markets/Microstructure/MarketMakingRiccati`) — the single-asset
> (`d = 1`) closed-form approximation of Bergault–Evangelista–Guéant–Vieira (arXiv:1810.04383): the
> Riccati coefficient `mf-mm-riccati`, part of `mf-mm-matrix-value` since 2026-12-25 (`a(t) = Â·tanh(Â(T−t))` solves `a' = a² − Â²`; the `tanh`
> derivative is derived locally, Mathlib carrying none at this pin), the value-function verification
> `mf-mm-value-function` (the quadratic ansatz `θ̌ = −Aq² − Bq − C` solves the **approximate**
> quadratic-Hamiltonian Hamilton–Jacobi equation given the Riccati/linear ODE system — Prop. 1 at
> `d = 1`, the `B`/`C` coefficients certified by the `ring` closure), and the closed-form quotes
> `mf-mm-quotes` (constant half-spread + inventory-linear skew, instantiated at the Model-A
> `quoteConstA` and Model-B `quoteConstB` constants). **Honest scope** (mirroring `mf-almgren-chriss-EL`):
> we verify the closed-form solution of the *approximate* HJ equation only; the stochastic
> optimal-control substrate (existence of the true value function, the verification theorem linking
> `θ` to optimal quotes), the approximation-to-truth (numerical in the paper), the multi-asset
> matrix-Riccati case, and the `T → ∞` ergodic limit are out of scope / deferred follow-ups.
>
> **Prior (2026-07-12, continuous first-FTAP frame):** corpus **330**,
> **298 full + 18 wrappers = 316/330 delivery-ready**, 14 reduced cores, 0 placeholders. Four new
> `full` entries land the model-agnostic continuous-market EMM frame (`Pricing/ContinuousMarket`):
> the general forward FTAP `gir-continuous-emm-forward` (`isEMM_noArbitrageSimple` — an equivalent
> martingale measure precludes arbitrage against **simple** piecewise-constant predictable bounded
> strategies, proved directly via the bilinear conditional-expectation pull-out
> `condExp_bilin_of_stronglyMeasurable_left` with `innerSL ℝ` and a vanishing primitive
> `ae_zero_of_nonneg_of_integral_zero` **shared with the discrete FTAP**); its `F = ℝ` instance
> `gir-discounted-gbm-emm` (`discountedGBM_isEMM`, **Q = P**: the discounted GBM is already a
> full-horizon `P`-martingale, so `P` is its own EMM); the corollary `gir-discounted-gbm-no-arbitrage`;
> and the standalone foundational lemma `gir-martingale-reindex` (a `Q`-martingale sampled along a
> monotone schedule is a discrete `Q`-martingale). **Honest scope:** meaning-1 (simple strategies).
> The physical-measure Girsanov EMM `Q ≠ P` is intrinsically bounded-horizon (`Q = withDensity Z_T`
> is a martingale measure only on `[0,T]`), so a horizon-aware EMM is tracked as follow-up; general
> admissible strategies and NFLVR were deferred in that round. See [the continuous-path
> theorem](ftap.md#continuous-trading) for the later result and its scope.
>
> **Prior (2026-07-11, survival-model foundation):** corpus **326**,
> **294 full + 18 wrappers = 312/326 delivery-ready**, 14 reduced cores, 0 placeholders. Two new
> `full` entries open the life-contingencies foundation (issue #112): the survival-ratio keystone
> `mf-survival-ccdf-ratio` (`tpₓ = S_X(x+t)/S_X(x)` for `t ≥ 0` — the conditional-probability
> definition of `survive`, built on Mathlib's conditional measure `cond`, collapses to the ratio)
> and `mf-survival-ccdf-zero` (`S_X(0) = 1`), in `Insurance/SurvivalModel`. **Provenance:** the
> design and proofs are our own, in this library's Mathlib idiom; Yosuke Ito's Isabelle/HOL AFP
> entry *Actuarial Mathematics* (`Survival_Model`, BSD) was consulted as a source for the classical
> result set and is cited, with the author's kind permission. The disclosure is mechanical —
> `metadata.provenance.source == afp-actuarial-mathematics`, counted in `formalization.yaml`.
>
> **Prior (2026-07-11, finance-breadth sprint):** corpus **324**,
> **292 full + 18 wrappers = 310/324 delivery-ready**, 14 reduced cores, 0 placeholders. Five new
> `full` finance entries land and one `reduced_core` flips to `full`, so `mathematical_finance`
> is now **224/225 full**: (1) the **n-date geometric-Asian** option — driver law
> `mf-asian-geom-n-driver` (`(1/n)∑ B_{τᵢ} ~ N(0, (1/n²)∑∑min(τᵢ,τⱼ))`) and closed-form price
> `mf-asian-geom-n-price` (reduction to one effective BS driver), `Models/BlackScholes/AsianGeometricN`;
> (2) **binomial barrier/lookback** via the reflection principle — the counting identity
> `mf-barrier-reflection-count` and the running-maximum law `mf-barrier-maximal-distribution`
> (`#{max ≥ a} = 2·#{end > a} + #{end = a}`), consuming the previously-stranded
> `reflectionPrincipleEquivBelow`, `Models/Binomial/BarrierReflection`; (3) the **Girsanov-grounded quanto
> forward** `mf-quanto-forward-grounded` — the `−ρ σ_S σ_FX` drift adjustment *derived* from a
> joint-Gaussian FX model + change of measure rather than posited, `Models/BlackScholes/QuantoGrounding`;
> and (4) the **compound-Poisson aggregate-loss MGF** `mf-compound-poisson-mgf` (`reduced_core → full`),
> the n-claim iid-sum MGF composed with the Poisson pgf, `Probability/Jumps/CompoundPoissonMGF`. Honestly
> deferred: the fully general **2D Itô formula** `sc-thm-7.5.2` stays `reduced_core` — its
> continuous-time covariation form is a summit-scale build, not a breadth item.

> **Prior (2026-07-10, bounded-PREDICTABLE Girsanov — Rung 1):** corpus **319**,
> **286 full + 18 wrappers = 304/319 delivery-ready**, 15 reduced cores, 0 placeholders. New `full`
> entry `gir-thm-9.1.8-predictable` (`girsanov_predictable_qbm`,
> `Probability/Brownian/Girsanov/GirsanovPredictableTheta.Btheta_isBrownianOn_predictable_of_bdd`) **strengthens**
> the continuous-adapted `gir-thm-9.1.8` to a bounded **predictable** `θ` — the honest domain of the Itô
> `L²` integral, dropping the path-continuity assumption. `B^θ_u = B_u + driftContinuousMod θ̂ u` (the
> genuinely-`𝓕`-adapted modification of `∫₀ᵘθ ds`) starts at `0`, has `N(0,t−s)` increments, and has
> any two non-overlapping increments independent under
> `Q = μ.withDensity(exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds))`. **Still spine-free**, over a Route-B marshalled
> density approximation: `θ` is approximated in `L²` by clamped dense simple processes marshalled into
> single-partition `(s,c)` form (so `isExpQMartingale_BthetaSimple` applies per `n`); the stochastic
> integral, drift, AND quadratic variation each converge in `μ`-measure (via the drift-modification
> tower's `L²`-slice energy identity), fused through a common a.e.-subsequence (`exists_subseq_tendsto_ae₂`)
> into the same set-integral engine `tendsto_setIntegral_of_subseq_ae_of_sq_bound` plus a generic
> Fatou-`L²` limit (`memLp_two_of_subseq_ae_of_sq_bound`), with the partition-generic uniform L⁴/L²
> moment bounds of `GirsanovSimpleDoleansMoments`. Axioms-clean, `lake build` green (8860 jobs), gates +
> ledger fresh. Girsanov ladder: constant → simple-adapted → continuous-adapted → **predictable (Rung 1)**;
> only the strictly more general `L²`/progressive-`θ` under Novikov (unbounded, Rung 2) remains
> `reduced_core`, at `sc-thm-9.1.8`.
>
> **Prior (2026-07-09, continuous-adapted Girsanov closes `gir-thm-9.1.8`):** corpus **318**,
> **285 full + 18 wrappers = 303/318 delivery-ready**, 15 reduced cores, 0 placeholders. `gir-thm-9.1.8`
> flips `reduced_core → full`: `girsanov_adapted_continuous_qbm`
> (`Probability/Brownian/Girsanov/GirsanovAdaptedTheta.Btheta_isBrownianOn_adapted`) derives zero start, Gaussian
> `𝒩(0,t−s)` increments, and independence of any two non-overlapping increments under `Q` for a
> bounded (`|θ| ≤ C`), `𝓕`-adapted, path-continuous `θ`, under `Q = μ.withDensity(exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds))`
> with `B^θ_u = B_u + ∫₀ᵘθ ds`. **Spine-free:** rather than a continuous Doléans stochastic exponential
> proved to be a martingale (a Novikov crux), the simple-θ exponential-martingale identity
> `isExpQMartingale_BthetaSimple` (uniform-partition approximants `c⁽ⁿ⁾_i = θ(tᵢ)`) is passed to the
> limit — the stochastic exponent `Wⁿ = ∑θ(tᵢ)ΔBᵢ → ∫θ dB` in `L²`, the drift parts converge everywhere,
> and the **mixed-time** set-integral limit `∫_A exp(a·Yⁿ−½)·Zⁿ_T → ∫_A exp(a·Y−½)·Z_T` goes through the
> a.e.-subsequence engine `tendsto_setIntegral_of_subseq_ae_of_sq_bound` with a route-A L⁴/AM-GM uniform
> `L²` bound, then `isBrownianOn_of_expMartingale` reads off the three properties (no adapted-integrand
> Itô formula). Axioms-clean, `lake build` green, gates + ledger fresh. This is the culmination of the
> Girsanov Track-α arc (constant → simple → continuous adapted). **Only the strictly more general
> `L²`/progressive-`θ` under Novikov (unbounded) remains `reduced_core`, at `sc-thm-9.1.8`.**
>
> **Prior (2026-07-08, geometric-Asian lognormality + the Wiener-indicator identity):** corpus
> **318**, **284 full + 18 wrappers = 302/318 delivery-ready**, 16 reduced cores, 0 placeholders. One new
> `full` entry plus a reusable foundational brick, both axioms-clean (`lake build` green, gates + ledger
> fresh). `mf-asian-geom-driver-gaussian` (`Models/BlackScholes/AsianGeometric.asianGeom_driver_hasLaw`): the
> two-date geometric-Asian **log-driver** `(B_s + B_t)/2` — the Gaussian part of `log √(S_s·S_t)` under GBM —
> is Gaussian `N(0, (3s+t)/4)`, the variance the Brownian covariance sum `(s + 2·min(s,t) + t)/4`. This turns
> the geometric average into a priceable lognormal, complementing the AM-GM payoff bound
> `mf-asian-geom-price-le-arith`. The enabling brick is `Probability/Brownian/Wiener/WienerIntegralIndicator.wienerIntegralLp_stepIndicator`
> (`∫ 𝟙_{(s,t]} dB = B_t − B_s`, from `LinearMap.extendOfNorm_eq` on the single-basis coefficient), which lets
> a sum of Brownian values be read as a single Wiener integral of a deterministic step kernel — the same route
> the Vasicek bond price takes for the *integrated* rate; here the kernel is a sum of indicators. The law then
> comes from `wienerIntegralLp_hasLaw_gaussian`, its variance the kernel `L²`-norm evaluated on the Ω-side
> through `integral_mul_eval` (`∫ B_u·B_v = min(u,v)`) and zero start `B_0 = 0` a.s. Honest scope: two dates
> (matching the AM-GM entry); the n-date extension is the Finset covariance sum `(1/n²)∑∑min(tᵢ,tⱼ)`, unblocked
> by the same crux. This closes the geometric-Asian item flagged open by the 2026-07-07 note below.
>
> **Live status (2026-07-07, finance breadth — the Vasicek affine bond price + the T-forward measure):**
> corpus **317**, **283 full + 18 wrappers = 301/317 delivery-ready**, 16 reduced cores, 0 placeholders.
> Two new `full` fixed-income entries, both consuming machinery already load-bearing (no new frontier;
> `lake build` 8852 green, all 19 gates + ledger 317 fresh, both axioms-clean).
> (1) `mf-vasicek-bond-price` (`Models/Rates/VasicekBondPrice.vasicekBondPrice_affine`): the Vasicek
> zero-coupon bond price `P(0,T) = 𝔼[exp(−∫₀ᵀ r_s ds)]` as the Gaussian Laplace transform of the integrated
> short rate, collapsing to the **affine term structure** `P(0,T) = A(T)·exp(−B(T)·r₀)`, `B(T) = (1−e^{−κT})/κ`.
> The integrated rate `∫₀ᵀ r_s ds = M(T) + σ∫₀ᵀ g dB` is carried in its Wiener representation (integrated OU
> kernel `g(u) = (1−e^{−κ(T−u)})/κ`; the deterministic time-order swap is the modelling bridge, cited — parity
> with the OU-solution model of `mf-vasicek-sde-terminal-gaussian`), its Gaussian law `N(M, σ²V)` from
> `wienerIntegralLp_hasLaw_gaussian` + the FTC variance integral `∫₀ᵀ g² = V(T)`, and the price factors
> `exp(−M)·𝔼[exp(−σ∫g dB)] = exp(−M + σ²V/2)` by the centred Gaussian MGF `integral_exp_mul_gaussianReal_zero`
> at `−σ`. Second deterministic-integrand-Wiener consumer in FixedIncome. (2) `mf-forward-measure-spot`
> (`Models/Rates/ForwardMeasure.forwardMeasure_bs_expected_terminal`): the **T-forward measure** `Q^T`
> (zero-coupon bond as numéraire) with `𝔼^{Q^T}[S_T] = S_0·e^{rT} = S_0/P(0,T) = F(0,T)` — the forward price —
> as a `changeOfNumeraire` instance (bond slots `N_T = P(T,T) = 1`, `N_0 = P(0,T) = e^{−rT}`), the natural next
> numéraire instance after the stock and `S²`-numéraires. Honest scope: under the constant-rate ZCB the density
> `dQ^T/dQ = 1` so `Q^T = Q` coincides with the risk-neutral measure; the construction carries verbatim to a
> stochastic short rate. CVaR's Rockafellar–Uryasev variational theorem + the coherence quartet were found
> **already complete** (`RockafellarUryasev`, `CoherentAxioms`); the geometric-Asian *closed-form price*
> (only the AM-GM inequality bound exists) remains a genuine open item (needs the BM joint-Gaussian covariance).
>
> **Prior (2026-07-03, SDE existence made pathwise — the E-fixed point as a sample-path process,
> #19 → existence bridge):** corpus **312** (unchanged — a Foundations-level formalization advance, not a
> new benchmark entry). The strong solution, previously banked only as the abstract `L²`-fixed point
> `picardSolution ∈ E`, is now realized as a genuine **pathwise** process:
> `Probability/Brownian/SDE/SDEPathwise.sde_pathwise_decomposition` slices the fixed-point equation `X = Φ(X)` (which
> holds in `E`) into the sample-path identity
> `X_t(ω) = η(ω) + driftContinuousMod(b∘X)_t(ω) + itoContinuousMod(σ∘X)_t(ω)` for a.e. `(t, ω)`. The
> enabling crux is `Probability/Brownian/Ito/DriftProcessModification.driftProcessAssembled_coeFn`: the abstract
> `extendOfNorm` drift operator's `coeFn` equals the honest pointwise-`limUnder` process
> `driftContinuousMod` a.e. It is proved (not, as on the Itô side, true by construction) via two
> convergences of `driftSimpleProcessLp Vₙ` — CLM-continuity to the operator and a.e. to the pathwise limit
> (`driftContinuousMod_tendsto`, a **direct Chebyshev** maximal bound — no martingale — plus
> Borel–Cantelli, the drift analog of `itoContinuousMod_tendsto`) — unique in measure on the finite trim
> space, the a.e. convergence lifted from per-slice to the trim measure through the predictable-measurable
> convergence set. All axiom-clean (`[propext, Classical.choice, Quot.sound]`, pinned in `AxiomAudit`).
> **The drift term is now the honest single Lebesgue integral** (#33, this session):
> `DriftProcessModification.driftContinuousMod_eq_setIntegral` proves `driftContinuousMod g t ω =
> ∫₀ᵗ ⇑g(s,ω) ds` a.e. for every `t ≤ T` — the elementary drifts `∫₀ᵗ Vₙ ds` converge to
> `driftContinuousMod`, and the ω-slice energies `Dₙ(ω) = ∫₀ᵀ(⇑Vₙ − ⇑g)² ds` decay in `L¹(μ)`
> (`= ‖simpleAssemblyHorizon Vₙ − g‖²`), so a subsequence has `Dₙₖ(ω) → 0` a.e., whence the interval
> Cauchy–Schwarz `|∫₀ᵗ(⇑Vₙₖ − ⇑g)| ≤ √(T·Dₙₖ(ω)) → 0` matches the two limits.
> `SDEPathwise.sde_pathwise_drift_eq_setIntegral` specializes it to `b∘X`, so the strong solution's drift
> term is the recognizable SDE integral `∫₀ᵗ b(X_s(ω)) ds`, not merely an abstract limit. All axiom-clean.
> `sc-thm-8.2.5`'s existence half stays the conditional-`c < 1` `E` result; this bridge makes that
> solution's sample paths — and now its drift integral — explicit.
>
> **Prior (2026-07-03, SDE strong-solution uniqueness — the L²-energy Grönwall keystone, #19):**
> corpus **312**, **278 full + 18 wrappers = 296/312 delivery-ready**, 16 reduced cores, 0 placeholders.
> **The uniqueness half of Theorem 8.2.5 is now a genuinely _derived_ theorem, not an assumed field.**
> `Probability/Brownian/SDE/SDEUniqueness.IsL2SolutionPair.uniqueness` (entry `sc-thm-8.2.5`, flipped
> **`reduced_core` → `full`**) proves two `L²` strong solutions of `dX = μ(X)dt + σ(X)dB` sharing the
> driver agree a.s. at every time, via the classical `L²`-energy argument: `E t = 𝔼[(Xₜ−Yₜ)²]` satisfies
> `E t ≤ (2·Cdrift·t + 2·Cdiff)·∫₀ᵗ E`, and `gronwall_zero_of_le_const_mul_integral` (a reusable integral
> Grönwall, built from Mathlib's differential form via the FTC primitive `G t = ∫₀ᵗ E`) forces `E ≡ 0`.
> The **drift** energy bound is _derived_ from Lipschitz `μ` (`drift_energy_le`: Cauchy–Schwarz in time +
> Tonelli), the **diffusion** from the Itô isometry. **Honest scope:** (i) this is the _uniqueness_ half —
> existence stays the separately-banked conditional-`L²` Picard result (`sde-picard-existence-uniqueness`);
> (ii) the diffusion enters through an operator `Iσ` whose _sole_ assumed property is the Itô isometry
> energy bound (the `isometry` field of `IsL2SolutionPair`) — a genuine, proven property of the Itô
> integral (`itoProcessCLM_norm_sq`), not the conclusion in disguise; (iii) a non-vacuity guard (the zero
> solution) certifies the `IsL2SolutionPair` field set is satisfiable. This **replaces** the prior
> `reduced_core` encoding, whose `uniqueness` was an assumed structural field read off by projection.
>
> **Prior (2026-07-03, the change of numéraire — the IV↔I seam):** corpus
> **312**, **277 full + 18 wrappers = 295/312 delivery-ready**, 17 reduced cores, 0 placeholders.
> **The library now has a general change-of-numéraire theorem plus both of its seam directions.**
> (1) `Pricing/Numeraire.changeOfNumeraire` (entry `mf-change-of-numeraire`, **`full`**) proves price
> is numéraire-invariant: with `Q^N = Q.withDensity((N_T·B₀)/(N₀·B_T))`, every terminal claim `X`
> satisfies `N₀·𝔼^{Q^N}[X/N_T] = B₀·𝔼^Q[X/B_T]` — a pure measure-transport identity plus cancellation
> of `N_T`, needing **no integrability hypothesis**. The backbone is **consumed**, not orphaned:
> `ExchangeOption.exchangeOption_numeraire_price` (entry
> `mf-exchange-numeraire`, **`full`**) exhibits Margrabe's `S²`-numéraire valuation as the instance
> `X =` exchange payoff, `N = S²`. (2) `Choice/Performance/KellyNumeraire.kellyNumeraire_isRiskNeutral` (entry
> `mf-kelly-numeraire-emm`, **`full`**) delivers the martingale half of the *numéraire-portfolio ⟹ EMM*
> direction: deflated by the growth-optimal (Kelly) wealth, the physical weights give the bet zero
> expected return (`q₊·b + q₋·(−1) = 0`). The closed forms `q₊ = 1/(b+1)`, `q₋ = b/(b+1)`, their
> `p`-independence (the Kelly first-order condition) and their summing to `1` are not in the entry's
> statement, so `q` is not shown to be a probability measure. **Honest
> scope:** the portfolio⟹EMM direction is the **discrete, two-outcome** market — the elementary shadow of
> the **continuous** Long/Platen benchmark theorem (deflated prices are `P`-martingales, EMM density
> `∝ 1/N*`), which still needs a state-price-density / market model absent from the Itô tower. Garman's
> normal form is post-integration closed-form algebra (no measure), so it is not a `numeraireMeasure`
> instance and none was fabricated.
>
> **Prior (2026-07-02, SDE existence — the Picard fixed point, #44):** corpus
> **309**, **274 full + 18 wrappers = 292/309 delivery-ready**, 17 reduced cores, 0 placeholders.
> **The strong solution of `dX = b(X)dt + σ(X)dB` is now constructed as a Picard fixed point.**
> `Probability/Brownian/SDE/SDEExistence.picardMap_exists_unique_fixedPoint` (entry `sde-picard-existence-uniqueness`,
> **`full`**) builds the Picard iterate `Φ(X) = η + ∫₀ᵗ b(X)ds + ∫₀ᵗ σ(X)dB` as a self-map of the
> predictable `L²` space `E = Lp 2 (trimMeasure T)` — its diffusion term the *actual* Itô integral
> assembled in the tower — proves the a priori contraction estimate `‖Φ X − Φ Y‖ ≤ (T·L_b + √T·L_σ)‖X − Y‖`
> (drift operator norm `T` × Cauchy–Schwarz, Itô operator norm `√T` × the isometry), and obtains existence
> **and** uniqueness of the fixed point via Banach's theorem. **Honest scope:** the `L²`/`E` formulation,
> conditional on the small-horizon contraction constant `< 1`. The abstract-operator benchmark
> `sc-thm-8.2.5` (ℝ-time, `intervalIntegral` drift, opaque `Iσ`) stays **`reduced_core`** pending the
> `ℝ≥0`↔`ℝ`-time translation + a Bielecki all-`T` extension.
>
> **Prior (2026-06-30, Phase 2 — Girsanov: the EMM as an explicit change of measure):** corpus
> **308**, **273 full + 18 wrappers = 291/308 delivery-ready**, 17 reduced cores, 0 placeholders.
> **The Black–Scholes risk-neutral measure is now constructed as a Girsanov density change**, not taken
> as given. `Pricing/Girsanov.bs_discounted_isQMartingale` (entry `gir-bs-emm-girsanov`, **`full`**)
> tilts the physical measure by `Q = withDensity(exp(−θX_T − ½θ²T))` (constant market price of risk
> `θ = (μ−r)/σ`) and proves the discounted stock is a `Q`-martingale on `[0,T]` — retiring the Wald
> shortcut of `discountedGBM_isMartingale`, which took `Q = P` from the start. It stands on a reusable
> **Bayes change-of-measure engine** `Probability/Martingales/ChangeOfMeasure.martingale_min_withDensity_of_ae_martingale` (entry
> `gir-change-of-measure-engine`, **`full`**): if `Z` and `Z·D` are both `P`-martingales then `D` is a
> `Q`-martingale on `[0,T]` — no stochastic calculus, only conditional expectations (a Bayes pull-out and
> a martingale set-integral). The one new estimate is the mixed-time integrability of `D_u·Z_T`, via
> AM–GM (`exp(σX_u)exp(−θX_T) ≤ exp(2σX_u)+exp(−2θX_T)`, each Gaussian-MGF-integrable). This partially
> wires the architecture doc's Girsanov seam (I↔II, the martingale side; see `mathematical-architecture.md`).
> **The distributional side, for constant `θ` (2026-07-05):**
> `Probability/Brownian/Girsanov/GirsanovConstantTheta.Btheta_isBrownianOn` proves the drift-corrected
> `B^θ_t = X_t + θ t` has zero start, Gaussian increments
> `B^θ_t − B^θ_s ~ N(0, t−s)`, **and** independence of any two non-overlapping increments (corpus
> `gir-const-theta-qbm`, `full`; the marginal law is `gir-const-theta-marginal`, `full`). All three
> properties are now read off in **one** application of the process-agnostic exponential
> characterization `Probability/Brownian/ExpMartingaleQBrownian.isBrownianOn_of_expMartingale` (2026-07-06):
> the const-θ exponential martingale `exp(a·B^θ − ½a²·)` (`expBtheta_isQMartingale`, from the Bayes
> engine + two Wald exponentials) is packaged as `IsExpQMartingale`, and the characterization derives
> the marginal law, the increment law, and independence — the same reusable module now scheduled to
> power the simple-/continuous-θ cases (Route α). The increment *independence*, previously flagged as
> a Mathlib gap ("conditional-MGF ⟹ independence" is absent — only the reverse `condExp_indep_eq`
> exists), is reached WITHOUT that lemma: via Mathlib's `indepFun_iff_charFun_prod`, the joint
> characteristic function at `w = (w₁, w₂)` is the charFun-at-`1` of the Gaussian law of the linear
> combination `w₁·I₁ + w₂·I₂` (from the joint-MGF factorisation — a
> `condExp_mul_of_stronglyMeasurable_left` pull-out), so it factors into the two marginal Gaussian
> characteristic functions (`charFun_gaussianReal`) — no adapted-integrand Itô formula.
>
> **Simple (piecewise-constant) adapted θ — now `full` (2026-07-06):** `gir-simple-adapted`
> (`Probability/Brownian/Girsanov/GirsanovSimpleTheta.Btheta_simple_isBrownianOn`) proves `B^θ_t = X_t + ∑_i c_i
> (s_{i+1}∧t − s_i∧t)` has the same three properties under `Q = P.withDensity(E^{−c}_T)` for bounded
> `𝓕_{s i}`-measurable multipliers — the general bounded-**adapted**-θ Girsanov for the simple case,
> strictly beyond constant θ, via one application of `isBrownianOn_of_expMartingale` (no charFun
> chain re-derived). The two simple-θ-specific ingredients: the spine `simple_spine_ae`
> (`E^{−c}·exp(a·B^θ − ½a²·) =ᵐ E^{a−c}`) and the mixed-time integrability
> `integrable_expBthetaSimple_mul_density` (an `L²` Hölder: `Z_T² = E^{−2c}_T·exp(∑ c_i²Δτ_i)` with
> `∑ c_i²Δτ_i ≤ K²T`).
>
> **Continuous adapted θ — now `full` (2026-07-09):** `gir-thm-9.1.8`
> (`Probability/Brownian/Girsanov/GirsanovAdaptedTheta.Btheta_isBrownianOn_adapted`) closes the bounded adapted
> **continuous** case by exactly the `L²`-approximation route anticipated here: the simple-θ identity
> `isExpQMartingale_BthetaSimple` (on the uniform-partition approximants `c⁽ⁿ⁾_i = θ(tᵢ)`) passed to the
> limit through the a.e.-subsequence set-integral engine `tendsto_setIntegral_of_subseq_ae_of_sq_bound`
> (route-A L⁴/AM-GM uniform `L²` bound on the mixed-time product `exp(a·Yⁿ−½)·Zⁿ_T`), then one
> application of `isBrownianOn_of_expMartingale` — no adapted-integrand Itô formula, no continuous
> stochastic-exponential-is-a-martingale (Novikov) crux. **Open (still `reduced_core`):** only the
> strictly more general `L²`/**progressive**-`θ` under Novikov (unbounded, merely progressively
> measurable), at `sc-thm-9.1.8`.

> **Prior round (2026-06-29, Phase 1 — the convex-duality unification: pricing = risk):** corpus
> **306**, **271 full + 18 wrappers = 289/306 delivery-ready**, 17 reduced cores, 0 placeholders.
> **The FTAP (pricing) and the coherent-risk representation (risk) are now proved to be the same
> Hahn–Banach theorem.** A shared cone-separation root lives in `Pricing/Duality/ConvexDuality.lean` — the
> cone↔simplex separation `exists_pos_separating_of_cone_disjoint_simplex` + the point↔cone companion
> `exists_separating_of_not_mem_cone`, sharing two atoms (`functional_eq_sum_single`,
> `functional_nonneg_on_cone`). Four new `full` corpus entries stand on it: `mf-convex-duality-root`
> (the root); the FTAP kernel `exists_pos_dual_of_disjoint_stdSimplex` **re-derived in place** from it
> (signature byte-identical → no consumer churn); `mf-coherent-risk-representation`
> (`Risk/AcceptanceSet.coherentRisk_isLUB`, the finite-state ADEH representation stated as an
> `IsLUB`, acceptance-set closedness *derived* from the four axioms, not assumed; since #364 stated
> for the library's one coherence structure `IsCoherentRiskMeasure`, in the loss convention);
> `mf-worstcase-risk-representation` (`Risk/WorstCaseRisk.worstCase_isLUB`, a concrete instance
> — worst-case loss = sup over the whole probability simplex); and `mf-superhedging-emm-bound`
> (`Pricing/SuperhedgingDuality.emm_le_superReplication`, every equivalent martingale measure
> prices a claim ≤ its super-replication cost). This realizes the architecture doc's #1 seam (I↔IV;
> see `mathematical-architecture.md`). At that pin, strong duality and the Gaussian CVaR
> robust form were open. See `Risk/Superhedging` and [the continuous-path theorem](ftap.md)
> for the later superhedging results.

> **Prior round (2026-06-29, Summit C in Degenne's `IsLocalMartingale` typeclass — the wrapper
> completed):** corpus **302**, **267 full + 18 wrappers = 285/302 delivery-ready**, 17 reduced
> cores, 0 placeholders. **The unrestricted-`C³` residual `M` is now a genuine `IsLocalMartingale`**
> (`Probability/Brownian/Ito/ItoFormulaUnrestrictedLocMart.lean`, entry
> `sc-ito-formula-unrestricted-islocalmartingale`, **`full`**): the one ingredient beyond the
> explicit form — adaptedness of `M` (`residual_stronglyMeasurable`), i.e. of the drift primitive
> `D_t = ∫₀ᵗ drift` (`driftPrimitive_stronglyMeasurable`, time-clamp + Carathéodory +
> `StronglyMeasurable.integral_prod_right`) — discharged; then
> `StronglyAdapted.stoppedProcess_indicator` + the all-time agreement assemble
> `Locally (Martingale ∧ cadlag)` with the exit-time localizer `σ_N`.
> **Itô's formula now holds for a general `C³` `f` with NO growth/boundedness hypothesis**
> (`Foundations/ItoFormulaUnrestricted.lean`, entry `sc-ito-formula-unrestricted-local`, **`full`**):
> the residual `M_t = f(t,B_t) − f(0,B_0) − ∫₀ᵗ(f_t+½f_xx)ds` is a continuous local martingale in
> **explicit form** — a localizing sequence `σ_N = min(τ_N, N) ↑ ⊤` (exit times capped in time) plus
> per-`N` continuous true martingales agreeing with `M` on `{t ≤ σ_N}`. The engine is the double
> cutoff `f(φₙ·,φₙ·)` (time *and* space), whose globally-bounded derivatives let
> `ito_formula_td_process` apply; the all-time agreement is `indistinguishable_on_stochInterval`. The
> Degenne-`IsLocalMartingale`-typeclass packaging remains as drift-integral-adaptedness plumbing.
> **The time-dependent Itô formula now holds as a process identity for every `t ≤ T`
> simultaneously** (`Probability/Brownian/Ito/ItoFormulaProcess.lean`, entry `sc-ito-formula-td-process`,
> **`full`**): `f(t,B_t) − f(0,B_0) =ᵐ (itoProcessL2Inf t F) + ∫₀ᵗ (f_t + ½f_xx)(s,B_s) ds`, the
> stochastic term the genuine Itô-integral **process** `(f_x(·,B) ● B)_t` — a continuous `L²`
> martingale admitting an everywhere-continuous **local-martingale** modification on the
> null-augmented Brownian filtration. So the compensated process `f(t,B_t)−f(0,B_0)−∫₀ᵗ drift` is
> (a modification of) a continuous local martingale: *Itô's lemma as a semimartingale
> decomposition*. This makes the `[0,∞)` continuous-local-martingale tower load-bearing as an
> Itô-**formula** consumer for the first time, and is the prerequisite for the unrestricted-`C²`
> (stopping-time localization) Itô formula. The construction is entirely inside the Itô tower —
> **no Markov property, no PDE**: the terminal formula's witness is now canonical
> (`ito_formula_td_L2_bddDeriv` exposes `gfx =ᵐ [f_x(·,B)]`), zero-extended to a `[0,∞)`
> integrand `F` (`exists_fullHorizon_extension`) and matched to each horizon via the existing
> consistency `itoProcessL2Inf_eq_itoProcessCLM`. Earlier (corpus 298): **the Itô
> formula decomposes `f(X)` for a general `C³` exp-growth `f` against a constant-coefficient Itô
> process** `X_t = X₀ + b·t + σ B_t` (`Probability/Brownian/Ito/ItoFormulaItoProcess.lean`,
> `sc-ito-formula-ito-process`, **`full`**),
> `f(X_T) − f(X₀) =ᵐ itoIntegralCLM gfx + ∫₀ᵀ (f'(X)·b + ½f''(X)·σ²) ds`, `gfx =ᵐ [σ·f'(X_·)]`. Earlier:
> **Geometric Brownian motion is decomposed by the genuine continuous
> Itô integral** (`Probability/Brownian/Ito/ItoFormulaGBM.lean`, entries `sc-ito-formula-gbm` and
> `sc-discounted-gbm-ito`, both **`full`**) — the **first pricing-ward consumer of the analytic
> Itô tower**, which until now had *none* (GBM/BS pricing ran via separate algebraic towers and
> the Wald exponential). `ito_formula_gbm` gives `Ŝ(T) − Ŝ(0) =ᵐ itoIntegralCLM gfx + ∫₀ᵀ m·Ŝ ds` with `gfx =ᵐ [σ·Ŝ(·)]`
> for the GBM value `Ŝ(t)=S₀ exp((m−σ²/2)t+σ B_t)`, the stochastic term the *real* Itô integral.
> The route is the classic one — **localization in time**: the GBM value is `t`-exponential (fails
> the localized formula's `t`-uniform growth), so the localized formula is applied to the
> time-localized exponent `S₀ exp((m−σ²/2)·φₙ(t)+σx)` (`φₙ` = smooth cutoff, `n=⌈T⌉₊`), the
> identity on `[0,T]` yet globally bounded; there `φₙ=id`, `φₙ'=1`, so the localization drift
> `(m−σ²/2)·Ŝ` and the Itô correction `½σ²·Ŝ` collapse to `m·Ŝ`. Setting `m=0`
> (`discountedGBM_eq_itoIntegral`) makes the drift vanish — the Itô-integral content of the
> discounted-GBM martingale (`discountedGBM_isMartingale`, there via the Wald exponential).
> Axioms-clean `[propext, Classical.choice, Quot.sound]`. Earlier:
> **The time-dependent Itô formula reaches at-most-exponential growth**
> (`Probability/Brownian/Ito/ItoFormulaLocalized.lean`, entry `sc-ito-formula-localized`, **`full`**):
> `ito_formula_td_localized` lifts the bounded-derivative `ito_formula_td_L2_bddDeriv` to `f`
> with `|f_• t x| ≤ C·exp(λ|x|)`, so it reaches the Black–Scholes/GBM value function
> `f(t,x)=S₀ exp((r−σ²/2)t+σx)` — the named out-of-scope gap of 7.1.1/7.1.2. An L²-cutoff
> localization *consumes* the bounded engine: smooth truncation `φₙ` (a `ContDiffBump`
> antiderivative), the cutoff `fₙ=f(t,φₙ(x))` through `cutoff_bddDeriv`, then `n→∞` — boundary
> and drift converge in `L²(μ)` (Brownian marginals have every exponential moment,
> `BrownianExpMoment`; the drift dominator is the new base stone `pathIntegral_expGrowth_memLp`),
> so `aₙ=itoIntegralCLM gfxₙ` is Cauchy, the Itô **isometry** transfers Cauchy-ness to the
> integrands, completeness gives the witness, CLM **continuity** identifies the limit, and an
> a.e.-identification pass names it (`gfx =ᵐ [f_x(·,B_·)]`).
> Axioms-clean `[propext, Classical.choice, Quot.sound]`. Earlier:
> **The unbounded-horizon Itô integral is a continuous local martingale on
> the whole half-line `ℝ≥0`** (`Probability/Brownian/Ito/Filtered/ItoHalfLine.lean`,
> entry `sc-ito-infinite-local-martingale`, **`full`**): an everywhere-continuous
> representative modifying the process at *every* `t`. The per-horizon `[0,T=n]` continuous
> local martingales are **glued** — horizon consistency (`itoProcessL2Inf_eq_itoProcessCLM`,
> resting on a hand-built `[0,T]` clamp of Degenne's `SimpleProcess`) makes each a
> modification of the *same* unbounded-horizon process and
> `indistinguishable_of_modification_on` agrees them on overlaps — into one path continuous
> on all of `ℝ≥0`; with **no horizon clamp**, the martingale property is the *global*
> `itoProcessL2Inf_isMartingale` through `condExp_sup_nulls`. This crowns the
> pathwise-regularity layer (2026-06-26): the
> L²-valued process `(φ●B)_t` has a **continuous modification on `[0,T]`**
> (`Probability/Brownian/Ito/Filtered/ContinuousModification.lean`, entry
> `sc-ito-general-continuous-modification`, **`full`**) — the first sample-path result for the
> *general* integrand, via Degenne's continuous-time Doob maximal inequality + Borel–Cantelli
> on a fast subsequence — upgraded to a genuine **continuous local martingale**
> (`Probability/Brownian/Ito/Filtered/ItoHalfLine.lean`, entry
> `sc-ito-general-local-martingale`, **`full`**): the everywhere-continuous representative,
> adapted to the **null-augmented** Brownian filtration `𝓕ᴮ ⊔ 𝓝`, meets Degenne's
> `IsLocalMartingale` interface. The measure-theoretic core is `condExp_sup_nulls`
> (cond-expectation invariance under the null augmentation, its σ-algebra crux consuming
> Mathlib's `eventuallyMeasurableSpace`); both are axioms-clean and non-redundant with
> Degenne's sorry-backed general càdlàg modification. Earlier this day: the **d-asset**
> one-period FTAP `ftap_one_period_vector`
> (`Pricing/FTAP/FTAPOnePeriodVector.lean`, entry `mf-ftap-one-period-vector`, **`full`**)
> is the unrestricted Föllmer–Schied §1.2 for a discounted excess return valued in any
> **finite-dimensional** inner-product space `F` (the `ℝᵈ` market is `F = EuclideanSpace ℝ
> (Fin d)`) — **no non-redundancy hypothesis**. The explicit **Esscher / minimal-divergence**
> EMM minimises the convex softplus potential `θ ↦ ∫ log(1 + exp⟪θ,Y⟫)`; it is constant
> along the **gains kernel** `N = {θ : ⟪θ,Y⟫ = 0 a.e.}` and coercive on `Nᗮ`, so a
> minimiser on `Nᗮ` is automatically global (redundant directions are absorbed, dropping
> the earlier non-redundancy assumption), and its first-order condition (differentiation
> under the integral) hands back the strictly-positive bounded density `σ⟪θ₀,Y⟫`. No
> Hahn–Banach, no L⁰-closedness, no measurable selection — those remain only for the
> general-Ω **multi-period** DMW. General-Ω one-period **Fundamental Theorem of Asset Pricing**
> (Föllmer–Schied §1.2 / one-period Dalang–Morton–Willinger): `ftap_one_period`
> — for a scalar `L⁰` excess return on an **arbitrary** probability space, no
> arbitrage ⟺ ∃ equivalent martingale measure `Q ~ P` with `Y` integrable and
> `E_Q[Y] = 0` (`Pricing/FTAP/FTAPOnePeriod.lean`, entry
> `mf-ftap-one-period-general`), as the `F = ℝ` corollary of the d-asset theorem
> `ftap_one_period_vector` (bounded-density reduction to `L¹`, logistic tilt) —
> no Hahn–Banach, no Kreps–Yan. This is the genuine measure-theoretic step beyond
> the finite-Ω **Harrison–Pliska** `ftap_discrete` (no arbitrage ⟺ ∃ EMM,
> multi-period, finite Ω, scalar discounted asset; `Pricing/FTAP/FTAPDiscrete.lean`,
> entry `mf-ftap-discrete-complete`), itself backward via a global geometric
> Hahn–Banach separation of the attainable-gains subspace from the standard simplex
> (the reusable kernel `Pricing/Duality/ConvexSeparation.lean`) and forward via
> martingale-transform telescoping; plus the single-period multi-state biconditional
> `hasEMM_multi_iff_not_hasArbitrage` (entry `mf-ftap-single-period-complete`).
> Open follow-on: the general-Ω **multi-period** DMW (L⁰-closedness + measurable
> selection, absent from the pin) — the d-asset one-period case is now closed in full
> (`ftap_one_period_vector`, redundant assets included).
> Since B3: **D1** (the **bilinear Itô isometry** — the `[0,T]` Itô CLM bundled as
> a `LinearIsometry`, so it preserves the L²-inner product by polarization:
> `𝔼[(∫φ dB)(∫ψ dB)] = ⟪φ, ψ⟫`, the diagonal recovering the isometry;
> `Probability/Brownian/Ito/ItoIntegralCovariation.lean`, entry
> `sc-ito-covariation-bilinear-isometry`). Earlier on the Itô tower: **B2**
> (unbounded-horizon `[0,∞)` σ-finite Itô integral CLM
> `itoIntegralL2`, `Probability/Brownian/Ito/ItoIntegralL2Dense.lean`, entry
> `sc-ito-infinite-horizon-isometry`) and **B3** (the elementary Itô integral as
> a continuous **local martingale** — pathwise continuity + Degenne's
> `Martingale.IsLocalMartingale`, `Probability/Brownian/Ito/Filtered/SimpleProcessLocalMartingale.lean`,
> entry `sc-ito-simple-process-local-martingale`). The figures further below are
> the historical 2026-05-20 audit record, kept as provenance.
>
> **Summit B / B1b round (2026-06-12).** The **general-integrand** Itô integral
> `(φ●B)_t = ∫₀ᵗ φ dB` for a general predictable `φ ∈ L2Predictable[0,T]`, as a
> continuous L² martingale on `[0,T]` (`Probability/Brownian/Ito/Filtered/ItoIntegralProcess.lean`).
> It extends B1a (simple integrands) by density along the *same* `simpleAssemblyHorizon`
> embedding that builds the terminal CLM `itoIntegralCLM`, so the bridge to B1a
> is definitional (`extendOfNorm_eq`). The key identity
> `(φ●B)_t = E[∫₀ᵀ φ dB | 𝓕_t]` (the `condExpL2` projection of the terminal
> integral) yields the L² martingale property (condExp tower), a.e.-adaptedness,
> the Itô contraction `‖(φ●B)_t‖ ≤ ‖φ‖`, the terminal isometry `‖(φ●B)_T‖ = ‖φ‖`,
> and L²-continuity (uniform approximation via the t-free contraction). 3 new
> `full` entries: `sc-ito-general-martingale` / `-terminal-isometry` /
> `-l2-continuity`. **Honest scope:** finite-horizon `[0,T]`, L² sense.
>
> **Isometry round (2026-06-12).** The explicit per-t isometry
> `E[(φ●B)_t²] = ∫₀ᵗ E[φ²] ds` — deferred at B1b — is now **proved**
> (`itoProcessCLM_norm_sq`, `Probability/Brownian/Ito/Filtered/ProcessIsometry.lean`, entry
> `sc-ito-general-time-isometry`): the band-restricted simple-process isometry
> (B1a's per-endpoint-`∧t`-truncated rectangle double sum = the joint-overlap-`∩(0,t]`
> double sum, equal by a pure-ℝ interval-length identity) transfers to all predictable
> `φ` by `DenseRange.equalizer` — both `‖(φ●B)_t‖²` and `∫_{(0,t]}φ²` (`= ‖truncCLM φ‖²`,
> the band-truncation CLM) are continuous and agree on the dense simple processes. The
> generic `lp_two_norm_sq` was de-privatised in `ItoIntegralL2` and reused (no
> duplication). Net: corpus 280 → **281**, 245 → **246 full**; lake build 8724 jobs
> green, axioms-clean. (B2 — the infinite-horizon `[0,∞)` σ-finite extension —
landed 2026-06-13: `itoIntegralL2` / `itoIntegralL2_norm` in
`Probability/Brownian/Ito/ItoIntegralL2Dense.lean`, corpus entry `sc-ito-infinite-horizon-isometry`.)

### Correlation monotonicity of the LHP stop-loss, the base tranche and two tranche regimes (2026-12-23)

One new entry, `mf-lhp-correlation-monotonicity`, with `formalization_status: full`. It gives
uniqueness, not existence, of the implied correlation for stop-losses, base tranches and the two
tranche regimes below. With standard normal factor `F`, default probability
`π ∈ (0, 1)` and detachment `K ∈ (0, 1)`, the LHP stop-loss expectation `∫ f, (p(F) − K)⁺` is
strictly increasing in the asset correlation `ρ` on `(0, 1)`
(`MathFinLib.strictMonoOn_integral_posPart_oneFactorPD_sub`, hence injective,
`MathFinLib.injOn_integral_posPart_oneFactorPD`); the base tranche `[0, K]` expected loss is
strictly decreasing (`MathFinLib.strictAntiOn_integral_tranchePayoff_base`); and a tranche
`[a, d]`, `0 < a < d < 1`, is strictly increasing in `ρ` once `max π (1/2) ≤ a`
(`MathFinLib.strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge`) and strictly decreasing once
`d ≤ min π (1/2)` (`MathFinLib.strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le`). The two
conditions are sufficient, not necessary. Outside them a tranche need not be monotone: with
`π = 0.02` the expected loss of `[0.12, 0.22]` rises and then falls (a numerical example, not a
Lean theorem).

The substrate is the correlation monotonicity of the bivariate normal CDF itself, added to
`MathFinLib/Probability/Gaussian/BivariateNormalCDF.lean`: Plackett's identity, the derivative of
`N₂(a, b; ·)` in its correlation being the conditional density product
`ϕ(b)·ϕ((a − r·b)/√(1 − r²))/√(1 − r²) > 0` for `r² < 1`
(`MathFinLib.hasDerivAt_bivariateNormalCDF_corr`), so `N₂(a, b; ·)` is strictly increasing on
`(−1, 1)` (`MathFinLib.strictMonoOn_bivariateNormalCDF_corr`). The proof runs through the
one-dimensional conditional representation of `N₂`, differentiation under that integral, and
one integration by parts on the half-line; the proof routes through Plackett's identity [Plackett1954] and uses no comparison theorem, so the Slepian-type inequality for the bivariate normal that treatments of this monotonicity usually reach for is not needed. The credit-side proofs chain-rule through `ρ ↦ √(1 − ρ)` on the landed LHP closed
forms (`MathFinLib.integral_posPart_oneFactorPD_sub`, `MathFinLib.integral_tranchePayoff_oneFactorPD`)
and read the sign off the monotone rays of the conditional density
`y ↦ ϕ(y)·ϕ((Φ⁻¹(π) − √(1 − ρ)·y)/√ρ)`, which peaks at `y = √(1 − ρ)·Φ⁻¹(π)`: thresholds
entirely on its decreasing ray force the increasing regime, thresholds entirely on its
increasing ray force the decreasing one.

| Benchmark ID | Mathematical conclusion | Lean module and declaration | Faithfulness |
|---|---|---|---|
| `mf-lhp-correlation-monotonicity` | for `π, K ∈ (0, 1)` the LHP stop-loss expectation is strictly increasing, hence injective, in `ρ ∈ (0, 1)` (pinned: `strictMonoOn_integral_posPart_oneFactorPD_sub`, `injOn_integral_posPart_oneFactorPD`); the base tranche `[0, K]` expected loss is strictly decreasing (pinned: `strictAntiOn_integral_tranchePayoff_base`); a tranche `[a, d]` expected loss is strictly increasing when `max π (1/2) ≤ a` and strictly decreasing when `d ≤ min π (1/2)` (pinned: `strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge`, `strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le`) | `MathFinLib/Risk/Credit/CorrelationMonotonicity.lean`; substrate in `MathFinLib/Probability/Gaussian/BivariateNormalCDF.lean`, `MathFinLib.hasDerivAt_bivariateNormalCDF_corr`, `MathFinLib.strictMonoOn_bivariateNormalCDF_corr` (module-only) | `full` |

The degenerate endpoints are not included: at `ρ = 0` the conditional default probability is
the constant `π`, and the `ρ → 1` limit (the pool concentrating at `Φ⁻¹(π)`) is not taken.
Hull ch. 25's implied-correlation procedure is the consumer the headline names: within each
regime the correlation solving a quoted expected loss is unique.

Refresh with:

```bash
python3 -m tools.verify.coverage_report
```

Coverage as of 2026-06-22 (extended mathematical-finance pass: put greeks, higher-order BS greeks including charm, Bachelier greeks, digital greeks, BS-Merton with dividends, Garman-Kohlhagen FX, Black-76 greeks; second pass: Bachelier γ/θ, asset-or-nothing γ, BS-Merton δ/γ/vega, American options in binomial tree; third pass: CRR drift-quotient limit closing the analytic content of CRR-to-BS; fifth pass: cash-or-nothing digital gamma closing the previously deferred quotient-rule item; sixth pass: full digital ρ/vega/θ matrix for cash and asset variants — 6 theorems closing the remaining digital Greek gap; seventh pass: Black-76 ρ and θ closing the futures-options Greek set; eighth pass: CRR drift limit n-form `n·(2p_n−1)·σ·√(T/n) → (r−σ²/2)T` closing the previously deferred substitution work; ninth pass: Phase 5 broader mathematical-finance — fixed-income ZCB pricing/yield/duration/convexity, two-asset Markowitz portfolio theory with completing-the-square factorization, CAPM beta + portfolio linearity — 12 theorems extending the project beyond derivatives pricing into fixed income and portfolio theory; tenth pass: Phase 6 quant-risk + N-asset portfolio + bond immunization — Gaussian VaR/CVaR closed forms with affine/scaling identities, bond portfolio rate sensitivity + Redington-style first-order immunization, N-asset Markowitz variance via Finset double sum with diagonal/iid/PSD/two-asset specializations — 15 theorems; eleventh pass: Phase 7 performance / coherent risk / fixed-income depth / static bounds / two-fund separation — Sharpe (√T scaling + scale invariance) + Kelly criterion, gaussian VaR/CVaR coherent risk-measure axioms (translation, homogeneity, monotonicity, gaussian subadditivity via joint-stdev triangle inequality), annuity geometric-series closed form + forward/spot consistency + coupon-bond YTM monotonicity, Phi ≤ 1 + BS call/put price upper bounds + box-spread arbitrage identity, capital market line equation + Sharpe invariance + two-fund decomposition — 23 theorems extending the project into performance measurement, axiomatic risk, and multi-fund portfolio theory; twelfth pass: Phase 8 extended performance / second-order immunization / Asian option inequality — Sortino/Treynor/Information ratios + tracking-error decomposition, second-derivative bond rate sensitivity ∂²P/∂r² = C_P·P + Redington second-order convexity-matching immunization, two-element and equal-weight n-element AM-GM with two-date geometric ≤ arithmetic Asian payoff bound — 13 theorems; **thirteenth pass: Phase 9 credit-risk + strike Greeks + multi-period Kelly** — reduced-form credit spread under constant hazard with survival monotonicity, BS strike-direction derivatives (∂_K bsCallFormula, ∂_K bsPutFormula, ∂²_K bsCallFormula) via magic-identity collapse + put-call parity, multi-period Kelly criterion with myopia + fraction sign analysis — 14 theorems):
**267 / 284 delivery-ready** (249 full + 18 library wrappers), 17 reduced cores, 0 placeholders.

> **2026-08-07 — vNM expected-utility round (#178).** Added one `full` benchmark entry
> covering the mixture algebra of finite-outcome lotteries, affinity of expected utility
> in the mixture, the von Neumann–Morgenstern axioms verified for the expected-utility
> preference (completeness, transitivity, independence, Archimedean continuity with the
> indifference weight exhibited), and invariance of the preference under positive affine
> rescaling of the utility. Soundness direction only — the representation theorem
> (axioms ⟹ ∃u) is deliberately out of scope and the module doc records it.

> **2026-08-02 — downside-performance round (#73).** Added one `full` benchmark entry
> covering finite-state Omega nonnegativity and its threshold identity, maximum-drawdown
> nonnegativity and nonnegative scaling on finite price paths, and positive-scaling
> invariance of the Calmar ratio. The corrected drawdown theorem deliberately assumes
> `0 ≤ c`; negative scaling reverses peak-to-trough order and is not claimed.

> **Poisson cluster + Itô-QV upgrade round (2026-06-05).** Four reduced cores
> earned `full` by replacing statement-level specs with genuine derivations,
> each backed by a new `Foundations/` module: `pp-thm-3.3.9` (superposition —
> the Poisson convolution identity `Poisson(a) ∗ Poisson(b) = Poisson(a+b)`,
> absent from Mathlib, proved by singleton-ext + binomial collapse;
> `PoissonSuperposition.lean`), `pp-thm-3.3.10` (thinning — the
> binomial-marking factorisation into `Poisson(pr) ×ₘ Poisson((1−p)r)`, so the
> thinned marginals AND the independence of the streams are derived;
> `PoissonThinning.lean`), `pp-thm-3.3.5` (marginal law re-earned via the
> interarrival-construction route this file had flagged: Erlang arrival law
> composed with the new Gamma-CDF difference identity
> `∫₀ᵗ γ_k − ∫₀ᵗ γ_{k+1} = e^{−rt}(rt)ᵏ/k!`; `PoissonCounting.lean`), and
> `sc-thm-7.4.5` (QV of an Itô process in the constant-σ/Lipschitz-drift
> regime — drift contributes nothing, with explicit `1/n` L² rates;
> `ItoProcessQV.lean`; the previous spec was degenerate — its "stochastic
> piece" was a Lebesgue integral of σ). `pp-prop-3.3.6` stays `reduced_core`
> honestly but its core is now derived, not assumed: the FIRST interarrival
> is proved exponential from the counting axioms and the memoryless survival
> factorisation is proved from independent increments
> (`PoissonInterarrival.lean`); the full-sequence iid claim still needs the
> strong Markov property (upstream-gated). Net: **225 full + 18 wrappers =
> 243 / 261 delivery-ready, 18 reduced cores.**

> **Finance layer over the Poisson/QV track (2026-06-06).** Six new `full`
> entries make the freshly-derived foundations load-bearing in the pricing
> layer: `mf-variance-swap-drift-immunity` (realized variance of GBM
> log-returns → `σ²T` in **L²** for ANY drift — the variance-swap fair
> strike is a QV functional, immune to the physical-vs-risk-neutral drift;
> strengthens the phase-34 expectation-level limit;
> `VarianceSwapDriftImmunity.lean`, first pricing consumer of
> `ItoProcessQV`), `mf-first-to-default-spread` (FtD basket spread = Σ
> single-name hazards under independence; since 2026-12-25 for any hazard curves,
> `firstToDefault_survivalFromIntensity` in `FirstToDefault.lean`),
> `dist-poisson-pgf` (the Poisson pgf `E[x^N] = e^{r(x−1)}` for every real
> `x`, absent from Mathlib; `PoissonPgf.lean`), and the Merton (1976)
> jump-diffusion trio (`mf-merton-call-series`,
> `mf-merton-spot-recombination`, `mf-merton-put-call-parity`): the price
> is *defined* as the expectation over the Poisson jump count, so the
> textbook series, the compensation identity `E[spot_N] = S₀` (the pgf at
> `1+k`), and parity `C − P = S₀ − Ke^{−rT}` are theorems — and every
> series term is separately proved equal to a discounted conditional
> expected payoff (`bs_call_formula` on `(ℝ, gaussianReal 0 1)`).
> Terminal-mixture-law scope, exactly parallel to `BSCallHyp`: the
> compound-Poisson jump *SDE* is upstream-gated and not claimed
> (`MertonJumpDiffusion.lean`). Net: **231 full + 18 wrappers = 249 / 267
> delivery-ready, 18 reduced cores** (corpus 261 → 267).

> **Merton dominance + classic display; Markov path law (2026-06-06, second
> round).** Two new `full` entries deepen the Merton layer:
> `mf-merton-dominance` — *jump risk is never free*,
> `C_BS(S₀,σ) ≤ C_Merton(S₀,σ,k,δ,Λ)` for every `Λ`, `δ`, `k > −1`, proved
> by pricing the two jump channels separately: per-term vol-monotonicity
> (`strictMonoOn_bsCallFormula_sigma`, vega) lowers the jump vol to `δ = 0`, and there
> a Jensen floor comes from the new spot-direction convexity
> `convexOn_bsCallFormula_S` (gamma ≥ 0 second-derivative test, the S-direction
> dual of `convexOn_bsCallFormula_K`; `SpotConvexity.lean`) whose supporting
> tangent at `S₀` has its linear term integrate to zero by the compensation
> identity `integral_mertonSpot` (`MertonDominance.lean`). And
> `mf-merton-classic-display` — the textbook `Λ′ = Λ(1+k)` form, driven by
> the rate-shift invariance
> `bsCallFormula K r σ (S·e^{cτ}) τ = e^{cτ}·bsCallFormula K (r+c) σ S τ`
> (`bsCallFormula_spot_exp_rate_shift`) at `c_n = r_n − r` plus Poisson-weight
> absorption (`MertonClassicDisplay.lean`). One reduced core earned `full`:
> `mc-thm-1.1.2` (path distribution of a Markov chain) — the chain's law is
> now *constructed* via the pin's Ionescu–Tulcea trajectory kernels
> (`Kernel.trajMeasure`) from kernels that read only the last history
> coordinate, and `P(X₀=i₀,…,Xₙ=iₙ) = init(i₀)·∏ P(iₖ,iₖ₊₁)` is derived by
> induction through the comp-product recursion of the marginals, replacing
> the prior definitional `rfl` (`Probability/Discrete/MarkovPathMeasure.lean`; the
> converse characterization is not claimed). The same `Kernel.traj` re-cost
> found the other five Markov reduced cores still honestly gated: recurrence
> needs renewal theory / fundamental-matrix algebra, convergence needs
> Perron–Frobenius, the ergodic theorem needs both, stationarity-uniqueness
> needs recurrence, and the strong Markov property needs stopping-time
> kernels — none in the pin. Net: **234 full + 18 wrappers = 252 / 269
> delivery-ready, 17 reduced cores** (corpus 267 → 269).

> **Values-gates round (2026-06-06, evening).** The honesty conventions this
> file documents became *mechanically enforced*: `tests/test_values.py` adds
> (1) a forbidden-text scan over `MathFinLib/` sources (no
> sorry/admit/native_decide/polyrith/`?`-suggestion tactics/hammer/loogle/
> leansearch outside comments), (2) a **definitional-`rfl` tripwire** — no
> `full` entry may cite a theorem whose proof is bare `rfl`/`unfold; rfl`
> (the reduced_core pattern in disguise), (3) blueprint-spine ⊆ curated
> audit, (4) byte-freshness of the new GENERATED exhaustive audit
> `MathFinLib/AxiomAuditGen.lean`, which `#guard_msgs`-pins every
> proof-position MathFinLib constant cited by the corpus (222 names vs the
> curated file's headliners). CI (`build.yml`) now runs pytest + `ledger
> status` before the Lean build, so these gates and ledger freshness are
> push-enforced, not session discipline. First-run catches: the tripwire
> demoted `mf-kelly-n-periods-linearity` `full`→`reduced_core` (its cited
> lemma states `T·kellyGrowth = T·(unfolded formula)` by `rfl`; the genuine
> multi-period iid model is not formalized — same class as the 2026-05-29
> newton-raphson demotion, now pinned in `EXPECTED_REDUCED_CORE_THEOREMS`),
> and the blueprint-coverage check found seven spine headliners unguarded
> (including `bs_identity`), now pinned in the curated audit. Net: **233
> full + 18 wrappers = 251 / 269 delivery-ready, 18 reduced cores.**

> **Summit A′ round (2026-06-07).** Two reduced cores earned `full`, each by
> replacing the named gap with the actual mathematics. (1)
> `mf-kelly-n-periods-linearity` — repairing the previous round's
> definitional-`rfl` demotion: the n-period iid model is now real measure
> theory (`Choice/Performance/Kelly.lean`): one period's wealth multiplier is the
> two-point law `kellyReturnMeasure p b f`, n periods are its n-fold
> `Measure.pi`, and `E[∑ log Rᵢ] = n·kellyGrowth p b f` is *computed* via
> linearity of expectation through the product measure's coordinate
> evaluations. (2) `sc-thm-7.1.2` — the **time-dependent Itô formula**
> (Summit A′): `f(T,B_T) − f(0,B₀) = ∫₀ᵀ f_x(s,B_s) dB_s +
> ∫₀ᵀ (f_t + ½f_xx)(s,B_s) ds` a.e., the classical `df = f_x dB +
> (f_t + ½f_xx) dt`, with the stochastic integral the genuine
> `itoIntegralCLM`. The three Summit-A limit arguments redone with
> `(t,x)`-dependence: `WeightedQuadraticVariation` generalized to bounded
> **adapted weight processes** (the fluctuation engine never cared the
> weight was `g(B_s)`; `tendsto_riemann_L2_process` exported standalone for
> the drift term), the 2D Itô–Taylor remainder vanishing at `O(1/n)`
> (`ItoFormulaTDRemainder.lean` — time/cross/space split bounded by
> `C_tt Δt² + C_tx|ΔB|Δt + C_xxx|ΔB|³`), and the time-dependent Riemann↔CLM
> bridge (`ItoIntegralRiemannBridgeTD.lean`). Assembly in
> `Probability/Brownian/Ito/ItoFormulaTD.lean`; `f_t`'s joint continuity is *derived*
> from its bounded partials (jointly Lipschitz), not assumed; unbounded
> coefficients stay the named gap, as in 7.1.1. All four new headliners
> axiom-pinned in the curated audit and the spine node
> `thm:ito-formula-td-l2` added. Net: **235 full + 18 wrappers = 253 / 269
> delivery-ready, 16 reduced cores.**

> **Deferred-cleanup round (2026-06-09).** Executed the round-5 values-review
> follow-up catalogue. (1) **Corpus faithfulness** — `sc-thm-8.2.5` (SDE
> existence/uniqueness) encoded its diffusion as a Lebesgue `∫σ ds`, leaving the
> Brownian driver `B` dead (a random-IC ODE, not an SDE); fixed to an opaque
> adapted stochastic-integral process `IσX` (= `∫₀ᵗ σ dB`), mirroring
> `sc-thm-7.5.2`'s opaque Itô-integral fields. Stays `reduced_core`, now faithful.
> *(Round-6 correction, 2026-06-09: that rewrite's uniqueness clause quantified a free
> per-candidate integral `IσY`, which made the spec **uninhabitable** — any process
> discharges the solution premise by taking its own residual as "integral". Repaired
> with an opaque integral-operator encoding `Iσ : (ℝ → Ω → ℝ) → ℝ → Ω → ℝ` consumed
> as `Iσ X` / `Iσ Y`, the uniqueness conclusion scoped to `0 ≤ t`, a `: Prop`
> ascription, and an in-snippet inhabitant `example` guarding non-vacuity.)*
> (2) **Orphan wiring** — three documented-but-unwired Foundations bridges became
> `full` corpus entries: `mf-ftap-multi-state-forward` (Phase 42 forward FTAP, EMM
> ⟹ no-arbitrage in arbitrary finite state + assets), `mf-pricing-kernel-butterfly`
> (Phase 53 FTAP state-price butterfly no-arbitrage), `mf-variance-swap-equivalence`
> (Phase 45 log-payoff strike = realised-variance QV limit). The literal
> anti-wrapper re-export `varianceSwap_equivalence` (subsumed by the genuine
> two-functional theorem) was removed. `StochasticInterval` was reflected on and
> **kept** — it is the Degenne #440 upstream-PR body, anchored by two AxiomAudit
> entries and named as the `ElementaryPredictableSet` gap in the deferred
> Itô-CLM coherence record. (3) **Blueprint** — the keystone
> `bsCallFormula_satisfies_bs_pde_via_feynmanKac` and the kernel heat equation
> `feynmanU_heat_equation` are now `@[blueprint]` spine nodes (with curated
> AxiomAudit guards); the regenerated spine shows the FK tower linking into the
> existing `bsCall` node. Net: **239 full + 18 wrappers = 257 / 273
> delivery-ready, 16 reduced cores** (corpus 270 → 273). lake build 8708 jobs,
> axiom-clean; ledger 273/273 fresh; gate tests green.

> **2026-06-09 — values round 6 (whole-repo, 8-lens panel).** Three blockers found and fixed:
> `sc-thm-8.2.5`'s round-5 rewrite was **uninhabitable** (free per-candidate `IσY`; repaired with
> the opaque integral-operator encoding + conclusion scoped to `0 ≤ t` + an in-snippet inhabitant
> guard — refutation and inhabitant both daemon-checked); Vasicek's claimed-but-absent limit
> theorem (added for real: `vasicekDeterministic_tendsto_mean`); RatiosExtended's claimed-but-
> absent variance expansion (de-claimed). Corpus honesty: `mf-compound-poisson-mgf` demoted to
> `reduced_core` (exp-algebra core only); `mf-credit-spread-time-avg-hazard` now exports the
> definitional identity *and* the substantive FTC recovery; André's reflection principle wired as
> the new `full` entry `mf-reflection-principle-counting`. PricingKernel recomposed so its FTAP
> lineage and `statePricePricing` consumption are definitional. Net: corpus 273 → **274**,
> **239 full + 18 wrappers = 257 / 274 delivery-ready**, 17 reduced. lake build 8708 jobs green,
> ledger 274/274 fresh, 19 gate tests green. Full findings ledger: `docs/values-review.md`.

> **Feynman–Kac → Black–Scholes-PDE keystone round (2026-06-08).** The new
> `full` entry `sc-bs-pde-feynman-kac` (`bsCallFormula_satisfies_bs_pde_via_feynmanKac`)
> re-derives the Black–Scholes PDE `−∂_τV + ½σ²S²∂_SSV + rS∂_SV − rV = 0` from
> the Feynman–Kac representation — through the heat kernel's joint
> Fréchet-differentiability (`hasFDerivAt_heatKernel`) and a parametric
> differentiate-under-the-integral skeleton, *not* from Itô — closing the
> long-standing two-tower gap between the deep heat-kernel/Itô foundations and
> the pricing layer (the orphaned `feynmanU` heat flow is now load-bearing for
> pricing; `Probability/Gaussian/FeynmanKacHeatEquation.lean` +
> `Models/BlackScholes/PDEFromFeynmanKac.lean`). In the same pass the Feynman–Kac scope
> note on `sc-thm-9.2.1` was de-staled: its "~300–500 lines left as upstream
> work" claim was false — that infrastructure is now built and consumed by the
> keystone. Net: **236 full + 18 wrappers = 254 / 270 delivery-ready, 16 reduced
> cores** (corpus 269 → 270).

> **Duplication + status audit (2026-06-03).** A five-reviewer sweep of all 216
> then-`full` entries asked two questions: does any MathFinLib module re-derive
> content already in pinned Mathlib / Degenne's BrownianMotion package, and is
> any `full` really a wrapper? The foundations tower came back clean — the
> package at pin `fa590b1` has **no** sorry-free L²-adapted stochastic integral
> (it stops at the elementary simple-process integral), no strong-type Doob L^p
> (weak-type only — same as Mathlib, whose own docstring defers the L^p version),
> no Wald/X²−t martingales, no Itô formula; our Wiener-vs-Itô division and the
> BrownianMartingale division-of-labor header were re-verified accurate. The
> Portfolio/Performance/Risk/FixedIncome slice had zero findings (geometric
> series, Cauchy–Schwarz etc. are consumed from Mathlib, never re-proved).
> Verified findings, all applied: `full`→`library_wrapper`:
> `ce-prop-2.1.11-jensen` (Mathlib's `ConvexOn.map_condExp_le_of_finiteDimensional`
> proves textbook Jensen from bare convexity; our explicit-subgradient derivation
> was strictly weaker — `Foundations/CondExpJensen.lean` deleted, benchmark now
> wraps Mathlib), `mf-carr-madan-log` (was a `Real.log_div` alias; alias lemma
> deleted), `cv-prob-space` (`measure_univ`/`measure_empty`).
> `full`→`reduced_core`: `pp-thm-3.3.5` and `mc-thm-1.1.2` (THEOREM-named entries
> whose conclusion is a projected structure field / definitional `rfl`; definition
> entries `bm-def-5.1.1`/`cv-poisson-def`/`mc-def-1.1.1` keep the documented
> definitional-`full` convention). Coherence fix: `am_gm_two` now specializes
> Mathlib's `Real.geom_mean_le_arith_mean2_weighted` instead of re-proving it;
> documented-distinction cross-references added for the Carr–Madan second-order
> remainder (the `n = 1` case of Mathlib's `taylor_integral_remainder`, kept in
> explicit-`HasDerivAt` form) and the StandardNormal MGF (pdf-form vs Mathlib's
> measure-form `mgf_gaussianReal`). New guardrail:
> `test_expected_reduced_cores_stay_reduced_core`. Upstream opportunity recorded
> in `docs/bridges.md` (our L² martingale convergence could discharge the
> package's sorry'd `SquareIntegrable` targets).

> **Honesty re-audit (2026-05-29).** A dedicated benchmark-`formalization_status`
> sweep (four adversarial reviewers over all 11 files / 251 theorems, every
> finding source-verified) reclassified **13 over-credited entries**, dropping
> delivery-ready from 235→222. The pattern was the same one found in the Itô
> stack: a benchmark named after a deep theorem but proving only an algebraic
> shadow / a conclusion read off a hypothesis / an unfaithful library wrapper.
> Reclassified `full`→`reduced_core`: `mf-tangent-portfolio-foc` (FOC by `ring`,
> no calculus), `mf-american-supermartingale` + `mf-american-intrinsic-bound`
> (`le_max` on the Bellman def, not the measure-theoretic supermartingale),
> `mf-kmv-merton-pd` (only the ≤1 bound proved), `mf-markowitz-n-psd`
> (conclusion-in-hypothesis), `mf-newton-raphson-fixed-at-root` (definitional
> unfold), `mart-thm-2.3.6` (wraps the bounded-time submartingale *inequality*,
> not the UI optional-stopping *equality*). `full`→`library_wrapper`:
> `bm-thm-5.1.5` (one-line Degenne re-export). `library_wrapper`→`reduced_core`:
> the 5 `markov_chains` entries whose `library_wrapper` credit rested on a
> since-removed second backend while the active Lean code is a structural
> specification (matching how `poisson_processes` already tiers its structural
> entries). See `docs/archive/deep-review-2026-05-29.md`.
>
> **Upgrade-properly round (2026-05-29).** Rather than only relabel down, two of
> those entries were *earned back to `full`* by re-pointing the benchmark at the
> genuine derivation that **already existed** in the library (the benchmark had
> been wrapping the shallow algebraic lemma instead): `mf-tangent-portfolio-foc`
> now wraps `sharpeSqTwo_critical_iff_crossProduct_FOC` (the Sharpe FOC as a
> genuine `HasDerivAt` critical-point characterisation), and `mf-kmv-merton-pd`
> now wraps `kmvPD_eq_one_sub_survival_probability` (KMV PD = the actual
> risk-neutral default probability `1 − Q(V_T>F)`, via `riskNeutralProb_S_T_gt_K`).
> Both re-pointed snippets were compile-verified. Balancing this, the algebraic
> shadow `mf-kmv-survival-Phi-d2` (the normal-CDF symmetry `1 − Φ(−x) = Φ(x)`,
> previously `full`) was demoted to `reduced_core`. Net: 222→223 delivery-ready,
> but now backed by the genuine theorems. The remaining reduced_core entries are
> either inherently one-line facts (no deeper theorem exists) or gated on
> machinery not yet in Lean — relabeling *those* up would re-introduce the
> overclaim.

> **Summit A — continuous-time Itô formula (2026-06-02).** Promoted `sc-thm-7.1.1`
> (Itô's Formula) `reduced_core`→`full`: the bounded-derivative continuous-time L² Itô
> formula `f(B_T)−f(B_0) = itoIntegralCLM gf' + ½∫₀ᵀ f″(B_s) ds` is now *derived* from
> foundational primitives, with the stochastic integral the genuine continuous Itô integral
> `itoIntegralCLM gf'` (the L²-limit of the Riemann–Itô sums). The proof chain (Summit A):
> `tendsto_weighted_qv` (weighted quadratic variation) + `tendsto_ito_remainder` (vanishing
> Itô–Taylor remainder) + `itoIntegralCLM_of_bdd_cont` (Riemann↔CLM bridge), assembled in
> `ito_formula_L2_bddDeriv`. Scope: `f ∈ C³` with bounded `f′,f″,f‴` — a faithful but
> strictly C³-bounded specialization of the C² textbook statement (the gap to unrestricted
> C² is Summit C localization, not yet formalized). All four Summit-A theorems are
> `#print axioms`-clean (AxiomAudit-pinned). `coverage_report`: `stochastic_calculus.json`
> 4→5 full, 7→6 reduced.

> **Engine→pricing coherence — deliberate stop (2026-06-03).** The continuous Itô
> engine `itoIntegralCLM` has its flagship consumer (`itoIntegralCLM_brownian`:
> `∫₀ᵀ B dB = ½(B_T²−B₀²−T)` through the CLM), and the operational continuous-time
> pricing result — the discounted GBM is a `Q`-martingale (`discountedGBM_isMartingale`,
> via the Wald exponential) — is already proved (an AxiomAudit-pinned library theorem). The one *missing* link, identifying the
> discounted price *with* the engine (`e^{−rt}S_t = S₀ + itoIntegralCLM(σ·e^{−r·}S_·)`),
> was scoped and **declined**: the GBM exponential is unbounded, so it is not a short
> argument but a second keystone (~400 lines — a parallel clamp-truncation layer plus the
> martingale-difference L² limit `∑σM_{t_k}ΔB → M_T−1`). It would yield an *alternative
> derivation route* to a theorem already held, not a new result, so it is recorded here as
> a known, bounded, **not-pursued** build. See *Geometric Brownian motion* /
> *Continuous-time first FTAP* in `blueprint.md`.

> **Path-1 upgrades (2026-06-04).** Seven reduced cores earned `full` by the
> upgrade-properly discipline (build the genuinely deeper theorem; never relabel):
> `mart-thm-2.3.6` — the conditional-expectation-form **optional sampling
> inequality** for submartingales (`Probability/Discrete/OptionalSamplingInequality.lean`),
> absent from Mathlib, derived as *optional sampling equality + monotone
> compensator* through the Doob decomposition (since 2026-12-04 a `library_wrapper`:
> BrownianMotion proves the same inequality, `Submartingale.stoppedValue_min_ae_le_condExp_nat`,
> and the module was removed);
> `mf-markowitz-n-psd` — PSD **derived** from genuine L² random returns via the
> self-dot variance identity, consuming Mathlib's `variance_sum'`
> (`Choice/Portfolio/CovariancePSD.lean`);
> `mf-cvar-rockafellar-uryasev` — the genuine **Rockafellar–Uryasev variational
> theorem** (`IsLeast`) for the Gaussian loss, minimality by the pointwise tail
> certificate (`Risk/RockafellarUryasev.lean`, which previously recorded
> only the additive identity and explicitly deferred this);
> `mf-newton-raphson-fixed-at-root` — genuine **local quadratic convergence**
> at the sharp Newton–Kantorovich constant `(L/(2m))·e²` (integral form of the
> Taylor remainder) + basin convergence of the Newton iterates
> (`Models/BlackScholes/NewtonConvergence.lean`);
> `mf-kmv-survival-Phi-d2` — re-pointed at the probabilistic survival statement
> `Q(V_T > F) = Φ(DD)` through the lognormal tail;
> `mf-american-supermartingale` + `mf-american-intrinsic-bound` — the
> **path-space Snell envelope** (`Models/Binomial/SnellEnvelope.lean`): payoff
> dominance, supermartingale property, adaptedness, and minimality over
> arbitrary path-processes, plus the identification theorem
> `snell = e^{−rk}·americanPrice` exhibiting the scalar Bellman recursion as
> the Markov instance (the conditional expectation is the explicit node
> average, which on a finite tree it *is* — same pathwise idiom as
> `Models/Binomial/MartingaleRepresentation.lean`).
> All new load-bearing theorems are AxiomAudit-pinned.

> **Post-audit values sweep (2026-06-04, follow-up).** A second adversarial
> audit (four fresh reviewers over the Path-1 commit) confirmed the
> load-bearing layer — counts, statuses, scope notes, axiom pins, and the
> absence of all five headline theorems from Mathlib/BrownianMotion all
> re-verified independently — and surfaced finishing work, applied in full:
> `submartingale_optional_sampling` now consumes Mathlib's
> `Submartingale.monotone_predictablePart` (the local helper had re-derived it
> verbatim) and documents the BrownianMotion package's `sorry`-stubbed `⊓`-form
> sibling as an upstream-donation candidate (since removed, 2026-12-04: BrownianMotion
> proved the `⊓` form, and `mart-thm-2.3.6` wraps it);
> `dotProduct_mulVec_covariance_eq_variance` consumes `variance_sum'` instead of
> re-tracing its bilinearity chain; **Newton sharpened to the textbook
> constant** — `(L/(2m))·e²` via the integral form of the Taylor remainder,
> basin relaxed to `L·δ ≤ m` (the uniform mean-value bound had silently cost a
> factor 2); two dead `have`s and an orphaned `@[simp]` lemma removed; the
> seven upgraded entries' stale `description` fields rewritten (four still
> asserted pre-upgrade "NOT the stronger result" disclaimers); and the build
> log swept clean — six `ring`-falls-back-to-`ring_nf` info sites and one
> `simpa` lint fixed at root (`congr`/`convert` depth bumps so `ring` sees a
> genuine ring goal instead of `exp A = exp B`).

> **Headline-theorem wiring (2026-06-04, same day).** The library's deepest
> results were benchmark-orphaned — proved on main since 2026-05-30 and
> AxiomAudit-pinned, but visible in no benchmark entry. Three entries added,
> each verified L5 in-container before landing:
> `mf-crr-gaussian-limit` (`crr_tendsto_gaussian_inDistribution` — the
> distributional CLT for the CRR tree: per-step charFun computed exactly,
> upgraded to weak convergence by Lévy's continuity theorem),
> `mf-crr-bs-call-convergence` (`binomialPrice_call_tendsto_bs_closed` — the
> n-step binomial call price converges to the literal
> `S₀·Φ(d₁) − K·e^{−rT}·Φ(d₂)`; bounded-put + put-call-parity route, no
> uniform-integrability machinery), and `gir-continuous-ftap`
> (`discountedGBM_isMartingale` — the discounted GBM is a martingale under
> the risk-neutral measure: the EMM property, i.e. the operational
> continuous-time first FTAP). The stale `mf-crr-prob-half` scope sentence
> claiming the distributional convergence "is upstream-gated on
> triangular-array CLT" (false since 2026-05-30) was corrected to point at
> the new entries. In the same pass, all 157 stale `lean/MathFinLib/<X>.lean`
> prose path references (the pre-reorg flat layout) were remapped to the real
> `MathFinLib/<Section>/<X>.lean` paths, using each entry's own compiled imports
> as the authoritative mapping (the old combined files that were *split* in
> the reorg — e.g. `StrikeConvexityAndRiskAdditivity.lean` — map to different
> targets per entry, which a global rename table would have gotten wrong);
> the ten entries whose snippet docstrings changed were re-verified
> in-container.

> **FTAP tower (2026-06-24 through 2026-06-26, corpus 285→289).** Three new
> FTAP rungs, each `full`, built in sequence: (1) **finite-Ω multi-period FTAP**
> `ftap_discrete` (`mf-ftap-discrete-complete`) — Harrison–Pliska for a scalar
> discounted excess return on a full-support finite probability space and a finite
> discrete filtration; backward via a global geometric Hahn–Banach separation of
> the attainable-gains subspace from the standard simplex (the reusable kernel
> `Pricing/Duality/ConvexSeparation.lean`) and forward via martingale-transform
> telescoping (`Pricing/FTAP/FTAPDiscrete.lean`). (2) **General-Ω one-period
> scalar FTAP** `ftap_one_period` (`mf-ftap-one-period-general`) — Föllmer–Schied
> §1.2 for an arbitrary probability space and a single scalar `L⁰` excess return;
> as the `F = ℝ` corollary of the d-asset theorem (3) below, with no proof of its own
> (`Pricing/FTAP/FTAPOnePeriod.lean`). (3) **D-asset one-period FTAP**
> `ftap_one_period_vector` (`mf-ftap-one-period-vector`) — Föllmer–Schied §1.2 for
> any finite-dimensional inner-product space `F`; the Esscher/minimal-divergence
> EMM minimises the convex softplus potential `θ ↦ ∫ log(1 + exp⟪θ,Y⟫)`, which
> is coercive on `Nᗮ` (the orthogonal complement of the gains kernel `N = {θ :
> ⟪θ,Y⟫ = 0 a.e.}`), so its minimiser on `Nᗮ` is automatically global; the
> first-order condition (differentiation under the integral) produces the
> strictly-positive bounded density; redundant assets are absorbed by `N`,
> dropping the earlier non-redundancy assumption (`Pricing/FTAP/FTAPOnePeriodVector.lean`).
> `isEquivProbMeasure_withDensity` de-duplicated into `Probability/Martingales/EquivMeasure.lean`.
> Net: corpus 285 → **289**, **254 full** + 18 = 272/289 delivery-ready, 17 reduced.
> Open rung: general-Ω multi-period DMW (L⁰-closedness + measurable selection).

> **Itô pathwise regularity arc (2026-06-25 through 2026-06-26, corpus 289→292).**
> Three full entries complete the pathwise-regularity layer. (1) **Continuous
> modification on `[0,T]`** (`sc-ito-general-continuous-modification`,
> `exists_continuous_modification_itoProcess`,
> `Probability/Brownian/Ito/Filtered/ContinuousModification.lean`, corpus 290): the
> general-integrand Itô process `t ↦ (φ●B)_t` admits an a.s.-continuous
> representative agreeing a.e. with the L² value at each `t ≤ T`. Route: Degenne's
> continuous-time Doob maximal inequality → Chebyshev on simple-process maxima →
> Borel–Cantelli on a fast subsequence (geometric `2⁻ⁿ` bounds) → pathwise uniform
> convergence on the subsequence → continuous limit process `itoContinuousMod`.
> The running-max keystone binds the pathwise norm under the supremum over `[0,T]`.
> (2) **Continuous local martingale on `[0,T]`** (`sc-ito-general-local-martingale`,
> `exists_continuous_localMartingale_modification`,
> `Probability/Brownian/Ito/Filtered/ItoHalfLine.lean`, corpus 291): the
> continuous modification is upgraded to a genuine `IsLocalMartingale` on the
> **null-augmented** Brownian filtration `𝓕ᴮ ⊔ 𝓝`. The measure-theoretic core is
> `condExp_sup_nulls` (conditioning on the null augmentation agrees a.e. with
> conditioning on `𝓕ᴮ`, its σ-algebra crux consuming Mathlib's
> `eventuallyMeasurableSpace`); the null-augmentation setup shows every
> `(𝓕 ⊔ 𝓝)`-measurable set is a.e. a `𝓕`-set. Non-redundant with Degenne's
> (sorry-backed) general càdlàg modification. (3) **Continuous local martingale on
> `[0,∞)`** (`sc-ito-infinite-local-martingale`,
> `exists_continuous_localMartingale_modification_infinite`,
> `Probability/Brownian/Ito/Filtered/ItoHalfLine.lean`, corpus 292): the
> per-horizon `[0,T=n]` continuous local martingales are **glued** into one path
> continuous on all of `ℝ≥0`. Horizon consistency (`itoProcessL2Inf_eq_itoProcessCLM`,
> resting on a hand-built `[0,T]` clamp of Degenne's `SimpleProcess` and the
> band-restriction CLM `restrictToBand`) makes each finite-horizon local martingale a
> modification of the *same* unbounded-horizon process; `indistinguishable_of_modification_on`
> agrees them on overlaps. With no horizon clamp, the martingale property is the
> *global* `itoProcessL2Inf_isMartingale` delivered through `condExp_sup_nulls`.
> All three entries are axioms-clean and values-panel PASS. Net: corpus 289 → **292**,
> **257 full** + 18 = 275/292 delivery-ready, 17 reduced, 0 placeholders.

> **Itô → pricing bridge: the deterministic-integrand Wiener integral is Gaussian, and
> the Vasicek terminal law derived (2026-06-27, corpus 292→294).** The deep Itô tower
> (complete through the `[0,∞)` continuous local martingale) gained its first
> *deterministic-integrand* pricing consumer. `sc-wiener-integral-gaussian`
> (`wienerIntegralLp_map_eq_gaussianReal`, `Probability/Brownian/Wiener/WienerIntegralGaussian.lean`):
> a deterministic-integrand Wiener integral is `gaussianReal 0 ‖f‖²` — the distribution
> the isometry construction left open — by the characteristic-function route
> (simple-process Gaussianity via `IsGaussianProcess.of_isGaussianProcess` +
> `map_eq_gaussianReal`, lifted to all `L²` by a `|t|`-Lipschitz-charFun
> `DenseRange.induction_on` + `Measure.ext_of_charFun`). Its consumer
> `mf-vasicek-sde-terminal-gaussian` (`vasicekShortRate_hasLaw_gaussian`,
> `Models/Rates/VasicekSDEGaussian.lean`) **derives** the Vasicek terminal law
> `r_T ~ N(vasicekSDEMean, σ²(1−e^{−2κT})/(2κ))` that `VasicekSDE.lean` previously only
> posited — variance via the FTC integral `∫₀ᵀ e^{−2κ(T−s)} ds`, affine transport via
> `gaussianReal_const_mul`/`gaussianReal_const_add`. First Itô-tower consumer in
> FixedIncome. Both axioms-clean. Net: corpus 292 → **294**, **259 full** + 18 =
> 277/294 delivery-ready, 17 reduced, 0 placeholders.

### Dividend puts, call limits, the forward PDE and futures carry (2026-12-20)

Yang Ye proved the analytic results in `DividendsGreeks`, `PriceLimits`, `PDE` and
`Black76Greeks`. The corresponding results for contract values reuse those proofs
through the existing price formulas. In `mf-bs-calculus-remainders` the three conclusions
are about `bsDivPutPrice`, `bsCallPrice` and `black76CallPrice` respectively. The put delta is
`-exp(-q τ) Φ(-d₁)`. The call minus `S - K exp(-r τ)` tends to zero at large spot.
Differentiating the Black-76 call along the cost-of-carry forward multiplies its futures
delta by `exp((r-q) τ)`. Strike, volatility, spot and time to maturity are positive
at the differentiation point. Rates and dividend yield may be real.

The library also gives the dividend put's gamma, vega, rho and derivative in remaining
time. The call value tends to zero at vanishing positive spot and tends to spot at long
maturity when the rate is positive. The common Garman valuation identifies the futures
and spot call prices at the cost-of-carry forward for nonnegative maturity.
`forward_pde_holds` verifies the derivatives and PDE for the affine profile
`S - K exp(-r (T-t))`. It makes no uniqueness claim. For the forward see Hull,
11th ed., Example 15.5 and equation (15.16). The spot-limit estimate uses the Mills
bound in `NormalTail` and the normal-density identity in `bs_identity`.

The [worked comparison](../MathFinLibExamples/Applications/BlackScholesCalculus.lean)
recovers a common implied volatility from matching quotes, compares deltas at positive carry
and derives a synthetic forward’s delta and gamma. It also supplies the terminal value
for the forward contract and the put limits at both ends of the spot domain.

The line below is the pre-re-audit historical record (kept for provenance):
**235 / 251 delivery-ready** (211 full + 24 library wrappers), 16 reduced cores, 0 placeholders.

### A continuous local martingale of finite variation vanishes; an Itô process is a local martingale iff its drift vanishes (2026-12-06)

Two `full` entries in `stochastic_calculus.json`. `sc-finite-variation-local-martingale`:
`MathFinLib.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation`
(`MathFinLib/Probability/Martingales/FiniteVariationLocalMartingale.lean`) says an adapted continuous
local martingale with `M 0 = 0` and every path of locally bounded variation is almost surely zero at
all times at once. The same module proves the version with almost surely locally bounded variation
(it needs a `P`-complete filtration) and the uniqueness of the semimartingale decomposition
(`ae_forall_eq_of_decomposition`), together with `isLocalMartingale_sub`, the difference of local
martingales. `sc-local-martingale-iff-zero-drift`:
`MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero`
(`MathFinLib/Probability/Martingales/DriftUniqueness.lean`) says `X - X₀` is a local martingale iff the
rate `a` vanishes on `(0, ∞)` almost surely, for `X = X₀ + ∫₀ᵗ a ds + M` with `M` an adapted
continuous local martingale from `0` and `a` with almost surely continuous paths, on a `P`-complete
filtration. The entry is abstract in `M` and the rate's vanishing is pathwise; its instance at the
library's Itô process is the next section. Blueprint: `thm:finite-variation-local-martingale` and
`thm:local-martingale-iff-zero-drift` tagged.

### The Itô process is a local martingale iff its drift vanishes (2026-12-07)

One `full` entry in `stochastic_calculus.json`, `sc-ito-process-local-martingale-iff-zero-drift`:
`MathFinLib.HasItoDifferential.isLocalMartingale_iff`
(`MathFinLib/Probability/Brownian/Ito/Filtered/ItoProcess.lean`) says, for an adapted process `X` with
continuous paths and `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, that `X - X₀` stopped at `T` is a local
martingale iff for almost every path `a_s = 0` for almost every `s ≤ T`. The drift is integrable in
time and the noise is square integrable in time, with no bound and no continuity. The filtration
contains the null sets at time zero. The only-if direction is the uniqueness of the semimartingale
decomposition. The entry was restated on 2026-12-24; until then it was for one Brownian motion, its
null-augmented filtration and coefficients with continuous paths. Blueprint:
`thm:ito-process-local-martingale-iff-zero-drift` tagged; it replaces
`thm:local-martingale-iff-zero-drift` in the `uses` of `thm:hjm-drift-condition`. An infinite
horizon, for a process without drift, is `MathFinLib.HasItoDifferential.isLocalMartingale` in the
same module.

### Gaussian exercise tilt and two-factor bond pricing (2026-12-10)

`mf-two-correlated-gaussian-drivers` exports a static Gaussian exercise tilt and two bond
pricing identities. The weight in `GaussianExerciseTilt.lean` is normalized under independent
standard normal drivers. Its exercise probability is `Φ(bsd2 + σ₂ρ√T)`. The weight describes a
change of Gaussian law. A bond paying one at its maturity produces a forward measure through
the normalized reciprocal of the reference bank account at that maturity.

`TwoFactorShortRate.lean` uses the Wiener representation of the integrated two-factor rate.
The Gaussian exponential moment gives the zero-coupon price, with correlation entering through
the cross inner product of the Vasicek kernels. `value_fixedFlows_twoFactor` prices scheduled
coupon cash flows using that zero curve. Exponential-affine factorization and the product split
at zero correlation are companion results in the module.

### Feynman–Kac for diffusions and for the Heston state (2026-12-10)

The first versions of `sc-feynman-kac-variable-coefficient`, `sc-feynman-kac-sde-solution` and
`sc-feynman-kac-heston`, for bounded solutions of the equation and a constant rate. They are cases of
one theorem since 2026-12-24; see the section on stochastic differential equations above. Issue #24.

### Merton's credit spread; the Vasicek loss law and large-pool tranche legs; the CIR forward curve; the CMS adjustment (2026-12-10)

Seven entries added, all `full`: `mf-merton-credit-spread`, `mf-lhp-loss-distribution`,
`mf-lhp-tranche-leg-value`, `mf-lhp-tranche-loss-limit-recovery`, `mf-cir-forward-curve`,
`mf-change-of-numeraire-between-numeraires` and `mf-contract-cms-convexity-adjustment-linear-tsr`.

`Models/Credit/MertonSpread.lean`: the market price of `defaultableZCB` under the Girsanov pricing
measure is `mertonDebtValue = F e^{−rT} Φ(d₂) + V₀ Φ(−d₁)` (the riskless value less the
Black–Scholes put), the credit spread `−(1/T) log (D/(F e^{−rT}))` is
`−(1/T) log (Φ(d₂) + (V₀ e^{rT}/F) Φ(−d₁))` and is nonnegative
(`Merton.creditSpread_defaultableZCB`). Default at the maturity only, as in `merton_market`.

`Risk/Credit/VasicekIRB.lean`, `TrancheLeg.lean`, `TrancheLoss.lean`: the large-pool loss `p(F)` has
the distribution function `Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)` for `0 < ρ < 1`
(`measureReal_oneFactorPD_le`); the tranche leg on a deterministic curve is the discount factor
times the bivariate normal closed form (`value_trancheLeg_oneFactorPD`); at a common recovery
`R < 1` the tranche `[a, d]` of the loss `(1 − R)·p(F)` is the tranche `[a/(1 − R), d/(1 − R)]` of
`p(F)` (`tranchePayoff_mul`), so the closed form and the finite-pool limit hold at the rescaled
tranche for `d < 1 − R` (`tendsto_integral_tranchePayoff_oneFactorLossFraction_recovery`). The
exact law of the finite-pool loss is in `Risk/Credit/FinitePool.lean`; its weak convergence to the
Vasicek law is not stated (the convergence of the loss fraction is almost sure); random recovery is not covered. The
tranche part of #97 is not what the contributor PR #741 proves (that is the uniqueness of the loss
law from the strip); the two are independent.

`Models/Rates/CIRRiccati.lean`: `cirBondFormula = exp(A − B r₀)` and the forward curve
`f(0, T) = −∂_T log P(0, T) = κθ B(T) + (1 − κB(T) − ½σ²B(T)²) r₀` for `σ ≠ 0`
(`hasDerivAt_neg_log_cirBondFormula`), by `rate_eq_neg_log_deriv`. The derivation of the loadings
through the linear equation for `u` is not carried out: `B = (2/σ²)·u'/u` needs `σ ≠ 0`, while
`hasDerivAt_cirBondB` holds at `σ = 0`, and a proof of the same Riccati equations through `u`
would restate statements the library already proves.

`Pricing/Numeraire.lean`, `Models/Rates/CMSAdjustment.lean`: the numéraire measure of `Q^{N₁}` with
`N₁` in the reference seat is that of `N₂` (`numeraireMeasure_numeraireMeasure`), with the price
invariance between the two (`changeOfNumeraire_numeraireMeasure`). With the annuity and the
`Tₚ`-bond, and the bond's measure identified with the library's `Tₚ`-forward measure on
`𝓕 T₀`-measurable payoffs (`integral_payDateMeasure_eq_forwardMeasure`), the CMS convexity
adjustment is `(A(0)/P(0, Tₚ))·Cov^A(S, P(T₀, Tₚ)/A(T₀))`
(`SwapModel.cms_adjustment_eq_covariance`), and in the linear terminal swap-rate model
`P(T₀, Tₚ)/A(T₀) = a + βS` (a hypothesis, not derived from a term-structure model) it is
`(A(0)β/P(0, Tₚ))·Var^A(S)`, nonnegative for `β ≥ 0` (`SwapModel.cms_adjustment_linear`). The
Hull–White form of the adjustment is not proved.

### Snell envelope: optimal stopping, conditional attainment, largest optimal time (2026-12-10)

Three `full` entries in `stochastic_foundations.json`. `mf-snell-optimal-stopping` re-exports
`MathFinLib.snellEnvelope_optimalStopping` (the envelope is a supermartingale, the least dominating
one, `stoppingValue = 𝔼[U_0]`, attained at first contact; blueprint `thm:snell-envelope`).
`mf-snell-conditional-attainment` re-exports `exists_condExp_stoppedValue_eq_snellEnvelope`
(`MathFinLib/Probability/Discrete/SnellAttainment.lean`): at a stopping time `σ ≤ N` the first contact
`snellContactAfter` after `σ` is a stopping time with `𝔼[Z_τ | 𝓕_σ] = U_σ` a.s., so `U_σ` is the
maximum of the conditional expected rewards over stopping times in `[σ, N]`; the proof is the Doob
decomposition `U = M + A`, with `A` flat on the continuation region and optional sampling for `M`.
`mf-snell-largest-optimal-time` re-exports `snellLargestTime_stopping`,
`integral_stoppedValue_snellLargestTime` and `ae_le_snellLargestTime`: the first index at which the
compensator decreases is optimal, and every optimal stopping time is a.s. at most it. Not here:
the binomial-tree `snell` is bridged, not merged, with the general
envelope. The callable-bond and Bermudan-swaption values (issue #70) are the next section, on a
given filtration and reward; a short-rate model supplying them is not proved.

### Poisson superposition and thinning on the arrival-time constructions (2026-12-10)

`pp-thm-3.3.9` and `pp-thm-3.3.10` (`poisson_processes.json`) no longer state their theorems
through the assumption structures `SuperposedPoissonSpec` and `ThinnedPoissonSpec`, which are
retired with their snippets. 3.3.9 re-exports `PoissonSuperposition.map_add_count_eq_poissonMeasure`:
for two independent families of i.i.d. exponential interarrival times, the merged count at a time
`t ≥ 0` is `Poisson((r₁ + r₂)t)`. 3.3.10 re-exports the new
`PoissonThinning.thinned_streams_of_arrival_times`: the counts of the first `N t` i.i.d. marks in
`A` and in `Aᶜ` are independent with laws `Poisson(p r t)` and `Poisson((1 - p) r t)`. Both are the
time-`t` marginals from time `0`; the law of an increment `N_t - N_s` needs the increment law of the
arrival-time construction, which is not in the library, so the former increment form is not stated
and the entries say so. (Since 2026-12-25 it is, and both entries state their theorems for the
processes.)

### Callable bonds and Bermudan swaptions as exercise claims (2026-12-10)

Three `full` entries in `contracts.json`. `mf-exercise-claim-snell`
(`MathFinLib/Models/Rates/BermudanClaims.lean`): for contracts `c k` exercised at dates `e k`, the
stopping value over the rules on the schedule is the expectation at `0` of the Snell envelope of the
discounted reward (`bermudanValue_eq_integral_snellEnvelope`), attained, and at least every
European `Contract.value`. `mf-bermudan-swaption-snell`: the instance with the payer swaption
`payerSwaption` on the swap from `T k` at each exercise date. `mf-callable-bond-snell`: the issuer
minimises, `callableValue` is `-bermudanValue` of the claims scaled by `-1`, equal to minus the
expected Snell envelope of the negated cost and at most the straight bond priced off the zero
curve. Blueprint: `thm:bermudan-callable-snell` tagged, frontier node removed. Not here: a short-rate
lattice (Hull-White, Ho-Lee) supplying the filtration, the holder's value as a theorem
(straight bond less the call), and path-dependent call prices.

### Variance-optimal hedging in a finite-state market (2026-12-10)

One `full` entry in `no_arbitrage.json`, `mf-variance-optimal-hedge`:
`MathFinLib.existsUnique_isVarianceOptimal` and `MathFinLib.isVarianceOptimal_iff`
(`MathFinLib/Pricing/VarianceOptimalHedge.lean`) say that in a discrete market on a finite sample space
with full-support `P` and an equivalent martingale measure `Q`, every claim `X` has a unique pair
`(c, g)` of initial capital and attainable gain (`gainsSubspace`) minimising `𝔼_Q[(X - c - g)²]`,
and that a pair is optimal iff `g` is a gain, `c = 𝔼_Q[X]` and `X - c - g` is `Q`-orthogonal to
every gain. The Hilbert-space step is Mathlib's `Submodule.starProjection` in `L²(Q)` (the linear
map `toL2`); `isMin_integral_sq_iff` is the normal equations on functions, and
`integral_eq_zero_of_mem_gainsSubspace` (gains have `Q`-mean zero) makes the constants orthogonal to
the gains. `integral_sq_residual_eq` gives the error `Var_Q(X) - 𝔼_Q[g²]`. Blueprint:
`thm:variance-optimal-hedging`. This result uses one scalar asset and `Q` as the `L²` measure.
Uniqueness concerns the gain as a function on `Ω`. See [Brownian price portfolios](ftap.md#brownian-price-portfolios)
for the continuous-time result. Hedging under incomplete information is outside both statements.

### Default-time correlation, joint migration, exponential moments (2026-12-10)

Four entries added, all `full`: `mf-marshall-olkin-default-time-covariance`,
`mf-marshall-olkin-default-time-correlation`, `mf-creditmetrics-joint-migration-marginals` and
`mf-creditmetrics-joint-migration-closed-form`.

`Probability/Dependence/MarshallOlkin.lean`: for the common-shock default times
`X₁ = min(T₁, T₃)`, `X₂ = min(T₂, T₃)` the covariance is
`λ₃ / ((λ₁ + λ₃)(λ₂ + λ₃)(λ₁ + λ₂ + λ₃))` (`covariance_marshallOlkin`) and the correlation is
`λ₃ / (λ₁ + λ₂ + λ₃)` (`correlation_marshallOlkin`). The proof is Hoeffding's identity
`covariance_eq_integral_cdf`, a Fubini over the plane, and the explicit integrand
`marshallOlkin_cdf_sub_mul`, which the default-indicator covariance also uses. The first-to-default
survival and spreads were already proved; the clocks are independent exponentials.
`Probability/Laws/ExponentialMGF.lean` gains the mean `1/r` and the variance `1/r²` of
`expMeasure r` (`integral_id_expMeasure`, `variance_id_expMeasure`), from the derivatives of the
moment generating function.

`Risk/Credit/CreditMetrics.lean`: `jointMigration r P i k` is the matrix of joint migration
probabilities of two obligors with bivariate normal returns. Its row sums are the first obligor's
migration row (`sum_jointMigration_right`, for `r² ≤ 1`) and its column sums the second's
(`sum_jointMigration_left`), and for buckets whose four cumulative probabilities lie in `(0, 1)` its
entry is the four-term bivariate normal CDF difference (`jointMigration_eq_of_mem_Ioo`). The extreme
buckets (Default, top rating) are not given in closed form here; joint default was already proved.

`Risk/Credit/OneFactorCopula.lean`: the vector `(F, ε₁, …, εₙ)` of independent standard normals has
the law `stdNormalFactors n` (`hasLaw_factors_stdNormalFactors`), and the heterogeneous-threshold
joint default probability is `∫ ∏ᵢ Φ((cᵢ − √ρ x)/√(1 − ρ)) dN(0, 1)(x)`
(`oneFactor_measureReal_iInter_default_of_thresholds`, entry
`mf-one-factor-heterogeneous-thresholds`). Not done under #293: re-deriving `eq_bivariateNormalLaw`
from `IsGaussian.ext_covarianceBilinDual` (the existing characteristic-function proof stands), and
the weak-convergence and Heaviside upgrades of the large-pool limits.

### The model-free variance strip and the raw SVI slice (2026-12-10)

Two `full` entries; issues #103 and #105.

- **Model-free implied variance** (`jumps_and_variance_swaps.json`,
  `mf-model-free-variance-strip`; #103).
  `Market.IsPricingMeasure.integral_log_eq_strip`
  (`MathFinLib/Models/ModelFree/ModelFreeVariance.lean`): in a unit-numéraire market, with a positive
  asset of forward `F = E_Q[S_T]` and the `1/K²` strip of its put and call prices integrable,
  `log S_T` is integrable and `E_Q[log(F/S_T)] = ∫₀^F P/K² + ∫_F^∞ C/K²`. The pathwise identity
  `log s = log F + (s−F)/F − ∫₀^F (K−s)⁺/K² − ∫_F^∞ (s−K)⁺/K²` (`log_eq_strip`, on
  `carrMadan_log_spanning`) is integrated against the law of `S_T`: the market theorem is the
  instance at `κ = F` of the law-level `integral_log_eq_strip` (`Models/ModelFree/CarrMadanLaw.lean`),
  with unit numéraire tying the prices to the payoffs' expectations. The strip is integrable exactly
  when `log S_T` is (`integrable_log_iff_integrableOn_strip`). Blueprint `thm:model-free-variance` tagged. The form with
  numéraire `e^{rt}` is `integral_log_eq_strip_of_numeraire_exp`, of which this is the case `r = 0`.
  Not here: the Black–Scholes value `σ²T/2` of the strip is not derived from it.
- **Raw SVI slice** (`volatility_smile.json`, `mf-svi-slice-shape`; #105).
  `SVI.variance_nonneg_iff`, `SVI.convexOn_variance`, `SVI.tendsto_variance_div_abs_atTop`,
  `SVI.tendsto_variance_div_abs_atBot` (`MathFinLib/Models/ModelFree/SVI/Market/SliceShape.lean`): for
  `b ≥ 0`, `σ > 0`, `ρ² < 1` the variance is nonnegative everywhere iff
  `a + bσ√(1−ρ²) ≥ 0` (the minimum, attained), it is convex, and `w(k)/|k|` tends to `b(1+ρ)` at
  `+∞` and `b(1−ρ)` at `−∞` (the issue text has the two slopes swapped). The blueprint node
  `thm:smile-no-arbitrage` of the issue was already tagged (Roper's converse); no tag is added.
  Not here: no price, no butterfly or calendar condition (those are the other entries of the SVI
  tower and #318).
- **Lee's moment formula** (`volatility_smile.json`, `mf-lee-moment-formula`; #17).
  `Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope`
  (`MathFinLib/Models/ModelFree/LargeStrike/LeeMomentConverse.lean`): in a market with the
  money-market numéraire, a pricing measure `Q`, a nonnegative asset of price `S₀ > 0` and the
  implied volatility `I` of its calls at large strikes, if the moment set
  `{p > 0 : E_Q[S_T^{1+p}] < ∞}` is nonempty and bounded above with supremum `p̃`, then
  `limsup I(K)²T / (log(K/S₀) − rT) = ψ(p̃)`, `ψ(p) = 2 − 4(√(p²+p) − p)` (`leeSlope`). The upper
  bound is `eventually_impliedVol_sq_le_of_lt_sSup` (`LeeMomentMarket.lean`): Markov gives
  `C(K) ≤ A K^{−p}`, compared with the Black–Scholes call along `σ²T = βx`, whose exponent is the
  sharp lower bound `exists_exp_le_bsCallFormula_curve` (`LeeMomentFormula.lean`, from
  `mul_gaussianPDFReal_le_bsCallFormula_sharp`). The converse is `leeSlope_sSup_le_of_eventually_impliedVol_sq_le`:
  `bsCallFormula_curve_le` caps the call at `S exp(−x(2−β)²/(8β))` and `integrable_rpow_of_tail` (layer cake
  plus Markov on the call) turns a call price `O(K^{−q})` into finiteness of `E[S^{1+p}]` for
  `p < q`. Blueprint `thm:carr-lee-moment` tagged. Not here: `p̃ = ∞` (where `ψ → 0`), an empty
  moment set, and the left wing; the ratio's denominator is `log(K/F)` for the forward `F = S₀e^{rT}`.

### A jump-diffusion process with jump rate Λ > 0; Kou's jump law (2026-12-10)

Two entries added, both `full`: `mf-jump-diffusion-process-exists` and `mf-kou-jump-mgf-compensator`.

- `exists_jumpDiffusionProcess` (`Models/Jumps/JumpDiffusionLevy.lean`): for every drift, volatility,
  jump rate `Λ` (`Λ > 0` included) and jump law there is a probability space, a log-price process and
  a filtration for which the process is a `JumpDiffusionProcess`. The space is the path space
  `ℝ≥0 → ℝ`. The construction is the Kolmogorov extension of the finite-dimensional laws of a
  convolution semigroup (`IsConvolutionSemigroup`, `exists_hasIndepIncrements`,
  `Probability/Laws/ConvolutionSemigroup.lean`), the construction `BrownianMotion` uses for
  pre-Brownian motion with the covariance replaced by the semigroup: the law at the times `I` is the
  cumulative sum of independent increments `μ (levyGap I s)`, its characteristic function is a
  product (`charFunDual_levyFDD`), projectivity and the independence of increments follow from one
  lemma on products of characteristic functions over disjoint cells (`prod_charFun_cells`), and the
  jump-diffusion increment laws are a semigroup
  (`isConvolutionSemigroup_jumpDiffusionIncrementLaw`). Safe wording: "a Lévy process in law with
  the jump-diffusion's increments exists for every jump rate". Not covered: a càdlàg version of the
  process; none is needed by the library's statements, which hold for any process with the stated
  increments. The entries that assumed such a process now say it exists.
- `KouJumpDiffusion` (`Models/Jumps/KouJumpDiffusion.lean`): Kou's double-exponential jump law
  `kouJumpLaw p η₁ η₂` has the moment-generating function `p η₁/(η₁ − u) + (1 − p) η₂/(η₂ + u)` on
  `−η₂ < u < η₁`, the compensator `ζ = p η₁/(η₁ − 1) + (1 − p) η₂/(η₂ + 1) − 1` for `η₁ > 1`, and the
  discounted price of a jump-diffusion with these jumps is a martingale exactly at
  `b = r − σ²/2 − Λζ` (`JumpDiffusionProcess.martingale_iff_kou`); the Laplace exponent of the
  log-return is closed-form. Safe wording: "the jump law, its moment-generating function and the
  risk-neutral drift". Not covered: Kou's closed-form call price, a Poisson mixture whose terms
  involve the Hh function (#136). Blueprint: `thm:kou-jump-diffusion` stays a frontier node for the
  call price, with `core = ["mf-kou-jump-mgf-compensator"]` naming what is proved of it.

### The jump-diffusion law layer: realized-variance fluctuation, Carr–Madan under the law (2026-12-10)

Three entries added, all `full`: `mf-jump-diffusion-realized-variance-fluctuation`,
`mf-carr-madan-log-contract-law` and `mf-carr-madan-log-contract-jump-diffusion`.

- The variance of the realized variance (`JumpDiffusionProcess.variance_sum_sq_increment_equipartition`,
  `tendsto_variance_sum_sq_increment_equipartition`): along `n + 1` equal steps of `[0, T]` it is
  `n + 1` times `Var[Y²]` for the log-return `Y` over one step, and tends to `Λ𝔼[J⁴]T`. The cumulants
  of the log-return are the Laplace exponent's times `τ`, `κ₃ = Λ𝔼[J³]` and `κ₄ = Λ𝔼[J⁴]`
  (`iteratedDeriv_three_jumpDiffusionExponent_zero`, `iteratedDeriv_four_jumpDiffusionExponent_zero`),
  the moments follow from the cumulants (`integral_pow_succ_eq_sum_iteratedDeriv_cgf`), and
  `variance_sq_jumpDiffusionIncrementLaw` gives `κ₄τ + (4κ₁κ₃ + 2κ₂²)τ² + 4κ₁²κ₂τ³`. Safe wording:
  "with jumps the variance of the realized variance does not vanish in the limit". Not covered: the
  convergence in law of the realized variance to the random quadratic variation.
- The Carr–Madan replication of the log contract against a law on `(0, ∞)`
  (`integral_log_eq_strip`, `Models/ModelFree/CarrMadanLaw.lean`): for a law with integrable `id`
  and the `K⁻²`-weighted strips of its expected put and call payoffs integrable, `log` is
  integrable and its mean is `log κ + κ⁻¹(𝔼[S] − κ)` minus the put strip over `(0, κ]` and the call
  strip over `(κ, ∞)`, with no hypothesis on the strikes' tails; it extends `carrMadan_log_spanning`
  from a compact strike range, and `integrable_log_iff_integrableOn_strip` says the strips are
  integrable exactly when `log` is. It is the one law-level statement: the market theorem
  `Market.IsPricingMeasure.integral_log_eq_strip` (`Models/ModelFree/ModelFreeVariance.lean`, the
  law of `S_T` under `Q` at `κ = F`, unit numéraire) and the jump-diffusion price law
  `integral_log_eq_strip_jumpDiffusion` (`Models/Jumps/JumpDiffusionCarrMadan.lean`) are its
  instances. The jump-diffusion statement is in prices of `JumpDiffusion.market` under the reference
  law (`jumpDiffusionPutPrice`, `jumpDiffusionCallPrice`: they are
  the price functions), times `e^{rτ}`, so it rests on the pricing functional. Safe wording: "the
  log contract of a jump-diffusion is cash, a forward and a strip of options over all strikes".
  For a general `Market` with numéraire `e^{rt}` the strip is
  `integral_log_eq_strip_of_numeraire_exp`, and in the jump-diffusion market it quotes
  `σ² + 2ΛE[e^J − 1 − J]` (`JumpDiffusion.varianceSwap_strip`). Not covered: that the quote is the
  fair strike of realized variance along a price path.
- `lintegral_mertonTerminalPDF_eq_one` is stated for any rate `r` and any expected jump count `ℓ`
  (`mf-merton-price-law` restates it at `r = b + σ²/2 + Λk`, `ℓ = Λτ`).
- Not done on #304: one time type across the lognormal and Merton density lemmas. The density
  formulas and the nonnegativity lemmas take a real time `T`, while the lemmas relating them to the
  log-return law take `τ : ℝ≥0` and coerce; unifying them moves the formulas' time type in
  `BreedenLitzenberger`, `MertonStrikeGreeks`, `StrikeGreeks`, `LSVLeverage` and their entries.

### Margrabe under the S²-numéraire measure, the chooser's Markov step, Stulz for every strike (2026-12-10)

Four `full` entries in `exotic_options.json`. `mf-margrabe-numeraire-measure`:
`MathFinLib.margrabe_exchange_price_numeraire` (`Models/BlackScholes/MargrabeGrounding.lean`) says that
in the two-GBM model the measure `numeraireMeasure P e^{rT} S²_T 1 S²₀` is an equivalent probability
measure and `S²₀·𝔼[max(S¹_T/S²_T − 1, 0)]` under it is Margrabe's price. For this,
`exchangeOption_numeraire_price` was generalised from the bank account `B ≡ 1` to a reference
numéraire `B` (`S²₀·𝔼^{Q^(S²)}[max(S¹/S²−1,0)] = B₀·𝔼^Q[max(S¹−S²,0)/B_T]`); the entry
`mf-exchange-numeraire` restates it. `mf-chooser-brownian-markov`: `MathFinLib.integral_chooser_brownian`
(`Models/BlackScholes/ChooserMarkov.lean`) writes the chooser as the call payoff on `{P_t ≤ C_t}` and
the put payoff off it, on a filtered Brownian motion, and proves its discounted mean is
`chooserPrice`. The conditional values of call and put given `𝓕_t` come from
`condExp_call_eq_bsCallFormula`/`condExp_put_eq_bsPut`; the `𝓕_t`-measurable choice is handled by the new tower
lemma `integral_indicator_add_indicator_compl_condExp` (`Probability/Martingales/MartingaleSetIntegral.lean`).
`mf-chooser-price-bs`, which assumes that step, keeps its statement. `mf-stulz-call-max-expected-payoff`:
`MathFinLib.stulz_call_max_price` (`Models/BlackScholes/StulzDerivation.lean`) proves
`𝔼[e^{−rT}(max(S¹_T, S²_T) − K)⁺] = stulzCallMax S¹₀ S²₀ K r r r σ₁ σ₂ ρ T` for `K > 0`, from the Esscher shift of the
standard bivariate normal law (`integral_esscher_bivariateNormalLaw`) and quadrants of unit-variance linear forms
(`real_quadrant_bivariateNormalLaw`). Blueprint: `thm:margrabe-numeraire` tagged and removed from the frontier;
`mf-stulz-call-min-expected-payoff` (`stulz_call_min_price`) gives the call on the minimum by `(min − K)⁺ = (a − K)⁺ + (b − K)⁺ − (max − K)⁺`.
`thm:two-asset-option-formulas` stays in the frontier, since the correlated Heynen–Kat case still needs a joint law for a terminal value and a running extremum.
Not here: equal costs of carry `b = r` only, spread volatility `> 0` (at `ρ = 1`, `σ₁ = σ₂` the closed form divides by zero), the bank account deterministic.

### Transient-impact propagator (2026-12-10)

`mf-propagator-no-manipulation` (`MathFinLib/Markets/Execution/PropagatorNoManipulation.lean`): for
linear transient impact with decay kernel `G` and finitely many distinct trading times, the cost of
a schedule above the unaffected price (each trade executed at the impact of the earlier trades plus
half its own instantaneous impact `G 0 · xᵢ / 2`) equals `½ x ⬝ᵥ Γ x`, `Γᵢⱼ = G |tᵢ - tⱼ|`
(`impactCost_eq_half_quadForm`), so every schedule has nonnegative cost iff every such `Γ` is
`Matrix.PosSemidef` (`noPriceManipulation_iff_posSemidef`). The exponential kernel `exp (-ρ s)`,
`ρ ≥ 0`, is positive semidefinite (`posSemidef_propagatorMatrix_exp`), and the nonincreasing kernel
`1_{[0,1]}` admits a round trip of three trades with cost `-1`
(`not_noRoundTripManipulation_indicator`). Blueprint: `thm:propagator-no-arbitrage` tagged. Not
here: the continuous-time Bochner form, the Alfonsi–Schied theorem that a nonincreasing convex
kernel admits no transaction-triggered manipulation, and the nonlinear and cross-impact cases of
issue #176. Positive semidefiniteness is shown equivalent to nonnegative cost of every schedule,
not of round trips only.

### The running minimum with drift, Black–Cox first passage, liquidation before maturity (2026-12-10)

The joint reflection identity `IsBrownianReal.reflection_inter_lt`,
`P(∃ s ≤ t, a ≤ B_s, B_t < x) = P(B_t > 2a − x)` for `a > 0`, `x ≤ a`
(`bm-joint-reflection-identity`), replaces the two grid inequalities of the reflection principle by
the same inequalities with the endpoint carried along; `reflection_principle`
(`bm-thm-5.1.7`) is its case `x = a`. On top of it, `IsBrownianReal.withDensity_exp_exists_ge`
gives the probability that a Brownian motion tilted by `exp(ν Y_T − ν²T/2)` reaches a level, and the
constant-θ Girsanov driver (`isBrownianReal_girsanovDriver`, `withDensity_exp_constGirsanovMeasure`)
turns it into the law of the running minimum of `m s + σ B_s`:
`P(∃ s ≤ T, m s + σ B_s ≤ −b) = Φ((−b − mT)/(σ√T)) + e^{−2mb/σ²}·Φ((−b + mT)/(σ√T))`
(`mf-bs-running-minimum-drift`; the strict event has the same probability). The Black–Cox default
probability of a geometric Brownian firm value against a barrier `K e^{γ s}` is then
`blackCoxPD = kmvPD + barrierReflection · Φ(d₂′)` (`mf-black-cox-first-passage-default`,
blueprint `thm:black-cox-default`), and the probability that an Aave single-asset health factor
falls below `1` before `T` is `blackCoxPD` with barrier `(B + F)/LT`
(`mf-aave-health-factor-first-passage-liquidation-probability`, blueprint
`thm:liquidation-first-passage`; the Dai vault version is `prob_exists_isLiquidatable_eq_blackCoxPD`
without a corpus entry). Not here: the density of the pair (running maximum, endpoint), the
density of the first-passage time, bond and equity values under the Black–Cox barrier, the
multi-asset health factor, and a debt that accrues inside the horizon in the liquidation corollaries
(the exponential barrier is in `prob_exists_pathAssets_le_eq_blackCoxPD`).
Down-and-out and lookback prices (#52, #54) are not delivered by this: they need the law of the
minimum under the pricing measure integrated against a payoff.

### The Black–Cox default time (2026-12-12)

Mathlib's `hittingAfter_le_iff` asks for a well-founded order on time, which `ℝ≥0` is not. For a
closed set and a process with continuous paths the hitting time is attained instead
(`hittingAfter_le_iff_of_isClosed`), it is a stopping time for any filtration, with no
right-continuity (`isStoppingTime_hittingAfter_of_isClosed`), and with paths continuous only almost
surely its `≤` events are null-measurable (`nullMeasurableSet_hittingAfter_le`); the exit time of
the localization toolkit is now the case `{x : N ≤ |x|}`. The Black–Cox default time
`blackCoxDefaultTime`, the infimum of the times when the firm value is at or below `K e^{γ s}`
(`⊤` if there are none; the first such time on continuous paths that reach the barrier), is a
stopping time when every path of `B` is continuous, `P(τ ≤ T) = blackCoxPD` and the survival
probability is `P(T < τ) = 1 − blackCoxPD` (`mf-black-cox-default-time-law`). Not here: the
density of `τ`, and bond and equity values priced on `τ`.

### Poisson interarrival times are iid exponential (2026-12-10)

`pp-prop-3.3.6` moves from `reduced_core` to `full`. It was the first-arrival form on a structure that
carried the first arrival time as a field. It is now `MathFinLib.IsPoissonProcess.interarrival_iid`
(`MathFinLib/Probability/Jumps/PoissonInterarrivalIID.lean`): for `IsPoissonProcess N rate μ`, the
library's one Poisson-process object (`MathFinLib/Probability/Jumps/PoissonArrivals.lean`: `N 0 = 0`,
nondecreasing right-continuous integer paths, Mathlib's `HasIndepIncrements`, and
`N t - N s ~ Poisson(rate (t - s))`), and `0 < rate`, the interarrival times
`T_k = S_{k+1} - S_k` of the arrival times `S_k = inf {t | N_t >= k}` are independent and each
`Exp(rate)`. The proof identifies the law of `(S_1, ..., S_n)` with the law of the partial sums of
`n` iid `Exp(rate)` variables on every box of separated windows `(a_i, b_i]`: on the process side,
`measure_arrivalVector_windowBox` multiplies the Poisson probabilities of the increments through
`indep_increment_natural`, and on the exponential side `pi_expMeasure_cumsum_windowBox`
(`Laws/ExpPartialSums.lean`) peels off the last variable and cancels the exponential density against
the tilt. Such boxes determine a law carried by the arrival cone (`Laws/ArrivalCone.lean`), and the
inverse of the partial-sum matrix returns the interarrival vector. No strong Markov property and no
joint density is used. Unit jumps and finiteness of the arrival times are not hypotheses; the cone
mass on the exponential side gives them. Scope: the arrival times are read through `ENNReal.toReal`
(junk `0` on the null event of an infinite arrival time), so the statement is about those real
differences. Blueprint: `thm:poisson-interarrival-iid`
tagged, frontier entry removed.

### Markowitz, tangent portfolio, CAPM and Kyle: random-returns forms on the blueprint (2026-12-10)

Retiring `portfolioVarN` for Mathlib's quadratic form `w ⬝ᵥ (Σ *ᵥ w)` left the Markowitz cluster
and the CAPM node off the program tree: the deterministic theorems no longer touched
`def:portfolio-variance`. The blueprint tags move to the random-returns forms, which use it
(`dotProduct_mulVec_covariance_eq_variance`), and the deterministic forms stay as what they call.
`thm:markowitz-lagrangian` is now `variance_le_of_lagrangian_FOC` (`thm:kkt-sufficiency` joins
through the KKT sufficiency its proof reaches), `thm:markowitz-kkt-necessity` is the new
`lagrangian_FOC_of_variance_isMin`, `thm:tangent-portfolio-efficient` the new
`isTangentPortfolioN_covariance_and_variance_le` (`variance_le_of_lagrangian_FOC` with multipliers
`(-λ r_f, λ)`), and `thm:capm-equilibrium` the new `capm_from_market_equilibrium_covariance`
(`CAPM_from_market_equilibrium` for the covariance matrix, with `β_i = Cov(R_i, R_M) / Var(R_M)`;
`mulVec_covariance_eq_covariance` moved from `StochasticDiscountFactor.lean` to
`CovariancePSD.lean` for it). New corpus entries: `mf-markowitz-lagrangian-necessary-random-returns`,
`mf-tangent-portfolio-random-returns`, `mf-capm-equilibrium-random-returns`. Scope as in the
deterministic entries: the means are given numbers, the tangency condition of the CAPM entry is a
hypothesis, long-only constraints are not covered.

`thm:propagator-no-arbitrage` joins `thm:kyle-equilibrium` through the new bridge
`kyleEquilibrium_noPriceManipulation` (`MathFinLib/Markets/Microstructure/KylePropagator.lean`,
node `thm:kyle-permanent-impact-no-manipulation`, entry `mf-kyle-permanent-impact-no-manipulation`).
The constant propagator `G ≡ c` is manipulation-free iff `c ≥ 0` (`noPriceManipulation_const_iff`),
and the one-period Kyle equilibrium has `p y = m + λ y` with `λ = τ/(2σ) > 0`. Kyle's
one-period slope, read as a constant (permanent) propagator kernel, is manipulation-free; that
reading is an interpretation, not a theorem, and it is not made for the model with several auctions
(`thm:kyle-sequential`), whose slope depends on the auction. `thm:compound-exchange-rate-bridge` has no honest bridge: the cToken exchange rate is
compared in prose to the money-market account, but no tagged declaration of the library states a
price in a market with that numéraire that the exchange rate is an instance of, so it stays apart.

### One knot structure for the spline, the interpolant and the quotes (2026-12-11)

Refactor, no corpus growth (the four affected snippets restate the same claims; no other
benchmark file is touched). New module `MathFinLib/Models/ModelFree/Knots.lean`: `MathFinLib.Knots n`
carries the nodes, the values carried at them and `StrictMonoOn node (Set.Iic n)`, with the
count as its type parameter; `Knots.restrict` keeps the node and value functions while
shrinking the monotonicity.

- `CubicSplineSmile.lean`: the knot-consuming theorems (`gap_pos`, `momentMatrix_dominant`,
  `momentMatrix_invertible`, `exists_unique_moments`, `momentMatrix_mulVec_eq_iff`,
  `exists_unique_natural_spline_moments`) take `q : Knots n` and are stated over
  `q.node`/`q.value`; the pillar-interpolation SVI bridge carries the sampling as a
  hypothesis (`q.value j = SVI.variance p (q.node j)`), so the values are load-bearing
  there; the moments-uniqueness SVI bridge takes the knots alone. The per-piece
  derivative facts and the weight algebra keep their function signatures (they need only
  gap positivity). Definitions unchanged.
- `CallPriceInterpolation.lean`: `IsArbitrageFreeQuotes q` keeps only the two price-shape
  fields; the strikes' strict monotonicity is the structure's `node_mono`. The private
  induction carries the knots with the segment count. The four public interpolant theorems
  are stated over `q`; `isArbitrageFreeQuotes_of_isNormalizedCallPrice` takes the sampling
  as a hypothesis; `callPriceExtension` takes the knots;
  `exists_market_of_isArbitrageFreeQuotes` (the `thm:quotes-market-realisation` node) is
  unchanged in content, stated in the knots' terms.
- Corpus snippets updated: `mf-cubic-spline-moments-unique`,
  `mf-natural-cubic-spline-exists-unique`, `mf-piecewise-linear-arbitrage-free-interpolation`
  (their wrappers construct the structure inline from a node function, a value function and
  a monotonicity hypothesis), `mf-quotes-market-realisation`
  (restated in the knots' terms). All four compile standalone.

### Population Longstaff-Schwartz convergence (2026-12-10)

One `full` entry, `mf-longstaff-schwartz-population`, in
`MathFinLib/Probability/Discrete/LongstaffSchwartz.lean`. On a filtered probability space,
for adapted square-integrable discounted rewards and a fixed finite horizon, nested
finite-dimensional all-path regression spaces measurable at each decision date yield stopping
rules whose expected payoffs converge to the existing `stoppingValue`, provided their closed
spans contain the exact Snell continuation values. Density in each date's full measurable
L2 space suffices.
The constructed stopping rule has a square-integrable realized payoff; the tower and
projection identities show that regressing the future conditional policy value gives the
same fitted continuation as regressing its realized stopped payoff.
Conditional policy values converge in L2; stopping-time or realized-payoff convergence is
not claimed. Empirical least squares, simulated-path convergence, the in-the-money variant,
and a derived Markov-state instance remain open under issue 616.

### The n-piece GSR volatility: the forward-measure law and the bond put (2026-12-14)

One `full` entry, `mf-gsr-n-piece-forward-measure-short-rate`, in
`MathFinLib/Models/Rates/GSRPiecewiseVolN.lean`. For a volatility piecewise constant over a
breakpoint list (`GsrVolSpec`: the `n` pieces pair with `n − 1` strictly increasing breakpoints),
the n-piece short rate under the `t`-forward measure of the bank account
`exp(∫₀ᵗ r)` (`gsrShortRateN_hasLaw_forwardMeasure`) stays Gaussian with the same variance
`gsrShortRateVN κ t 0 σ ts` and the mean shifted by minus the covariance with `∫₀ᵗ r`, through
`hasLaw_forwardMeasure_wienerIntegralLp` at the n-piece kernels. The same module carries the
variance integrals as closed forms, both from one induction over the breakpoints
(`integral_sq_gsrSigmaN_mul`, for any continuous kernel whose square has a known antiderivative;
`gsrKernelN_integral_sq_Ioc_eq` and `gsrShortKernelN_integral_sq_eq` are its instances), the bond
price at `0` and at `t` (`gsrBondPriceN_eq`, `bondPrice_gsrN`), and the
bond put (`value_bondPut_gsrN`, for positive breakpoints and a nonzero first piece). Breakpoints
beyond the maturity are allowed, so one volatility curve prices the bonds of every maturity. At one
breakpoint `T*` the n-piece volatility, kernels, variances, integrated rate and short rate are
proved equal to the two-piece ones of `GSRPiecewiseVol.lean` and `GSRBondPriceAt.lean`. The bond
variance needs `T* ≤ T` (`gsrBondVN_two`) and the short-rate variance `0 ≤ T*` and `0 ≤ t`
(`gsrShortRateVN_two`). No such equality is stated for the bond-price coefficient.

Not proved: the piecewise-κ model (mean reversion stays constant). `gsrShortRateN` and
`gsrIntegratedRateN` are defined by their Wiener representations; that they solve the short-rate
SDE, and the integral relation between them, are cited, not proved. The corpus counts
move from 111 to 112 theorems in `benchmarks/interest_rates.json`.

### Martingales import decoupling (2026-12-14)

`Probability/Martingales/` keeps no import of the Itô development it does not use.
`tendsto_sum_mul_driftPath_sub` moved from `Probability/Martingales/DriftPath.lean` back to
`Probability/Brownian/Ito/AdaptedDrift.lean`, whose namespace it shares and where all four of
its consumers live; statement and proof are unchanged. `DriftUniqueness.lean` no longer imports
`ItoIntegralProcessGeneral`. It now imports the focused `TimeMeasureIntegral.lean`, which
contains the common change of variables between `timeMeasure` and real interval integrals.
The Itô, HJM, and drift-uniqueness statements use that proof. HJM now calls
`ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral` directly. The public theorem
`timeMeasure_Ioc_eq_interval`, now in the namespace `ItoIntegralL2`, keeps its statement.
What still separates the folder from
importing nothing from `Probability/Brownian/`: `LevyQuadraticSums` (UnifPart),
`PointwiseBracket` (BrownianMartingale, ItoIntegralAgainstMartingale, CommonL2),
`LevyExpMartingale` (ExpMartingaleQBrownian), `FiniteVariationLocalMartingale` (ExitTime), and
the home of `timeMeasure` itself (`Brownian/Ito/IntegralBase.lean`), which `driftPath`
integrates against.

### Empirical Longstaff-Schwartz regression at one decision date (2026-12-14)

One `full` entry, `mf-longstaff-schwartz-empirical`, in
`MathFinLib/Probability/Discrete/LongstaffSchwartz/Empirical.lean`. For a finite basis of
square-integrable basis functions on the path space and an i.i.d. ensemble of paths drawn
from the population measure, the sample Gram matrix and cross vector converge entrywise
almost surely to their population counterparts
(`LongstaffSchwartz.gramEmp_crossEmp_tendsto_ae`); when the population Gram matrix is
invertible, the empirical least-squares coefficients converge almost surely to the population
normal-equation coefficients (`LongstaffSchwartz.coefficientsEmp_tendsto_ae`); the population
fit is the `L2` projection of the target onto the span of the basis
(`LongstaffSchwartz.fitted_coefficientsP_eq_starProjection`); and the fitted value built from
the empirical coefficients converges in `L2` almost surely to the fitted value built from the
population coefficients, and, when the basis functions are measurable at the decision date,
to the `LongstaffSchwartz.regression` object the policy recursion consumes
(`LongstaffSchwartz.fittedEmp_eLpNorm_tendsto_ae`,
`LongstaffSchwartz.regressionEmp_eLpNorm_tendsto_ae`; the latter needs the finite-measure
hypothesis the statement carries).
The statement is one decision date: the backward coupling of sample errors across dates,
regression on in-the-money paths only, the joint limit in the basis size, stopping-time or
payoff convergence and a concrete Markov-state instance are not proved and stay open under
the `thm:longstaff-schwartz` frontier node. The entry adds one result and one `full` result
to the corpus.

### Uniswap v3 fee growth: tick bookkeeping and the priced fee claim (2026-12-19)

One `full` entry, `mf-v3-fee-growth`, in `MathFinLib/Markets/DeFi/V3FeeGrowth.lean`. The entry
adds one result and one `full` result to the corpus. Fee
growth is a per-unit-of-liquidity quantity; each tick stores the growth on one side of it,
and the whitepaper's equations read the position's uncollected fees off two stored values
and the current tick. The module proves the printed reading (eqs. 6.17-6.19:
`feeAbove`, `feeBelow`, `feeGrowthInside`, and the in-range identity
`feeGrowthInside_eq_outside_sub` — no tick outside the two boundary ticks enters), the
crossing flip (eq. 6.20: `flipOutside`), and that the bookkeeping is correct: over a run of
events each accruing at the current tick's cell or crossing one adjacent tick, the stored
values always equal the fees accrued on the side of
the tick away from the current price (`FarSide` invariant, `V3FeeState.fresh` starts in it,
every run preserves it), so the eq. 6.19 formula equals the fees accrued at ticks inside
the range wherever the current tick is, and the per-unit-of-liquidity collection of
eq. 6.28 holds over any run (`uncollectedFees_eq`; `farSide_fresh` and `farSide_run`
supply its hypothesis). The value side composes with
the priced substrate: adjacent equal-liquidity ranges merge (`v3PositionValue_merge`) and a
ladder of boundaries telescopes (`v3PositionValue_ladder`), and paying the position
`lpPayoff L a b T` together with its uncollected fee `f` at `T` is priced additively —
position price plus `f` times the discounted unit claim, under any measure with both legs
integrable (`price_lpPayoff_add_feeClaim`, composing with `price_lpPayoff`). The fee is already
accrued and held in the token that prices are quoted in. Fees in the other token are not priced.
Scope: the crossing flip and invariant are proved for the discrete event model above; the
protocol's tick-initialization value is modeled as the fresh pool, not derived from the
contract's storage layout; fees accrue at the current tick's cell only (a multi-tick swap
is a sequence of such events); no swap-execution dynamics, no oracle content, no withdrawal
mechanics.

### Repricing a futures curve with a time-dependent log spot level

The entry `mf-log-price-futures-calibration` proves two expectation identities for the model
in `MathFinLib/Models/Forwards/LogPriceFuturesCalibration.lean`. With a C¹ log futures curve
`L`, positive mean-reversion speed `a`, and volatility `s`, the spot at `T` has mean
`exp(L T)` under the supplied pre-Brownian probability measure and under its forward measure
with the flat-rate bank account `e^{ρt}` (`expectedSpot_eq_futures` and
`futures_repriced_by_forwardMeasure`).

The calibrated deterministic level is `L t − (s²/(4a))·(1 − e^{−2at})`. Its level ODE and
the identification with the deterministic part of the Wiener representation are companion
results. The Gaussian exponential moment cancels the variance adjustment. The forward-measure
identity uses `forwardMeasure_price`, the bridge at `thm:forward-measure`. The constant-forcing
model on `thm:schwartz-commodity-futures` gives the precedent. Hull’s Chapter 35 companion
slides give the log-price dynamics and the calibration target for a deterministic bank account.

### Exponential HJM volatility and affine bonds (issue 157)

The `full` entry `mf-hjm-vasicek-affine-bond` in `benchmarks/interest_rates.json` connects
[HJMExponential](../MathFinLib/Models/Rates/HJMExponential.lean) to the established
Hull–White and Vasicek bond prices. The input is an HJM model with volatility
`σ exp(−κ(u − s))`, positive mean reversion, the integrated HJM drift condition, and an
initial curve compatible with the short-rate forcing. For continuous forcing and Brownian
paths the diagonal forward admits the Hull–White rate as a modification satisfying the
integral short-rate equation.

At a fixed observation, joint measurability of the forward curve gives the Hull–White
conditional bond price. With constant forcing `θ(s) = κa` the price agrees with the
value of a zero-coupon contract in Vasicek restarted at the observed short rate.
The constant-volatility Ho–Lee case is in
[HJMHoLee](../MathFinLib/Models/Rates/HJMHoLee.lean).
Construction for an arbitrary initial curve is a separate problem.

### Key-rate interpolation

Huishu Xue's interpolation and flat extrapolation theorems describe the existing
`TenorGrid.piecewiseLinear` used for the bond-price sensitivities. With strictly
ordered tenors it interpolates neighboring rates and uses the endpoint rate on
each tail, including a one-tenor grid. The corpus checks all three formulas as
`mf-key-rate-grid-interpolation`.

### Gaussian inflation ratios and caplets

Huishu Xue's [Jarrow–Yildirim development](../MathFinLib/Models/Rates/JarrowYildirimVariance.lean)
prices the positive part of the gross index ratio minus a positive strike. The difference
between the two log-index loadings gives the Gaussian variance. Tilting by the nominal
payment discount shifts its mean by the covariance with the log account.
The corpus entry `mf-jy-gaussian-yoy-caplet` records this Gaussian-kernel price.

`JYDrivers` links the accumulated nominal and real accounts and the index path to the
Gaussian representation at each fixing. The construction from three independent
Brownian drivers uses a positive-semidefinite correlation matrix, including singular
matrices. `jyForward_condExp` gives the conditional index and bond-ratio identity for
positive discounts and integrable weighted payoffs.
[JarrowYildirimDrift](../MathFinLib/Models/Rates/JarrowYildirimDrift.lean) derives the
real-rate drift adjustment under the nominal measure on the finite horizon, given the
real-measure short-rate equation and its integrability. A common-filtration level
forward-index SDE with the combined variance identity remains in #605.

`JYDrivers.zcCaplet_eq_curves` identifies the factors in the zero-coupon caplet
formula with the two unit-payment contract values. The real discount uses the
exchange tilt. Positivity of both bonds follows from the Gaussian moments. This
completes `mf-jarrow-yildirim-zc-inflation-caplet` without assuming the forward
or the terminal law of the index.

### Contract prices and analytic formulas

The canonical Black–Scholes call and put value the same contracts used for parity, bounds,
hedging and implied-volatility inversion. The normalized Black call is shared between the
SVI surface and the tilted Dupire smile.
`MathFinLib.Models.LocalVol.SVIComparison` gives the equality of their density factors
where the variance, slope and curvature match. The jump-diffusion mixtures integrate that same
vanilla value at the adjusted spot, and the Merton market gives its Poisson-series formula
on the positive-parameter domain. The full-monitoring down-and-out price identifies
the image formula for constant dividend yield and a barrier at or below strike. For two
independent assets, the call and put with either upper or lower monitoring use
`knockOutValue_eq_heynenKatA`. Yang Ye's transcription of the Heynen–Kat formula factors at zero correlation.
The path proof factors the expectation using independence from the entire second
driver and identifies the survival probability via the drifted running minimum.
Shorter windows and nonzero correlation remain open for two assets. For one asset the window
`[0, t₁]` is priced by `price_exDividend_partialBarrierCall_of_isPricingMeasure`.

The expected-value actuarial loading has a contract link
(`expectedValuePremium_eq_value_scale`). Variance and standard-deviation loadings are
premium rules on a loss distribution. The standard-deviation rule need not be monotone
(`stdDevPrinciple_not_monotone`). A Uniswap v3 position value evaluated at a spot is
the terminal payoff of the LP contract. Its present value uses the pricing measure and
deflator, and the covered-call bound lifts to those values.

### Natural SVI and the SVI-JW butterfly fix

The `full` entry `mf-svi-jw-reparametrisation` contains two market realizations from
[NaturalJW](../MathFinLib/Models/ModelFree/SVI/Market/NaturalJW.lean).
The natural slice uses the raw parameters of Gatheral and Jacquier’s Lemma 3.1. The entry
assumes the natural positive-variance gate, strike convexity and a right-wing slope below two.
The SVI-JW slice uses the fix in §5.1. Its positive variance follows from the parameter bounds
and `ssviVariance_min`. The market realization also assumes strike convexity and
`√(vt · t) · (pt + 2ψt) < 2`. Both results reuse the raw-SVI bridge at
`thm:svi-market-realisation` and value calls at maturity one in units of the forward.

The Lean module also establishes both directions of the natural/raw map and the SVI-JW round
trip at the fixed slice. The general SVI-JW-to-raw inverse in Lemma 3.2 remains open.

### The American call with a cash dividend: the ex-date threshold and Black's bound (2026-12-18)

One `full` entry, `mf-american-call-dividends`, in
`MathFinLib/Models/BlackScholes/American/AmericanCallDividends.lean`. In the Black–Scholes market
under its Girsanov pricing measure, for the exercise right of a call on a stock paying one cash
dividend `D` at the ex-date `t₁` (`dividendCallExercise`: the plain call payoff at `t ≤ t₁`,
the call at the strike shifted by `D · e^{r(t − t₁)}` after it, on the cum-dividend wealth), the
two candidate stopping values are the European call at the unshifted strike and the European
call at the shifted strike `K + D · e^{r(T − t₁)}`
(`expectedExercise_exDate_eq_bsCallFormula`, `expectedExercise_expiry_eq_bsCallFormula`); if
`D ≤ K(1 − e^{−r(T − t₁)})` — the dividend does not exceed the interest forgone on the strike —
stopping at the ex-date is worth at most waiting to the horizon
(`expectedExercise_exDate_le_expectedExercise_expiry`, from the monotonicity in maturity
of calls on the deflated-asset martingale); the maximum of the two European values — Black's
approximation — is at most the American price of the exercise right whenever the expected
exercise values are bounded above (`blackApproximation_le_americanPrice`), and under the
threshold the maximum collapses to the shifted-strike value
(`blackApproximation_eq_expiry_of_dividend_le_threshold`). The entry's snippet conjoins these
five results. The module also proves that after the ex-date the exercise right is statically
equivalent to `cumDividendCall` at the dividend grown to the exercise time
(`cumDividendCall_equiv_dividendCallExercise`). The entry adds one result and one `full` result to
the corpus. Not proved: the timing structure (that early exercise, if at all, happens only just
before the ex-date), which for `r ≥ 0` would follow from optional sampling of the deflated exercise
value on each side of the ex-date and for `r < 0` is false; and Black's printed escrowed-spot
substitution for the leg maturing at `T`, which prices the same forward but a different European
value than the exact shifted-strike price the lower bound uses.

### Proportional transaction costs and shadow prices on a finite space (2026-12-25)

Three `full` entries in `benchmarks/portfolio_and_performance.json`.

`mf-shadow-price-finite`, in `MathFinLib/Choice/Utility/ShadowPrice.lean`: on a finite probability
space, a consumption plan that is optimal with adapted bid and ask prices is optimal without spread
at some adapted price between them, and that price gives a consistent price system
(`exists_shadowPrice_of_qualification`). The utilities live on upper sets of consumption levels,
and either some plan consumes inside every domain or the optimal plan is at the bottom of every
domain. Two corollaries need no such hypothesis: utilities of nonnegative consumption, with a
positive bid at date 0 and nonnegative endowments (`exists_shadowPrice`), and a utility finite on
the whole line at the last date (`exists_shadowPrice_of_domain_eq_univ`).

`mf-shadow-price-finite-counterexample`, in `ShadowPriceCounterexample.lean`: without the
hypothesis the conclusion can fail. With `√(c − 1/2)` on `[1/2, ∞)` at date 0 there is an optimum and
no shadow price (`not_exists_shadowPrice`).

`mf-transaction-costs-only-restrict`, in `MathFinLib/Pricing/ProportionalCosts.lean`: in the market
with proportional costs in continuous time (`ProportionalCostMarket`), a strategy that is
self-financing with costs satisfies the budget without spread at every càdlàg price between bid and
ask, and its liquidation value is at most its value at that price
(`IsSelfFinancing.budget_of_mem_spread`, `liquidation_le`).

The blueprint node `thm:shadow-price-finite` was reworded: the condition on consumption is part of its
statement.

### The StableSwap invariant: unique positive total and its two limits (2026-12-25)

One `full` entry, `mf-stableswap-invariant`, in `MathFinLib/Markets/DeFi/StableSwap.lean`.
Egorov's StableSwap invariant `A·n^n·∑xᵢ + D = A·D·n^n + D^{n+1}/(n^n·∏xᵢ)` is transcribed
in the whitepaper's printed form (`stableswapResidual`, the balances in its equal-price
units), and the two limits it states are proved exactly. For positive balances and `A ≥ 0`
the equation has at most one positive solution in `D` (`stableswap_root_unique`; an identity
cancels the equation's linear part against the difference of powers) and has one
(`stableswap_root_exists`; explicit at `A = 0`, the intermediate value theorem at `A > 0`).
At `A = 0` the equation is `D^n = n^n·∏xᵢ`, the whitepaper's constant-product limit
(`stableswap_zero_root_eq`); at two tokens the total is
`D = 2 · constantMeanInvariant ![x, y] ![1/2, 1/2]`
(`stableswap_two_zero_eq_constantMean`, the library's constant-mean invariant whose square is
the constant product), and the library's constant-product swap keeps the point on the same
`A = 0` surface (`stableswap_two_zero_swap_preserves`) — the bridge to the constant-product
pool. For `A > 0` the root's deviation from the constant-sum value `∑xᵢ` is exactly
`(D^{n+1}/(n^n·∏xᵢ) − D)/(A·n^n)` (`stableswap_sum_deviation`). For every `A ≥ 0` the root lies
between the two limits, `n^n·∏xᵢ ≤ D^n` and `D ≤ ∑xᵢ` (`stableswap_root_mem_limits`), so for
`A > 0` the deviation is nonnegative and at most `(∑xᵢ)^{n+1}/(n^n·∏xᵢ)` over `A·n^n`
(`stableswap_sum_deviation_le`): the whitepaper's constant-sum limit.

Not proved: the whitepaper's iterative solution for `D` (its convergence is reported
empirically there; uniqueness and existence here make the value it hunts well defined), the
whitepaper's fixed per-trade fee (it prints no fee formula), and the marginal-price formula
of the invariant surface, which needs the implicit differentiation of the level set and is
left as future work.

## History

Per-pass session logs and the pre-2026-05 hybrid-backend validation records
were removed from this file on 2026-05-30, when the SymPy and Isabelle backends
were stripped (the project is Lean-only). They remain in git history. The
2026-05-29 honesty re-audit — the basis for the current counts above — is also
recorded in `docs/archive/deep-review-2026-05-29.md`.

### Forward LIBOR under the payment-date measure

The `full` entry `mf-libor-payment-martingale` in `benchmarks/interest_rates.json` proves
the single-period result in [LiborMartingale](../MathFinLib/Models/Rates/LiborMartingale.lean).
The two bond prices use the same discount process. Conditional payment discounts are positive
almost surely before fixing, and the payment discount times the rate is integrable at each
observation. The rate stays constant after fixing. For a `BondModel` with an adapted fixing
discount, `condExp_libor_forward` identifies this process with the conditional mean of the
caplet fixing.

Given an exponential Wiener fixing under the payment measure, `forwardLibor_wiener`
recovers every earlier observation in the natural filtration by truncating the kernel.
`BondModel.caplet_wiener` derives the Black formula with the kernel norm as total
volatility and the initial bond ratio determining the forward.
`BondModel.libor_consistency` proves the martingale, the forward representation
and the Black price for the same bond model and payment measure.

`BondModel.adjacent_measure` changes payment measures for payoffs known by the earlier
payment date. For dates S, T and U, let L and N be the S-to-T and T-to-U forwards
and let ε be the second accrual. Under the U measure, the conditional mean change
of L before S is −ε times the conditional covariance of the two future rates divided
by 1 + ε N at observation. The limit proof derives both
martingales ending at U from the original discount process and the U-payment
measure.
`forwardLibor_adjacent_drift_limit` gives the one-step drift along dates approaching
observation from the right on a standard Borel space. Under the conditional law,
`HasLiborDiffusion` requires each rate increment divided by the square root of
elapsed time to approximate its spot volatility times a unit shock in mean square.
`HasLiborDiffusion.covariance` derives the covariance rate by Cauchy–Schwarz.
The shocks may vary with the step.

For two adjacent rates with constant volatilities, `libor_global_paths` constructs
positive continuous adapted paths under the later payment measure. The later
forward is a true exponential martingale. The earlier forward uses a correlated
rotation of two independent Brownian motions and the integral of the bounded
state-dependent drift. The construction allows correlation at either endpoint.

`libor_diffusion_of_independent` verifies the local mean-square expansions for
these paths. A Gaussian exponential moment bounds the squared remainder uniformly
over the possible drift increments. Dividing its expectation by the step gives a
quantity tending to zero. `libor_global_covariance` derives the conditional covariance
rate at every fixed date. The pair is constructed directly from Brownian drivers. Identifying
it with the bond-implied forward pair and building a full tenor discount process remain open in #65.
