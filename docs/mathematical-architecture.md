# The methods

[`organization.md`](organization.md) states the library's structure: one object, a price system
(positions in a market and the pricing measures that price them), three questions about it
(valuation, risk, choice), met by three dualities, and the model families as a second axis. The
source tree follows the layers of [`architecture.md`](architecture.md). This page is about a
different question: what the proofs are made of.

Four methods recur across the questions and the families. Each is a piece of mathematics with a
root in the library, and each does its work in several [cells](glossary.md#cell). A new result
usually calls one or two of them, and knowing which tells you which root to build on and which
limb it belongs to.

| method | the mathematics | where it works |
|---|---|---|
| I. Convex duality | separation of a cone from a simplex; Legendre–Fenchel | the fundamental theorems and superhedging (valuation); the robust representation of a coherent risk measure (risk) |
| II. Itô calculus | the stochastic integral, Itô's formula, Girsanov, martingale representation | the diffusion, volatility and term-structure families; completeness in arbitrage theory |
| III. Generator and PDE | Feynman–Kac, the Kolmogorov backward equation | diffusion and term-structure valuation as a PDE |
| IV. Intensities and exponential families | the exponential of an integrated intensity; the exponential tilt | the jump, default and mortality-and-claims families |

## I. Convex duality

The fundamental theorem of asset pricing is a separating-hyperplane theorem. The cone of
attainable gains meets the positive orthant only at zero exactly when a strictly positive
functional vanishes on the cone, and that functional, normalised, is an equivalent martingale
measure. The same separation proves the robust representation of a coherent risk measure as a
supremum of expectations over a set of measures, and bounds the superhedging price by the pricing
measures.

* Root: `exists_pos_separating_of_cone_disjoint_simplex` and its companion
  `exists_separating_of_not_mem_cone` (`Pricing/Duality/ConvexDuality.lean`).
  `exists_pos_dual_of_disjoint_stdSimplex` (`Pricing/Duality/ConvexSeparation.lean`) is the
  finite-state form that the FTAP files use.
* Valuation: `ftap_discrete` (`Pricing/FTAP/FTAPDiscrete.lean`), `ftap_two`
  (`Pricing/FTAP/FTAPComplete.lean`), and the agreement of the one-period constructions with the
  multi-state notion, `hasEMMMultiState_iff_exists_isEMM` (`Pricing/FTAP/FTAPMultiState.lean`).
  Superhedging: `emm_le_superReplication` and `exists_pos_price_le_superReplication`
  (`Pricing/SuperhedgingDuality.lean`).
* Risk: `coherentRisk_isLUB` (`Risk/AcceptanceSet.lean`).
* Joint of valuation and risk: `superhedgingPrice_isLUB` (`Risk/Superhedging.lean`), the
  superhedging price of a one-period finite-state market as the supremum of prices over its
  martingale probability vectors.

The finite-horizon Dalang–Morton–Willinger theorem
`noArbitrage_iff_exists_isEMM` covers finite-dimensional prices on a general probability
space. The conditional one-period selection supplies densities, which the proof pastes backward.
In the same setting, without arbitrage, `predictablySuperhedges_const_iff_forall_integral_le` gives
the superhedging duality over the equivalent martingale measures. The [DCF
theorem](../MathFinLib/Pricing/DCF/README.md#1-market-values-and-risk-neutral-pricing)
`DCF.noArbitrage_discountedGains_iff_exists_riskNeutral` applies that result to one asset's
discounted cum-dividend gains. The measure then feeds the conditional valuation with continuation at
the cutoff.

[Completeness and duality](ftap.md) use the same information at maturity. In discrete
time, bounded perturbations give a spanning result one trading date at a time. In
continuous time, separation pairs bounded terminal payoffs with integrable densities.
The Fatou closure of the payoffs dominated by terminal gains agrees, under NFLVR, with
coverage by admissible trading limits. Under NFLVR a measurable claim bounded below has a finite
superhedge exactly when it is integrable under all equivalent local martingale laws.
When a law attains the supremum of the valuations, the hedge delivers the claim exactly.
For bounded claims attaining the maximum forces price agreement and permits bounded
replication. The application to `Market` uses `price` for discounted payments and `priceAt`
for their conditional value.

The dual of choice is marginal utility as a state-price density: a portfolio is optimal exactly
when the measure weighted by marginal utility is an equivalent martingale measure
(`OnePeriodVector.isOptimalPortfolio_iff_isEMM`, `Pricing/FTAP/FTAPOnePeriodVector.lean`).

## II. Itô calculus

Every continuous-time model is a process `dX = b dt + σ dB`, and the stochastic integral with
Itô's formula makes functionals of `X` computable. Girsanov's theorem turns a drift into a change
of measure, and martingale representation says every square-integrable claim on the Brownian
filtration is an Itô integral, which is completeness.

* The integral: `itoIntegralCLM` (`Probability/Brownian/Ito/Filtered/ItoIntegral.lean`), a
  continuous linear map out of `L²` of the predictable integrands with the Itô isometry, for a
  Brownian motion relative to any filtration. The Brownian filtration is the instance
  `IsPreBrownianReal.isFilteredPreBrownian`.
* The formula: `ito_formula_predictable`
  (`Probability/Brownian/Ito/Filtered/PredictableItoFormula.lean`), Itô's formula for finitely many
  Itô processes with predictable coefficients; `HasItoDifferential`
  (`Probability/Brownian/Ito/Filtered/ItoDifferential.lean`) for the rules of calculation;
  `Probability/Brownian/Ito/Filtered/BrownianItoLocalMartingale.lean` for functions of Brownian
  motion as a local martingale.
* Change of measure: `martingale_min_withDensity_of_ae_martingale`
  (`Probability/Martingales/ChangeOfMeasure.lean`), the Bayes rule for martingales;
  `bs_discounted_isQMartingale` (`Pricing/Girsanov.lean`), the Black–Scholes pricing measure as a
  density tilt; `isBrownianOn_of_expMartingale`
  (`Probability/Brownian/ExpMartingaleQBrownian.lean`) and
  `Btheta_isBrownianOn_predictable_of_bdd`
  (`Probability/Brownian/Girsanov/GirsanovPredictableTheta.lean`) for the drift-removed process.
* Representation and completeness: `itoIntegralCLM_surjective_onto_centered` and
  `martingale_representation` (`Probability/Brownian/MartingaleRepresentation.lean`);
  `exists_replicating_strategy_in_price` (`Pricing/MarketCompletenessInPrice.lean`), the hedge as a
  holding in the price.
  For several independent Brownian motions,
  `existsUnique_sum_itoIntegral_representation`
  (`Probability/Brownian/VectorMartingaleRepresentation.lean`) and
  `exists_replicating_holdings_ae_unique` (`Pricing/VectorMarketCompleteness.lean`).
  Without a second moment, `exists_hasItoDifferential_jointNatFiltration`
  (`Probability/Brownian/LocalMartingaleRepresentation.lean`) for local martingales and
  `exists_replicating_holdings_of_integrable` (`Pricing/IntegrableClaimCompleteness.lean`) for
  integrable claims.
* Bracket: `condExp_band_second_moment` (`Probability/Martingales/PointwiseBracket.lean`) for an Itô
  integral, and `exists_isLocalBracket` (`Probability/Martingales/LocalBracket.lean`) for any
  continuous local martingale, as the limit of sums of squared increments. Its moments and those of
  the maximum are compared in `Probability/Martingales/BurkholderDavisGundy.lean`, and for sums of
  Itô integrals in `Probability/Brownian/Ito/Filtered/ItoMoments.lean`.
* The integral against a continuous semimartingale, for a predictable locally bounded integrand:
  `IsSemimartingaleDecomposition.exists_integral`
  (`Probability/Martingales/SemimartingaleIntegral.lean`).
* The integral against a semimartingale with jumps, for a predictable locally bounded integrand:
  `IsSemimartingale.exists_isIntegralOperator`
  (`Probability/Martingales/Semimartingale/Integral.lean`), existence and uniqueness. It rests on
  `isIntegrator_of_isLocalMartingale`: the Doléans measure of `√(1 + M²)` controls the elementary
  integrals against `M`. If `M` is a local martingale, so is `∫ H dM`
  (`IsIntegralOperator.isLocalMartingale`): a limit, uniform on bounded intervals in probability, of
  local martingales with a common bound for the jumps is one.
* The quadratic covariation of two processes with integrals, jumps included: `covariation`
  (`Probability/Martingales/Semimartingale/QuadraticCovariation.lean`), defined by integration by
  parts and shown to be the limit of the sums of products of increments. For a continuous local
  martingale it is the bracket above.
* The formula for finitely many processes with integrals, jumps included: `ito_formula_cadlag`
  (`Probability/Martingales/Semimartingale/ItoFormula.lean`), in time and space on an open set. It
  is Föllmer's formula for almost every path (`HasCovariationAlong.ito_formula`), which contains no
  probability. The formula for a state driven by finitely many Brownian motions
  (`ito_formula_localState_c12`) follows from the same source.
* The formula for continuous semimartingales is its case without jumps: `ito_formula_continuous`
  (`Probability/Martingales/Semimartingale/ItoFormulaContinuous.lean`), an equation between
  stochastic integrals, in which no decomposition is chosen.
* If the jumps come from a random measure of intensity `dt ⊗ ν` and have finite variation, the sum
  over the jumps in that formula is a compensated integral, which is a local martingale, plus a time
  integral: `IsItoLevyProcess.ito_levy_formula` (`Probability/Jumps/ItoLevyGenerator.lean`). This gives
  the generator and its martingale problem (`IsItoLevyProcess.martingale`).
* The two integrals agree. For a Brownian motion with continuous paths, the Itô integral
  `localItoMod`, built from the isometry, is the integral against the Brownian motion as a
  semimartingale (`IsIntegralOperator.localItoMod_ae_eq`,
  `Probability/Martingales/Semimartingale/BrownianIntegral.lean`), for a predictable locally bounded
  integrand that is square integrable in time on every path.
  Likewise, for the jumps with a mark in a set `A` of finite intensity, the compensated-Poisson
  integral `itoLevyIntegralL2` of `H_s 1_{(0, T] × A}` is the integral of `H` up to `T` against the
  compensated jump process, if `H` is bounded and predictable for the history of the jumps
  (`PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt`,
  `Probability/Jumps/PoissonStochasticIntegral.lean`).
* An Itô process is a process with an Itô differential, `HasItoDifferential`
  (`Probability/Brownian/Ito/Filtered/ItoDifferential.lean`). On `[0, T]` it agrees with a continuous
  semimartingale (`HasItoDifferential.exists_isSemimartingaleDecomposition`), so the integral and the
  formula above apply to it.

Girsanov's theorem is proved for predictable `θ`, for the natural filtration of the Brownian
motion, under Novikov's condition (`isFilteredPreBrownian_of_novikov`). Not proved: that the
density is a martingale under weaker conditions. Itô's formula is proved for C² functions, not for
convex ones. In the Brownian market the hedge is not identified with an explicit integrand
(Clark–Ocone, [#886](https://github.com/formal-applied-math/mathfinlib/issues/886)).

The linear equation `Z = Z₀ + ∫ Z₋ dX` is solved for every adapted càdlàg `X` with an integral, jumps
included, for a finite measure and a complete filtration: up to indistinguishability its one solution
is `Z₀` times the stochastic exponential (`eq_add_integral_iff_eq_mul_stochasticExp`,
`Probability/Martingales/Semimartingale/StochasticExponential.lean`). The price of a jump-diffusion
is the case where `X` is a Brownian motion with drift plus a compound Poisson sum
(`Models/Jumps/JumpDiffusionPrice.lean`).

For coefficients that are integrable along continuous paths, a solution of a stochastic differential
equation is a continuous adapted process with the start and the Itô differential of the equation
(`isSDESolution_iff_hasItoDifferential`,
`Probability/Brownian/SDE/ItoSolution.lean`), so Itô's formula applies to it. For a state with
finitely many coordinates, a finite Brownian family and coefficients that depend on time, a Lipschitz
equation has one solution on `[0, ∞)` from every start known at time zero, on a
filtration that contains the null sets (`IsLipschitzCoeff.exists_solvesSDE`,
`sdePathwiseUnique_of_lipschitzWith`, `Probability/Brownian/SDE/`). For a real state the diffusion
coefficient may be Hölder of order `1/2` for near states and grow linearly
(`IsHolderCoeff.exists_unique_solvesSDE`, `HolderSolution.lean`). This contains the Lipschitz
equations, and it covers the square-root diffusion of the Cox–Ingersoll–Ross and Heston
models (`SquareRootDiffusion.lean`). Pathwise uniqueness
implies uniqueness in law and makes every solution a function of its start and its driver, for
measurable coefficients that are integrable and square integrable in time along every continuous path
(the Yamada–Watanabe theorem, `SDEPathwiseUniqueOn.sdeUniqueInLawOn`,
`SDEPathwiseUniqueOn.exists_solutionMap`). So a Lipschitz equation has one law of the solution for
each law of the start, the Heston equation does too, for all parameters
(`Heston.existsUnique_isWeakSolutionLaw`), and in a model whose assets and numéraire are functions of such a state, the
price of a contract that pays at fixed dates does not depend on the space or on the driver
(`Market.price_eq_of_sdeUniqueInLawOn`, `Pricing/DiffusionMarket.lean`). Pathwise uniqueness also
holds for a Lipschitz drift and the noise `γ(t) √(1 - |X|²) dB`, which is the same in every direction
and vanishes at the unit sphere, among the solutions that stay in the unit ball
(`sdePathwiseUniqueOn_unitBall`, `Probability/Brownian/SDE/UnitBallUniqueness.lean`). The solutions of a
Lipschitz equation are Markov, with a transition law that is a Mathlib kernel
(`SolvesSDE.condExp_eq`, `transitionKernel`, `Probability/Brownian/SDE/LipschitzMarkov.lean`). So
when assets and rate are functions of time and state, the price at a date `s` of a contract with
integrable cash flows that pays at fixed dates and observes from `s` on is a function of the state at `s` (`Pricing/MarkovMarket.lean`).
If the coefficients of a Lipschitz equation also have bounded continuous derivatives of the orders one
and two in the state, it has solutions that are continuously differentiable in the starting point on
every path and twice differentiable in every `Lᵖ`, and the derivatives solve the linearised equations
(`Probability/Brownian/SDE/FlowSecondDerivative.lean`).

A stochastic Volterra equation, in which the coefficients also depend on the time at which the
equation is read, has its solution notion in `IsVolterraSolution`
(`Probability/Brownian/SDE/VolterraEquation.lean`). With the kernel `1`
and a forcing that is constant in time its solutions are those of the stochastic differential
equation (`isVolterraSolution_convCoeff_one_iff`). Existence and uniqueness for other kernels are not
proved.

## III. Generator and PDE

A price is both a risk-neutral expectation and the solution of a PDE. The bridge is the
infinitesimal generator: Itô's formula gives the Kolmogorov backward equation, and Feynman–Kac
identifies the expectation with its solution. In the library the constant-coefficient case is
proved through the heat kernel, and the case of smooth coefficients and a smooth payoff through the
derivatives of the solution in its starting point.

* Root: `heatKernel` (`Probability/Gaussian/GaussianKernel.lean`) and its derivative lemmas
  (`Probability/Gaussian/FeynmanKacHeatEquation.lean`).
* Where it works: `bsCallFormula_satisfies_bs_pde_via_feynmanKac`
  (`Models/BlackScholes/PDEFromFeynmanKac.lean`), the Black–Scholes price satisfies the
  Black–Scholes PDE by reading it off the Feynman–Kac form; `discountedCallBrownian_heat_equation`
  (`Models/BlackScholes/PDEFromIto.lean`), the PDE in the Brownian coordinate.

For any Itô process the verification direction is proved, with a rate that is a process: a classical
solution of the backward equation before a horizon that is adapted along the process, tends to its
terminal value there and is dominated by an integrable variable is the conditional expectation of
that terminal value
(`HasItoDifferential.condExp_discounted_eq`, `Probability/Brownian/SDE/FeynmanKac.lean`). Diffusions
with a killing rate, the Heston equation and the exponential-affine transforms
(`Probability/Brownian/SDE/ExponentialAffine.lean`), with the Cox–Ingersoll–Ross bond price, are cases
of it.

In the other direction the solution is constructed. If `b` and `σ` are continuous with bounded
continuous derivatives of the orders one and two in the state, and so are the derivatives of the
payoff, then the expectation, discounted at a constant rate, is a classical solution of the equation
and the only one of polynomial growth (`IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff`,
`Probability/Brownian/SDE/FeynmanKacConstruction.lean`). The diffusion matrix may be degenerate. Not
proved: the same for a payoff with a kink, such as that of a call, or for a rate that depends on the
state, and one generator object of which the Black–Scholes PDE, the heat equation and the Vasicek PDE
are instances.

## IV. Intensities and exponential families

Closed forms come from Gaussian and exponential structure, and one construction recurs: the
exponential of an integrated intensity. It is a discount factor when the intensity is a rate, a
survival probability when it is a hazard or a force of mortality, and the survival function of the
first arrival when it is a Poisson rate. The exponential tilt is the other recurring device; it is
the Esscher transform, a change of measure by an exponential density.

* Root: `rate_eq_neg_log_deriv`, `survivalFromIntensity` and
  `hasDerivAt_neg_log_survivalFromIntensity`
  (`Probability/Analysis/ExponentialDiscount.lean`).
* Mortality and credit are the same object: `survivalFunction_eq_survivalFromIntensity`
  (`Insurance/SurvivalUnification.lean`); the Cox default time `coxDefaultTime` for a deterministic
  intensity (`Models/Credit/Cox.lean`), and `Cox.defaultTime` for a stochastic one
  (`Models/Credit/CoxConstruction.lean`), with the square-root intensity as the instance
  (`Models/Credit/CIRIntensity.lean`).
* The tilt: `gaussianReal_withDensity_exp` (`Probability/Laws/Esscher.lean`), and
  `esscherPremium_eq_price` (`Insurance/EsscherPremium.lean`), the Esscher premium as a price
  under the tilted measure. That theorem is the joint of valuation and risk for premium
  principles.

Not proved: the discrete Esscher tilt is not unified with the continuous Girsanov change of
measure.

## Seams between the methods

Proved connections:

* I and II. The pricing measure of the Black–Scholes market is an explicit Girsanov density
  (`bs_discounted_isQMartingale`), and martingale representation gives attainability by a unique
  hedge when σ is almost everywhere nonzero (`martingale_representation`,
  `exists_replicating_strategy_in_price`). In [Brownian portfolios](ftap.md#brownian-price-portfolios)
  the Itô isometry also identifies the variance-optimal residual. Stopping its integral
  yields a bounded change of probability that separates an unspanned claim. In
  Black–Scholes the deflated stock under the Girsanov measure is a Brownian integral whose
  volatility never vanishes, which gives one law on terminal information. This yields
  conditional call and put prices in `PriceProcess` and replication by admissible trades
  in the physical market.
* I and IV. The numéraire measure (`numeraireMeasure`, `Pricing/Numeraire.lean`) gives the
  Black–Scholes stock numéraire (`Models/BlackScholes/StockNumeraire.lean`), and the change of
  numéraire (`changeOfNumeraire`) prices Margrabe's exchange option
  (`Models/BlackScholes/ExchangeOption.lean`); the log-optimal
  portfolio is the numéraire portfolio in the discrete Kelly market
  (`kellyMarket_numeraire_portfolio`, `Choice/Performance/KellyNumeraire.lean`).
* II and III. The Black–Scholes PDE is derived from the Feynman–Kac form
  (`bsCallFormula_satisfies_bs_pde_via_feynmanKac`).
* Discrete and continuous. The binomial price of a call converges to the Black–Scholes price
  (`binomialPrice_call_tendsto_bs`, `Models/Binomial/CRRCharFun.lean`), by characteristic
  functions and Lévy's continuity theorem. The American put price converges too
  (`tendsto_americanPrice_crrMarket_europeanPutPayoff`, `Models/Binomial/AmericanLimit.lean`): the
  tree is a random walk in the log price, and the values of stopping random walks converge if their
  increments do (`tendstoUniformly_walkStoppingValue_stoppingValue`). The path of the log-price
  converges in law as a whole (`tendstoInDistribution_crr_logSpot`,
  `Models/Binomial/CRRInvariance.lean`), by Donsker's invariance principle
  (`tendstoInDistribution_interpolatedWalk_of_identDistrib`).
* Valuation and risk. `superhedgingPrice_isLUB` and `esscherPremium_eq_price`.
* Valuation and choice. `OnePeriodVector.isOptimalPortfolio_iff_isEMM`, and the Hansen–Jagannathan bound
  `Market.IsPricingMeasure.abs_sharpeRatio_le` (`Choice/Portfolio/MarketSDF.lean`).
* I and II with IV. A bond price under a square-root default intensity
  (`Models/Credit/CIRIntensity.lean`).

Open connections:

* The continuous numéraire-portfolio theorem (Long, Platen), which needs a state-price-density
  model.
* A general generator abstraction joining II and III.

The stated and unproved results are the [frontier](glossary.md#frontier) nodes of
[`blueprint.md`](blueprint.md).
