# Blueprint — the map of what is proved and what is stated next

This page is the [blueprint](glossary.md#blueprint): a map of the library's main results and of the
results stated next. It answers two questions. For a reader, which theorems carry the rest and
where is each one in Lean. For a contributor, where a new result fits and what it can build on.
The same page, with clickable nodes, is the
[blueprint page of the docs site](https://formal-applied-math.github.io/mathfinlib/blueprint.html);
the [program tree](glossary.md#program-tree) draws the same nodes as a tree with the corpus entries
as its leaves.

## How to read the graph and the table

Each box in the graph below is a [node](glossary.md#node): one result or one shared definition,
with a label such as `thm:ito-formula-c2` or `def:emm`. An arrow runs from a result to a result
that uses it. The arrows are not drawn by hand. They are read from the Lean proof terms: an arrow
appears when the proof of one tagged declaration consumes another, passing through untagged
helper lemmas. Prose that says one result rests on another leaves no arrow unless the proof does,
and where the two disagree the graph is right. A node with no incoming arrow is a root: its proof
uses no other node.

There are three kinds of node.

- Proved (green, or blue for a result consumed from Mathlib or BrownianMotion). The node is a
  declaration tagged `@[blueprint]` in [`MathFinLib/Blueprint.lean`](../MathFinLib/Blueprint.lean). The
  headline declarations are also pinned axiom-clean in
  [`AxiomAudit.lean`](../MathFinLib/AxiomAudit.lean). Orange marks a result proved in part, with the
  missing step named in its file. The proved nodes that the other results rest on, joined through
  the objects and theorems they share, form the [spine](glossary.md#spine); the
  [landmarks](glossary.md#landmark) are its headline statements, listed with their scope on the
  [landmarks page](https://formal-applied-math.github.io/mathfinlib/landmarks.html).
- Frontier (yellow, grouped by area, marked ⏳). The node is a result that is stated and not yet
  formalized, with its entry in [`blueprint_frontier.toml`](blueprint_frontier.toml). A frontier
  node is not proved, and its sentence is a statement of what proving it would establish.
- Retired. A label that was once a node and was folded into a larger one, recorded in
  [`blueprint_retired.toml`](blueprint_retired.toml) so that issues which named it stay valid. A
  retired label does not appear in the graph.

The table under the graph lists every node with its status and a link, `issues`, to the GitHub
issues and pull requests whose body names the node. The link is a live search, not a copy.

Two relations to the rest of the library. A proved node reaches the corpus entries whose proofs
cite its declaration, so the program tree shows which entries rest on which node. Of the proved
nodes, those that no recorded edge ties to the part of the graph holding Brownian motion are the
[islands](glossary.md#island); a tagged node joins the tree through a shared object its proof uses
or a bridge theorem that uses it, and the number of islands is held down by a
[ratchet](glossary.md#ratchet). The distance of a result from the [trunk](glossary.md#trunk), and
the [sockets](glossary.md#socket) where a [model family](glossary.md#model-family) meets a market,
are drawn on the tree and described in the [glossary](glossary.md).

## Where a new result fits

Search the declaration index and this table first (`python3 -m tools.verify.find <term>`). A result
that extends a proved node lands in the [limb](glossary.md#limb) of the library it belongs to and,
when it is a landmark or a joint between limbs, is tagged in `MathFinLib/Blueprint.lean`. A result the
library does not yet have gets a frontier entry before any Lean is written; see
[The frontier](#the-frontier) below. [`coverage.md`](coverage.md) catalogues the remaining results
with their faithfulness status.

<!-- BEGIN GENERATED SPINE (tools/blueprint_render.py — do not hand-edit) -->
```mermaid
graph TD
  admissibleGain["Admissible gains as limits of trading strategies"]:::proved
  americanPutFreeBoundaryProblem["The free-boundary problem of the American put"]:::proved
  americanPutValue["The American put value as a supremum over stopping rules"]:::proved
  blackScholesLaw["Black–Scholes terminal law"]:::proved
  boundedReplication["Bounded replication by trading limits"]:::proved
  brownianMotion["Brownian motion (Mathlib, upstream)"]:::upstream
  brownianNaturalFiltration["Natural Brownian filtration"]:::proved
  chainLadderPrediction["Chain-ladder prediction"]:::proved
  coinFlipMeasure["The coin-flip path law"]:::proved
  completeMixability["Complete mixability"]:::proved
  constantRateFactor["Constant-rate factor"]:::proved
  continuousDoleansExponential["Continuous Doléans exponential"]:::proved
  contract["Contract"]:::proved
  contractValue["Value of a cashflow claim"]:::proved
  convexOrder["Convex order"]:::proved
  convexRiskMeasure["Convex risk measure"]:::proved
  copula["Copula"]:::proved
  costOfCapital["Conditional cost of capital"]:::proved
  crrRiskNeutralProbability["Risk-neutral probability of the binomial tree"]:::proved
  dcfDiscountDenominator["Discounting at deterministic rates"]:::proved
  emm["Equivalent martingale measure"]:::proved
  equicorrelationMatrix["Equicorrelation matrix"]:::proved
  expMomentIndex["The two exponential-moment indices of a law in a scale"]:::proved
  expectedUtility["Expected utility"]:::proved
  finiteStationaryDistribution["Stationary distribution of a finite chain"]:::proved
  fxForward["The cost-of-carry forward"]:::proved
  gaussianExpectedShortfall["Gaussian expected shortfall"]:::proved
  gaussianValueAtRisk["Gaussian value at risk"]:::proved
  gbm["Geometric Brownian motion"]:::proved
  hazardSurvival["Survival curve of a hazard rate"]:::proved
  hestonAffineIntercept["Heston affine intercept"]:::proved
  jumpDiffusionLogReturn["Jump-diffusion log-return"]:::proved
  lawInvariant["Law-invariant risk functional"]:::proved
  localMartingale["Local martingale (BrownianMotion, upstream)"]:::upstream
  lundbergAdjustmentCoefficient["Lundberg adjustment coefficient"]:::proved
  market["Market"]:::proved
  markovPathMeasure["The Markov path measure"]:::proved
  nflvr["No free lunch with vanishing risk"]:::proved
  poissonProcess["Poisson process"]:::proved
  poissonRandomMeasure["Poisson random measure"]:::proved
  portfolioVariance["Portfolio variance"]:::proved
  quantile["Quantile function"]:::proved
  rawSvi["Raw SVI total variance"]:::proved
  riskContribution["Risk contribution"]:::proved
  riskNeutralTransversality["Risk-neutral conditional transversality"]:::proved
  semistaticStrategy["Two-date semistatic trading"]:::proved
  sharpeRatio["Sharpe ratio"]:::proved
  snellEnvelope["Snell envelope"]:::proved
  standardNormalCdf["Standard normal distribution function Φ"]:::proved
  statePricePricing["Pricing by state prices"]:::proved
  survivalFunction["Survival function"]:::proved
  survivalProbability["Survival probability of a life aged x"]:::proved
  v3PositionValue["Value of a concentrated-liquidity position"]:::proved
  affineBondPde["Affine bond prices solve the term-structure equation"]:::proved
  carrMadan["Carr–Madan spanning identity"]:::proved
  changeOfNumeraire["Change of numéraire"]:::proved
  cirBondLoadings["CIR bond-price loadings"]:::proved
  compoundPoissonMgf["Compound Poisson moment generating function"]:::proved
  compoundPoissonWald["Wald's identity for a Poisson count"]:::proved
  coneSeparation["Separation theorem for closed convex cones"]:::proved
  dcfTrinomialFactors["Recombining trinomial cash-flow factors"]:::proved
  doobDecomposition["Doob decomposition"]:::proved
  doobMaximalInequality["Doob's $L^p$ maximal inequality"]:::proved
  esscherTilt["Esscher transform of a Gaussian"]:::proved
  exponentialMartingaleIndependentIncrements["Exponential martingale from independent increments"]:::proved
  feynmanKacHeatEq["Feynman–Kac formula for the heat equation"]:::proved
  isometryExtension["An isometry on a dense subspace extends to the closure"]:::proved
  kellyCriterion["The Kelly fraction is a critical point of the growth rate"]:::proved
  kktSufficiency["Karush–Kuhn–Tucker sufficiency for convex quadratic programs"]:::proved
  martingaleTransform["Martingale transform"]:::proved
  monteCarloConsistency["Consistency of the Monte Carlo sample mean"]:::proved
  panjerRecursion["Panjer recursion"]:::proved
  productPathConditioning["Conditional expectation on an independent product path"]:::proved
  propagatorNoArbitrage["Transient-impact propagator: no price manipulation iff positive semidefinite"]:::proved
  sdfCapmHansenJagannathan["CAPM from a discount factor affine in the market return"]:::proved
  stiemke["Stiemke's lemma"]:::proved
  superhedgingPriceLowerBound["The superhedging price dominates every martingale price"]:::proved
  utilityStatePriceDensity["Marginal utility is a state-price density"]:::proved
  americanPrice["The American price of an exercise right"]:::proved
  americanPutSmoothSolution["Classical solution of the American put problem with a smooth boundary"]:::proved
  brownianFamily["Independent Brownian family on a filtration"]:::proved
  bsCallPrice["Canonical Black–Scholes call price"]:::proved
  calibratedMartingaleMeasures["Calibration to a terminal price law"]:::proved
  coherentRiskMeasure["Coherent risk measure"]:::proved
  commonFiltrationItoIntegral["Filtered Brownian Itô integral"]:::proved
  hestonTransform["The explicit Heston transform"]:::proved
  hjmModel["Heath–Jarrow–Morton model"]:::proved
  mertonDefaultProbability["Merton's default probability"]:::proved
  pricingFunctional["The pricing functional"]:::proved
  pricingMeasure["Pricing measure"]:::proved
  realErf["The error function erf, erfc and erfinv"]:::proved
  sviDurrlemanFunction["Durrleman's function of an SVI slice"]:::proved
  valueAtRisk["Value-at-risk"]:::proved
  wienerIntegral["Wiener integral"]:::proved
  americanPriceSnellEnvelope["The binomial American price is the Snell envelope"]:::proved
  americanPutBoundaryMonotone["The exercise boundary of a time-monotone solution is monotone"]:::proved
  americanPutSpotConvexity["Convexity of the American put value in the spot"]:::proved
  americanPutVerification["Verification theorem for the American put value"]:::proved
  attainableClaim["Attainability of a claim in a finite-state market"]:::proved
  bermudanApproximation["Bermudan approximation of the American put value"]:::proved
  bermudanCallableSnell["Callable bonds and Bermudan swaptions by Snell envelope"]:::proved
  bermudanSnellEnvelope["The Bermudan put value is the Snell envelope of the discounted payoff"]:::proved
  binomialBarrierReflection["Binomial barrier prices via reflection"]:::proved
  binomialRepresentation["Martingale representation in the binomial model"]:::proved
  blackLittermanScalarMixedEstimation["Gaussian conditioning and mixed estimation for a single view"]:::proved
  bondImmunization["Duration and immunization"]:::proved
  breedenLitzenberger["Breeden–Litzenberger formula"]:::proved
  brownianDoobMaximal["Doob's maximal inequality for Brownian motion"]:::proved
  brownianNowhereDifferentiable["Brownian paths are nowhere differentiable"]:::proved
  bsDelta["Spot derivative of the Black–Scholes call formula"]:::proved
  bsPde["The Black–Scholes formula solves the Black–Scholes equation"]:::proved
  buhlmannCredibility["Bühlmann credibility"]:::proved
  capmEquilibrium["CAPM beta relation, given tangency of the market portfolio"]:::proved
  cirBondPde["The CIR bond price solves the CIR term-structure equation"]:::proved
  cmlRiskFreeMix["A unique risky and risk-free blend at each Capital Market Line volatility"]:::proved
  coinFlipMarkov["The coin-flip law is a Markov chain's path law"]:::proved
  compensatedClaimsMartingale["Compensated claims martingale"]:::proved
  compensatedPoissonIntegral["Compensated-Poisson integral"]:::proved
  completeMixConvexOrderMinimum["A complete mix is the convex-order minimum of the sum"]:::proved
  continuousFtap["An equivalent martingale measure excludes simple arbitrage in continuous time"]:::proved
  continuousNflvr["First fundamental theorem for continuous paths and admissible limits"]:::proved
  cramerLundbergClaims["Cramér–Lundberg claims"]:::proved
  dcfConstantCostCounterexample["Risk-neutral transversality in the constant-cost example"]:::proved
  dcfFiniteContinuation["Conditional DCF through a finite cutoff"]:::proved
  dcfGainsEmm["Discounted gains and the one-period pricing equation"]:::proved
  dcfRecombiningCashFlow["Martingale cash flows on a recombining trinomial tree"]:::proved
  dmwMultiAsset["Dalang–Morton–Willinger for several assets"]:::proved
  embeddedRuinBound["Lundberg's inequality for the embedded walk"]:::proved
  entropicRiskCertaintyEquivalent["Entropic risk is the certainty equivalent of exponential utility"]:::proved
  equicorrelatedFlatIndexVariance["Variance of an equally weighted equicorrelated index"]:::proved
  equicorrelatedSystematicFloor["Systematic variance floor under equicorrelation"]:::proved
  equicorrelationPsd["Admissible equicorrelation"]:::proved
  expectedUtilityAxioms["Expected utility satisfies independence and continuity"]:::proved
  expectedUtilityIntegral["Expected utility is the integral against the lottery"]:::proved
  extremeLocalMartingale["Extremality and density of trading gains"]:::proved
  finiteVariationLocalMartingale["A continuous local martingale of finite variation vanishes"]:::proved
  firstFtap["First fundamental theorem on a finite space (Harrison–Pliska)"]:::proved
  forwardMeasure["Forward measure"]:::proved
  frechetHoeffding["Fréchet–Hoeffding bounds"]:::proved
  futuresBasisConvergence["Contango, backwardation and basis convergence"]:::proved
  gaussianQuantile["Gaussian quantile function"]:::proved
  hansenJagannathanBound["The Hansen–Jagannathan bound"]:::proved
  impliedVolExistence["Implied volatility for every arbitrage-free price"]:::proved
  intensityDefaultModel["Intensity model of default"]:::proved
  jumpDiffusionLaw["Compound-Poisson and jump-diffusion law"]:::proved
  jumpDiffusionMixing["Merton's jump-diffusion formula"]:::proved
  kellyEvenMoneySigmoidPricing["The sigmoid Kelly stake makes the even-money bet fair"]:::proved
  kellyFixedFractionHorizon["The Kelly fraction maximizes log growth across iid repetitions"]:::proved
  keyRateDuration["Key-rate durations"]:::proved
  largePoolLoss["Large homogeneous pool loss law"]:::proved
  levyCharacterization["Lévy's characterization of Brownian motion"]:::proved
  lifeInsuranceEpv["Whole-life insurance and the life annuity-due: A = 1 − d ä"]:::proved
  longstaffSchwartzPopulation["Population Longstaff-Schwartz convergence"]:::proved
  mackChainLadder["Mack's model: the chain-ladder predictions are a martingale"]:::proved
  markovPathLaw["Ionescu–Tulcea theorem: the law of a Markov chain"]:::proved
  markowitzKktNecessity["Markowitz first-order conditions are necessary"]:::proved
  markowitzLagrangian["Markowitz mean–variance optimality"]:::proved
  marshallOlkin["Marshall–Olkin first-to-default"]:::proved
  martingaleConvergence["Convergence of L²-bounded martingales"]:::proved
  mertonRiskNeutralDrift["Risk-neutral drift of a jump-diffusion"]:::proved
  oneFactorCopulaDefault["One-factor Gaussian copula default"]:::proved
  panjerMean["The mean of Panjer's law is Wald's mean"]:::proved
  poissonInterarrivalIid["Poisson interarrivals are iid exponential"]:::proved
  poissonProcessWald["Wald's identity along a Poisson process"]:::proved
  premiumIsPrice["The life annuity-due is a contract value"]:::proved
  pricingEquationDirichlet["Existence for the local Dirichlet problem of the pricing equation"]:::proved
  purgedCvIndependence["Purged cross-validation: σ-algebra independence"]:::proved
  quadraticVariation["Quadratic variation of Brownian motion"]:::proved
  quantileConvergenceInDistribution["Quantiles under convergence in distribution"]:::proved
  quantileTransform["Quantile transform and probability integral transform"]:::proved
  reflectionPrinciple["Reflection principle for Brownian motion"]:::proved
  riskParityFoc["The log-barrier first-order condition gives risk parity"]:::proved
  riskParityNAsset["N-asset risk parity exists and is unique"]:::proved
  scheduledSnellPredictableAntitone["The scheduled Snell predictable part is nonincreasing"]:::proved
  singleIndexVarianceByBeta["Single-index variance decomposition by portfolio beta"]:::proved
  snellDoobDecomposition["Doob decomposition of the Snell envelope"]:::proved
  snellEnvelope["Snell's theorem: the envelope is the value of optimal stopping"]:::proved
  snellOptionalSampling["Optional sampling under the Snell envelope"]:::proved
  ssviSliceIsRawSvi["An SSVI slice is a raw SVI slice"]:::proved
  staticParity["Static parity"]:::proved
  strongMarkov["Strong Markov property of Brownian motion"]:::proved
  superhedgingDuality["Superhedging duality, one period and finitely many states"]:::proved
  survivalModel["Survival model and life tables"]:::proved
  sviPositiveVariance["Positivity of the raw SVI total variance"]:::proved
  thieleReserve["Thiele's differential equation"]:::proved
  trancheLegPrice["A CDO tranche leg is a contract"]:::proved
  twoAssetRiskParity["Risk parity for two assets"]:::proved
  uncorrelatedPortfolioDiversification["Diversification of uncorrelated returns"]:::proved
  unilateralCva["Credit valuation adjustment"]:::proved
  uniswapV3CoveredCall["A concentrated-liquidity position is dominated by a covered call"]:::proved
  varianceOptimalHedging["Variance-optimal hedging in a finite-state market"]:::proved
  varianceSwapJumpBias["Variance swap and the log contract"]:::proved
  varianceVarRiskParity["Variance risk parity and centered component value at risk"]:::proved
  vasicekBondPde["The Vasicek bond price solves the term-structure equation"]:::proved
  willowTreeBrownianCovariance["The willow tree reproduces Brownian covariance"]:::proved
  canonicalAmericanPrice["The canonical American put price"]:::proved
  dcfFundamentalDeflatedValue["Fundamental deflated cashflow value"]:::proved
  exDividendPrice["Ex-dividend price of a dated claim"]:::proved
  expectedShortfall["Expected shortfall"]:::proved
  gaussianFactorCopula["One-factor Gaussian copula"]:::proved
  itoIntegralClm["Itô integral and Itô isometry"]:::proved
  localItoPathwiseSquareIntegrable["Predictable Brownian integral by energy localization"]:::proved
  marketUpperPrice["The upper market price"]:::proved
  stockPriceModel["Stock-price model"]:::proved
  aaveHealthFactorBound["Aave multi-asset health factor: a liquidation bound"]:::proved
  aaveLiquidationKmv["Liquidation of a lending position is Merton default"]:::proved
  americanPutDominatesEuropean["The American put value dominates the Black–Scholes European price"]:::proved
  americanPutObstacleComparison["Comparison with subsolutions for a classical solution, across the obstacle"]:::proved
  americanPutTimeMonotonicity["More time to expiry cannot reduce the price of a classical solution"]:::proved
  americanPutTotalReturnMarket["The American dividend put in the total-return Black–Scholes market"]:::proved
  americanPutWaitingInequality["Dynamic programming: the American put value dominates its discounted evolution"]:::proved
  aptPricing["APT exact-factor pricing"]:::proved
  asianPriceBounds["Arithmetic average-strike call under Black–Scholes"]:::proved
  bachelierCall["Bachelier call price formula"]:::proved
  balancerInvariant["Balancer constant-mean AMM"]:::proved
  binomialAmericanMarket["The binomial American put is the market's American price"]:::proved
  binomialKnockInMarket["The binomial market prices the knock-in by reflection"]:::proved
  black76Caplet["Black's caplet formula, given a lognormal forward rate"]:::proved
  boundedLawCompleteMixability["Complete mixability of bounded absolutely continuous laws"]:::proved
  bracketCompensator["Bracket of the Itô integral"]:::proved
  bsCanonicalDelta["Spot derivative of the canonical Black–Scholes call price"]:::proved
  capmFromSharpeStationarity["CAPM from stationary squared Sharpe in a two-asset market"]:::proved
  carrLeeMoment["Lee's moment formula for implied variance at large strikes"]:::proved
  cmsConvexityAdjustment["CMS convexity adjustment in the linear terminal swap-rate model"]:::proved
  coherentRiskRepresentation["Robust representation of coherent risk measures on a finite space"]:::proved
  conditionalExpectationPricingMeasure["A conditional-expectation process is priced by its own measure"]:::proved
  continuousPriceInterval["Open price interval for a nonreplicable bounded claim"]:::proved
  continuousSecondFtap["The second fundamental theorem on a chosen information set"]:::proved
  continuousSuperhedging["Least cost of a superhedge for a bounded claim"]:::proved
  creditPortfolioIsMerton["The one-factor credit portfolio is Merton's"]:::proved
  crrBsCallRate["An explicit inverse-step error bound for the CRR European call"]:::proved
  crrBsConvergence["Cox–Ross–Rubinstein convergence to Black–Scholes"]:::proved
  cvaIsPrice["CVA is the price of the default loss"]:::proved
  dcfDeflatedTransversality["Fixed-measure DCF uniqueness under transversality"]:::proved
  dcfFtap["Finite-horizon FTAP for discounted cash flow"]:::proved
  dcfFtapContinuation["Discounted cash-flow valuation under a gains martingale measure"]:::proved
  dcfFtapIntegrable["Finite-horizon DCF under integrable cash flows"]:::proved
  dcfRiskFreeDebtInterest["Interest on default-free refinanced debt"]:::proved
  dcfTransversalityUniformIntegrability["Uniform integrability and subjective conditional transversality"]:::proved
  dcfValuation["Finite-horizon discounted cash-flow valuation"]:::proved
  dmwFtap["Dalang–Morton–Willinger FTAP on a market trading grid"]:::proved
  dupireZeroRates["Dupire's formula at zero rates, from the conditional local variance"]:::proved
  dynamicSuperhedging["Dynamic superhedging on a finite state space"]:::proved
  esscherPremiumIsPrice["The Esscher premium is a price"]:::proved
  expectedUtilityRiskAversion["Arrow–Pratt risk aversion gives the Gaussian CARA risk premium"]:::proved
  finiteChainVisitConvergence["Convergence of finite-chain visit probabilities"]:::proved
  finiteCompleteSuperhedging["Superhedging at the unique price in a finite complete market"]:::proved
  firstPassageIncrement["First-passage increments of Brownian motion"]:::proved
  gaussianPortfolioVar["Value-at-risk of a Gaussian portfolio"]:::proved
  girsanovBrownianCharacterisation["Girsanov's theorem"]:::proved
  girsanovContinuousEmm["Girsanov EMM from the Itô tower"]:::proved
  glivenkoCantelli["Glivenko–Cantelli theorem"]:::proved
  gordonGrowthTransversality["Gordon–Shapiro valuation and transversality"]:::proved
  gridReplication["Replication of terminal claims at the market price on a complete grid"]:::proved
  hestonPde["The explicit Heston transform solves the pricing equation"]:::proved
  immunizationMarketPrice["Immunization for market prices"]:::proved
  impliedVolLargeStrike["Gulisashvili's formula: implied volatility at large strikes and the tail index"]:::proved
  impliedVolNewton["Bracketed iteration with a Newton proposal: enclosure and bisection rate"]:::proved
  integrableSuperhedging["Finite superhedging cost for claims bounded below"]:::proved
  interestRateParity["Covered interest-rate parity"]:::proved
  itoFormulaFamilyRandomStart["Itô's formula from a random start on a Brownian family"]:::proved
  itoIntegralMartingale["General-integrand Itô process is a martingale"]:::proved
  itoProcessLocalMartingaleIffZeroDrift["An Itô process is a local martingale iff its drift vanishes"]:::proved
  jumpDiffusionIncompleteness["Incompleteness of jump-diffusion markets"]:::proved
  jumpDiffusionPrice["Jump-diffusion prices under the Esscher pricing measure"]:::proved
  keyRateGridInterpolation["Interpolation between key-rate tenors"]:::proved
  kyleMarketPricingMeasure["The Kyle market is priced by its own measure"]:::proved
  lmmForwardMartingale["LIBOR market model forward martingale"]:::proved
  localMartingaleIffZeroDrift["A drift plus a local martingale is a local martingale iff the drift vanishes"]:::proved
  logUtilityAcceptance["Acceptance sets from expected utility"]:::proved
  lowerBoundedPriceInterval["Price intervals for claims bounded below"]:::proved
  lpPositionPrice["An AMM liquidity position is a contract"]:::proved
  lundbergRuinBound["Lundberg ruin bound"]:::proved
  marginalUtilityIsSdf["Marginal utility is the stochastic discount factor of a complete market"]:::proved
  margrabe["Margrabe's exchange option formula"]:::proved
  marketCallPriceNormalized["A pricing measure gives a normalised call price function"]:::proved
  marketCallSurface["Breeden–Litzenberger for a market's call prices"]:::proved
  marketCarrMadan["Carr–Madan replication in a market"]:::proved
  marketContinuousFtap["Pricing measures for a continuous market"]:::proved
  marketFtap["Grid FTAP for a finite reference measure"]:::proved
  marketHansenJagannathan["The Hansen–Jagannathan bound for a market with a pricing measure"]:::proved
  marketPriceProcess["A common continuous version of the deflated contract price"]:::proved
  marketSdfCapm["The security market line for a market with a pricing measure"]:::proved
  marketStaticCalibration["Simultaneous calibration of cashflow prices"]:::proved
  mertonStructuralDefault["Merton's structural model of default"]:::proved
  modelFreeVariance["Model-free implied variance as a $1/K^2$ strip of options"]:::proved
  monteCarloPricing["Monte Carlo pricing of a measurable European payoff"]:::proved
  novikovGirsanov["Girsanov's theorem under Novikov's condition"]:::proved
  oneLawReplication["Testing exact admissible replication at a single price"]:::proved
  physicalMeasurePricing["Black–Scholes pricing under the physical measure"]:::proved
  poissonRuin["Lundberg's inequality from Poisson arrivals"]:::proved
  potentialFutureExposure["Potential future exposure"]:::proved
  putCallParity["Put-call parity"]:::proved
  reflectedOuHalfNormal["Reflected Ornstein–Uhlenbeck law at a fixed time"]:::proved
  revealedMarket["The market of a value revealed at a random time"]:::proved
  riskMeasureFamilies["Entropic, distortion and expectile risk measures"]:::proved
  scheduledSnellCompensator["The scheduled Snell compensator through first contact"]:::proved
  sdePathwiseUniqueness["Pathwise uniqueness for Itô SDEs with Lipschitz coefficients"]:::proved
  sdeStrongSolution["The Picard map of a Lipschitz SDE has a unique fixed point on every horizon"]:::proved
  secondFtap["Second fundamental theorem on a finite space"]:::proved
  secondFtapConverse["The second fundamental theorem on a general probability space"]:::proved
  semistaticNoArbitrage["Calibration and the absence of semistatic arbitrage"]:::proved
  sklar["Sklar's theorem"]:::proved
  sklarGeneral["Sklar's theorem for arbitrary margins"]:::proved
  stochasticFubiniProcess["Stochastic Fubini for the integral process"]:::proved
  superhedgingCoherent["The superhedging price is a coherent risk measure"]:::proved
  sviDurrlemanCallConvexity["Durrleman's condition is the convexity of the call in strike"]:::proved
  sviPolynomialSignCertificate["Polynomial-sign certificate for butterfly-free raw SVI"]:::proved
  tangentPortfolioEfficient["Tangent portfolio"]:::proved
  varNotSubadditive["Value-at-risk is not subadditive"]:::proved
  vasicekMarket["The Vasicek bond market"]:::proved
  vasicekPriceSolvesPde["The Vasicek market price solves the Vasicek PDE"]:::proved
  vasicekShortRateLaw["The Vasicek short rate is Gaussian"]:::proved
  vonNeumannMorgenstern["von Neumann–Morgenstern representation theorem"]:::proved
  zeroCouponBondPrice["The zero-coupon bond price is a price"]:::proved
  netExDividendValue["Ex-dividend mark of a finite netting set"]:::proved
  admissibleReplication["The value process of an integrable contract bounded below"]:::proved
  americanPutDiscountedSupermartingale["The discounted American put price is a supermartingale"]:::proved
  americanPutNearExpiry["Near-expiry behaviour of the exercise boundary of a classical solution"]:::proved
  americanPutPremium["American put early-exercise premium"]:::proved
  bachelierPricingLaw["Uniqueness of the terminal pricing law in Bachelier"]:::proved
  blackScholesMarket["Black–Scholes is a market"]:::proved
  brownianStockPricingLaw["A Brownian stock determines the terminal law"]:::proved
  brownianUnhedgeableClaim["One bounded claim witnesses both failures"]:::proved
  brownianVarianceOptimalHedge["Variance-optimal hedging with Brownian price portfolios"]:::proved
  bsCall["The Black–Scholes price of a call in the Black–Scholes market"]:::proved
  cashflowDeflatedGains["Deflated gains of a dated claim"]:::proved
  cashflowExDividendNumeraire["Change of numéraire for an ex-dividend schedule"]:::proved
  cashflowPriceAtDecomposition["Conditional price of the whole cashflow claim"]:::proved
  completeMarketScheduledExerciseHedgeAe["Almost-sure scheduled exercise hedging"]:::proved
  continuousDownOutValue["Reflection and the continuously monitored cashflow"]:::proved
  continuousGridCompleteness["When a finite grid in a continuous market is complete"]:::proved
  crrMarketCallLimit["The CRR market call price converges to the Black–Scholes price"]:::proved
  dcfFundamentalLimit["The conditional cashflow sums converge to fundamental value"]:::proved
  dcfMarketPriceAt["DCF and the conditional market pricing functional"]:::proved
  dcfMilesEzzell["The Miles–Ezzell WACC adjustment"]:::proved
  dynamicMarketGridSuperhedging["Dynamic superhedging in the sampled market"]:::proved
  dynamicSuperhedgeAttainment["Attainment of the dynamic hedging cost"]:::proved
  empiricalCdfStrongLaw["Strong law for the empirical distribution function"]:::proved
  esConvexOrder["Expected shortfall respects convex order"]:::proved
  eulerAllocation["Euler allocation of Gaussian value at risk"]:::proved
  expectedShortfallCoherent["Expected shortfall is a law-invariant coherent risk measure"]:::proved
  expectedShortfallDual["Dual representation of expected shortfall"]:::proved
  expectedShortfallMeanEquality["Expected shortfall equals the mean only for a constant loss"]:::proved
  expectedShortfallNotElicitable["Expected shortfall is not elicitable"]:::proved
  expectileMeanShortfall["Upper expectiles lie between the mean and expected shortfall"]:::proved
  extremeLawUniqueness["One extreme local martingale law implies uniqueness"]:::proved
  forwardStartCall["The forward-start call in the Black–Scholes market"]:::proved
  gaussianPortfolioVarGradient["The gradient of Gaussian portfolio value at risk"]:::proved
  gaussianRiskKktSufficiency["Mean–variance KKT conditions for Gaussian risk"]:::proved
  glostenMilgromPricingMeasure["The Glosten–Milgrom quote sequence is a martingale for the dealer's measure"]:::proved
  hedgedPositionRisk["Risk of a hedged position"]:::proved
  hestonCf["Heston log-price characteristic function"]:::proved
  hjmAffineModels["HJM with exponential volatility gives the Hull–White bond"]:::proved
  hoeffdingCovariance["Hoeffding's covariance identity"]:::proved
  impermanentLoss["Impermanent loss"]:::proved
  itoFormulaC2["Itô's formula"]:::proved
  itoFormulaFamilyLocalEnergy["Itô's formula for continuous unbounded coefficients on a Brownian family"]:::proved
  jointCvaGrid["Default-loss valuation on exact default dates"]:::proved
  keyRateMarketPrice["Key-rate durations for market prices"]:::proved
  kyleEquilibrium["Kyle single-period equilibrium"]:::proved
  logOptimalNumeraireOnePeriod["A stationary log portfolio is the numéraire portfolio, one period"]:::proved
  margrabeNumeraire["Margrabe's formula under the $S^2$-numéraire measure"]:::proved
  marketCompleteness["Brownian market: the superreplication price is the market price"]:::proved
  marketContinuousSecondFtap["Completeness and the pricing law at maturity"]:::proved
  marketDupire["Dupire's formula for a market's call prices, at zero rates"]:::proved
  marketGridSuperhedging["Superhedging duality on a one-period market grid"]:::proved
  martingaleRepresentation["Martingale representation theorem"]:::proved
  oneDateMarket["The one-date market and its pricing measures"]:::proved
  perronFrobeniusMarkov["Ergodicity of a finite irreducible Markov chain"]:::proved
  piterbargCounterexample["A law and a continuous scale for which formula (55) fails"]:::proved
  piterbargCriterion["Piterbarg's formula in Gulisashvili's class: exactly the scales with no sharp rises"]:::proved
  quantileElicitability["Elicitability of the quantile"]:::proved
  rockafellarUryasev["Rockafellar–Uryasev formula"]:::proved
  runningMinimumDrift["Running minimum of a Brownian motion with drift"]:::proved
  schwartzCommodityFutures["Schwartz commodity futures price"]:::proved
  sdeContinuousSolution["Continuous strong solutions on every horizon"]:::proved
  spectralStepCoherence["Coherence of finite mixtures of expected-shortfall spectra"]:::proved
  stochasticFubini["Stochastic Fubini theorem for the Itô integral"]:::proved
  stoppedLocalItoEnergy["Energy stops give true Brownian integral martingales"]:::proved
  sviSigmaZeroCertificate["Convexity of the SVI call including the zero-scale slice"]:::proved
  valuationEquivalence["Termwise equivalence of subjective and risk-neutral valuation"]:::proved
  americanPutClassicalBoundaryConvexity["Convexity of the exercise boundary of a classical American put solution"]:::proved
  americanPutClassicalVerification["A classical solution of the free-boundary problem is the American put value"]:::proved
  americanPutOptimalExercise["Optimal exercise of the American put"]:::proved
  americanPutPremiumStrict["Strict American put premium in the deep-in-the-money strip"]:::proved
  asianOneFixing["One fixing gives the forward-start price"]:::proved
  batesTerminalCf["Bates terminal log-price characteristic function"]:::proved
  blackCoxDefault["Black–Cox first-passage default"]:::proved
  brownianClaimDisagreement["Two prices for a given unspanned Brownian claim"]:::proved
  brownianPriceSensitivity["Minimum hedging error as a sharp bound on changes of price"]:::proved
  brownianSecondFtap["Second fundamental theorem for prices driven by one Brownian motion"]:::proved
  bsAmericanMarket["The Black–Scholes market's American put is the canonical American put"]:::proved
  bsDeltaHedge["Black–Scholes delta hedging"]:::proved
  bsPricingMeasureL2["Uniqueness of the Black–Scholes pricing measure among square-integrable densities"]:::proved
  cashflowCutoffRecursion["Cutoff valuation of a dated claim"]:::proved
  completeMarketScheduledExerciseHedge["A statewise scheduled exercise hedge in a complete market"]:::proved
  continuousDownOutCall["The continuously monitored down-and-out Black–Scholes call"]:::proved
  contractExposureScenarioVersion["Scenario exposure is invariant across conditional pricing versions"]:::proved
  dcfFundamentalContinuation["The residual is the limit of expected continuation"]:::proved
  dcfFundamentalRecursion["Fundamental value satisfies the deflated pricing recursion"]:::proved
  dcfScheduleExDividend["DCF of an actual cutoff payment schedule"]:::proved
  dividendDownOutCall["Barrier reflection with a continuous dividend yield"]:::proved
  expectedShortfallPerfectHedge["A perfect hedge uniquely minimizes expected shortfall"]:::proved
  finiteOptionalDecomposition["Optional decomposition on a finite state space"]:::proved
  fisslerZiegel["A strictly consistent score for value at risk and expected shortfall"]:::proved
  gaussianExpectedShortfall["Expected shortfall of a Gaussian loss"]:::proved
  glostenMilgromQuote["Glosten–Milgrom bid and ask quotes"]:::proved
  hestonBsMarketLimit["As vol-of-vol vanishes the Heston transform is a Black–Scholes price"]:::proved
  heynenKatIndependent["Heynen–Kat two-asset options with independent drivers"]:::proved
  insuredMarket["The insured market and its Esscher pricing measure"]:::proved
  itoFormula2d["Two-process Itô formula"]:::proved
  itoFormulaLocalContdiff["Itô's formula for spatially twice continuously differentiable functions"]:::proved
  itoProductRule["Itô's product rule"]:::proved
  jumpDiffusionMarket["The jump-diffusion market at one date"]:::proved
  kellyIsLogOptimal["The Kelly wealth is the numéraire portfolio of the betting market"]:::proved
  kellyPositionPricingProbability["The physical and pricing probabilities determine the Kelly position"]:::proved
  kyleEquilibriumUnique["Uniqueness of the Kyle equilibrium"]:::proved
  kylePermanentImpactNoManipulation["Kyle's equilibrium slope, as a constant propagator, admits no price manipulation"]:::proved
  largePortfolioLimit["Vasicek's large-portfolio limit"]:::proved
  mertonCalibration["Unique Merton calibration from equity value and volatility"]:::proved
  mertonCreditSpread["Merton's credit spread"]:::proved
  nettedFirstToDefaultCloseout["First-to-default CVA and DVA from a cashflow book"]:::proved
  smileNoArbitrage["Roper's converse: every normalised call price function is a market's"]:::proved
  sviTailCondition["The tail condition for raw SVI and butterfly-free slices"]:::proved
  timeDependentVolMarket["Black–Scholes with a deterministic volatility clock is a market"]:::proved
  trinomialMomentMatching["Trinomial lattice step as a pricing measure"]:::proved
  wrongWayGridCva["Wrong-way risk correction on a default grid"]:::proved
  americanPutBoundarySpeed["Strictly negative speed of the exercise boundary of a classical solution"]:::proved
  americanPutInteriorPde["The American put price solves the pricing equation in the continuation region"]:::proved
  americanPutSmoothFit["Smooth fit for the American put"]:::proved
  binomialAmericanHedge["The binomial exercise hedge with predictable consumption"]:::proved
  brownianClaimReplication["Replication at a proposed price"]:::proved
  bsPricingMeasureUniqueGeneral["Black–Scholes uniqueness for every pricing measure"]:::proved
  cashflowStoppingCutoffRecursion["Dated cashflow valuation through a stopping time"]:::proved
  cdsSpreadExposureCorrection["One-period CDS spread and the dependence correction"]:::proved
  dcfFundamentalResidual["The residual of a deflated firm value is a nonnegative martingale"]:::proved
  dcfFundamentalTransversality["Transversality selects the fundamental value"]:::proved
  equicorrelatedGaussianEsMinimum["Equal weights minimize expected shortfall under equicorrelation"]:::proved
  gaussianExpectedShortfallHedge["The Gaussian expected-shortfall hedge ratio"]:::proved
  gaussianMarkowitzEs["Markowitz conditions for Gaussian portfolio expected shortfall"]:::proved
  jumpDiffusionMarketIncomplete["The jump-diffusion market has two pricing measures"]:::proved
  liquidationFirstPassage["Liquidation before maturity as first passage"]:::proved
  perpetualAmerican["Perpetual American option"]:::proved
  quotesMarketRealisation["Arbitrage-free call quotes are the prices of a market"]:::proved
  sviMarketRealisation["A butterfly-free SVI slice is a market"]:::proved
  americanPutBoundaryContinuous["Continuity of the American put exercise boundary"]:::proved
  americanPutGapCompleteMonotonicityObstruction["A Pick obstruction for the American put boundary gaps"]:::proved
  americanPutStockBoundaryCurvature["Strict convexity of the exercise boundary in stock units for a classical solution"]:::proved
  binomialExerciseLeastHedgingCapital["The binomial exercise value is the least hedging capital"]:::proved
  bsArbitrageFreePrice["The Black–Scholes call price and its stock hedge"]:::proved
  bsCallWealth["The admissible wealth process for a Black–Scholes call"]:::proved
  americanPutFreeBoundarySolution["The American put price solves the free-boundary problem"]:::proved
  americanPutBoundaryConvex["Convexity of the American put exercise boundary"]:::proved
  americanPutBoundaryHypertranscendental["Hypertranscendence of the American put exercise boundary"]:::proved
  americanPutLateMaturityConvexity["Strict convexity of the American put boundary beyond an explicit maturity"]:::proved
  americanPutPriceC1["The canonical American put market price is jointly C¹ at positive maturities"]:::proved
  americanPutSmoothBoundary["Smoothness of the American put exercise boundary"]:::proved
  subgraph frontier_choiceDynamic["⏳ frontier · Choice · Dynamic choice"]
    relaxedControlledDiffusion["Relaxed controlled diffusions"]:::frontier
    logOptimalNumeraire["Log-optimal portfolio is the numéraire"]:::frontier
    mertonPortfolioFraction["Merton myopic risky fraction"]:::frontier
    timeInconsistentEquilibrium["Relaxed equilibria under time inconsistency"]:::frontier
  end
  subgraph frontier_market["⏳ frontier · Positions and markets"]
    delbaenSchachermayer["Delbaen–Schachermayer: no free lunch with vanishing risk"]:::frontier
  end
  subgraph frontier_probabilityBrownian["⏳ frontier · Probability · Brownian calculus"]
    pathSignature["Signatures of paths"]:::frontier
    bracketQuadraticVariation["Bracket is the quadratic variation of an Itô integral"]:::frontier
    clarkOcone["L¹ martingale representation and Clark–Ocone"]:::frontier
    expectedSignatureMomentProblem["Expected signature of stopped Brownian motion"]:::frontier
    feynmanKacVariableCoefficient["Variable-coefficient Feynman–Kac"]:::frontier
    itoIntegralHorizonFree["The Itô integral of a continuous integrand on every horizon at once"]:::frontier
    lawIteratedLogarithm["Law of the iterated logarithm"]:::frontier
    martingaleRepresentationVector["Vector martingale representation"]:::frontier
    reflectedSdeSolution["Reflected SDEs: existence and uniqueness"]:::frontier
  end
  subgraph frontier_probabilityGaussian["⏳ frontier · Probability · Gaussian analysis"]
    weakForwardFlowGaussian["A constant-coefficient weak forward flow is the initial law convolved with a Gaussian"]:::frontier
  end
  subgraph frontier_probabilityJumps["⏳ frontier · Probability · Jumps"]
    itoLevyFormula["Itô–Lévy change of variables"]:::frontier
    stochasticFubiniLevy["Stochastic Fubini for Itô–Lévy integrals"]:::frontier
  end
  subgraph frontier_probabilityMartingales["⏳ frontier · Probability · Continuous martingales"]
    markovMartingale["Markov martingales"]:::frontier
    semimartingaleIntegral["The stochastic integral against a semimartingale"]:::frontier
  end
  subgraph frontier_riskAggregation["⏳ frontier · Risk · Aggregation and diversification"]
    convexOrderMinimalSum["Convex-order minimal sums"]:::frontier
    uniformConvexCompleteMixability["Complete mixability of uniform laws on convex bodies"]:::frontier
  end
  subgraph frontier_riskInsurance["⏳ frontier · Risk · Collective risk theory"]
    optimalDividendProblem["Optimal dividend problems"]:::frontier
    multidimensionalDividendBoundary["Optimal dividends of several insurers on the free boundary"]:::frontier
  end
  subgraph frontier_riskMeasures["⏳ frontier · Risk · Risk measures"]
    delbaenRepresentation["Delbaen's representation of coherent risk measures"]:::frontier
    kusuoka["Kusuoka representation"]:::frontier
  end
  subgraph frontier_statistics["⏳ frontier · Statistics"]
    marchenkoPasturLaw["The Marchenko–Pastur law"]:::frontier
    zakaiEquation["The Zakai equation"]:::frontier
    zakaiUniquenessSingularControl["Zakai uniqueness under singular control"]:::frontier
  end
  subgraph frontier_valuationAmerican["⏳ frontier · Valuation · American options and optimal stopping"]
    americanPutSuperhedgingPrice["The American put value is the superhedging price"]:::frontier
    longstaffSchwartz["Longstaff–Schwartz regression for American options"]:::frontier
    robustAmericanIrregularDuality["Robust American hedging with irregular payoffs"]:::frontier
    shoutFloorValue["The shout floor is the at-the-money put when r ≤ q"]:::frontier
  end
  subgraph frontier_valuationDefault["⏳ frontier · Valuation · Credit"]
    supercooledStefanSolution["Physical solutions of the supercooled Stefan problem"]:::frontier
    stefanUniqueness["Stefan uniqueness with accumulating jumps"]:::frontier
  end
  subgraph frontier_valuationDiffusions["⏳ frontier · Valuation · Black–Scholes and Bachelier"]
    asianConditioningBound["Conditional variance of the average-strike payoff difference"]:::frontier
    barrierLookbackClosedForms["Barrier and lookback closed forms"]:::frontier
    discreteHedgeExpectedShortfall["Expected shortfall of a discretely rebalanced delta hedge"]:::frontier
    finiteDifferenceScheme["Finite-difference schemes for the Black–Scholes equation"]:::frontier
    twoAssetOptionFormulas["Stulz and Heynen–Kat two-asset formulas"]:::frontier
  end
  subgraph frontier_valuationForwards["⏳ frontier · Valuation · Forwards, FX and commodities"]
    futuresForwardConvexity["Futures–forward convexity adjustment"]:::frontier
    siegelParadox["Siegel's paradox"]:::frontier
  end
  subgraph frontier_valuationGeneral["⏳ frontier · Valuation · Arbitrage pricing"]
    semistaticFtap["Semistatic FTAP with entropy"]:::frontier
  end
  subgraph frontier_valuationJumps["⏳ frontier · Valuation · Jump models"]
    esscherEmmLevy["Esscher EMM for exponential-Lévy markets"]:::frontier
    kouJumpDiffusion["Kou double-exponential jump-diffusion"]:::frontier
    mertonPide["Merton PIDE"]:::frontier
    varianceGammaCall["Variance-gamma European call"]:::frontier
  end
  subgraph frontier_valuationModelFree["⏳ frontier · Valuation · Static replication and model-free bounds"]
    nondominatedModel["Nondominated models"]:::frontier
    rawFiltrationMimickingMartingale["Mimicking Markov martingales for the raw filtration"]:::frontier
  end
  subgraph frontier_valuationSmile["⏳ frontier · Valuation · The smile"]
    sabrModel["The SABR model"]:::frontier
    sabrRightTailCorrection["SABR right tail: the k^{3/2} correction"]:::frontier
  end
  subgraph frontier_valuationTerm["⏳ frontier · Valuation · Interest rates"]
    affineTermStructure["Affine term structure"]:::frontier
    hjmBondDynamics["HJM bond-price dynamics"]:::frontier
    hjmDriftCondition["HJM drift condition"]:::frontier
    hjmLogBondDynamics["HJM log-bond dynamics"]:::frontier
    hjmMusiela["HJM Musiela parametrization"]:::frontier
    hjmShortRate["HJM induces a short-rate model"]:::frontier
    jarrowYildirimIndexSde["Jarrow–Yildirim level-index and forward-index dynamics on a common filtration"]:::frontier
  end
  subgraph frontier_valuationTrees["⏳ frontier · Valuation · Trees"]
    robustBinomialDuality["Quasi-sure duality for the robust multi-period binomial model"]:::frontier
  end
  subgraph frontier_valuationVolatility["⏳ frontier · Valuation · Volatility models"]
    stochasticVolterraEquation["Stochastic Volterra equations"]:::frontier
    batesCf["Bates European call pricing"]:::frontier
    cevCall["CEV European call"]:::frontier
    dupireLocalVol["Dupire local volatility"]:::frontier
    roughHestonPathwiseUniqueness["Rough-Heston pathwise uniqueness"]:::frontier
    sabrHagan["SABR Hagan asymptotic implied vol"]:::frontier
    schrodingerSpxVix["Schrödinger calibration of SPX/VIX"]:::frontier
  end

  contract --> americanPrice
  contractValue --> americanPrice
  market --> americanPrice
  americanPutFreeBoundaryProblem --> americanPutSmoothSolution
  brownianMotion --> brownianFamily
  contract --> bsCallPrice
  contractValue --> bsCallPrice
  emm --> calibratedMartingaleMeasures
  convexRiskMeasure --> coherentRiskMeasure
  brownianMotion --> commonFiltrationItoIntegral
  hestonAffineIntercept --> hestonTransform
  brownianMotion --> hjmModel
  brownianNaturalFiltration --> hjmModel
  standardNormalCdf --> mertonDefaultProbability
  contractValue --> pricingFunctional
  market --> pricingFunctional
  market --> pricingMeasure
  standardNormalCdf --> realErf
  rawSvi --> sviDurrlemanFunction
  quantile --> valueAtRisk
  brownianMotion --> wienerIntegral
  coinFlipMeasure --> americanPriceSnellEnvelope
  crrRiskNeutralProbability --> americanPriceSnellEnvelope
  snellEnvelope --> americanPriceSnellEnvelope
  statePricePricing --> americanPriceSnellEnvelope
  productPathConditioning --> americanPriceSnellEnvelope
  americanPutFreeBoundaryProblem --> americanPutBoundaryMonotone
  americanPutValue --> americanPutSpotConvexity
  americanPutValue --> americanPutVerification
  emm --> attainableClaim
  martingaleTransform --> attainableClaim
  stiemke --> attainableClaim
  americanPutValue --> bermudanApproximation
  contract --> bermudanCallableSnell
  snellEnvelope --> bermudanCallableSnell
  snellEnvelope --> bermudanSnellEnvelope
  coinFlipMeasure --> binomialBarrierReflection
  coinFlipMeasure --> binomialRepresentation
  productPathConditioning --> binomialRepresentation
  kktSufficiency --> blackLittermanScalarMixedEstimation
  constantRateFactor --> bondImmunization
  contract --> bondImmunization
  contractValue --> bondImmunization
  carrMadan --> breedenLitzenberger
  brownianMotion --> brownianDoobMaximal
  doobMaximalInequality --> brownianDoobMaximal
  brownianMotion --> brownianNowhereDifferentiable
  standardNormalCdf --> bsDelta
  standardNormalCdf --> bsPde
  portfolioVariance --> buhlmannCredibility
  portfolioVariance --> capmEquilibrium
  affineBondPde --> cirBondPde
  cirBondLoadings --> cirBondPde
  sharpeRatio --> cmlRiskFreeMix
  coinFlipMeasure --> coinFlipMarkov
  markovPathMeasure --> coinFlipMarkov
  jumpDiffusionLogReturn --> compensatedClaimsMartingale
  compoundPoissonWald --> compensatedClaimsMartingale
  poissonRandomMeasure --> compensatedPoissonIntegral
  isometryExtension --> compensatedPoissonIntegral
  completeMixability --> completeMixConvexOrderMinimum
  convexOrder --> completeMixConvexOrderMinimum
  emm --> continuousFtap
  martingaleTransform --> continuousFtap
  localMartingale --> continuousNflvr
  nflvr --> continuousNflvr
  compoundPoissonWald --> cramerLundbergClaims
  riskNeutralTransversality --> dcfConstantCostCounterexample
  productPathConditioning --> dcfConstantCostCounterexample
  dcfDiscountDenominator --> dcfFiniteContinuation
  dcfDiscountDenominator --> dcfGainsEmm
  emm --> dcfGainsEmm
  dcfTrinomialFactors --> dcfRecombiningCashFlow
  productPathConditioning --> dcfRecombiningCashFlow
  emm --> dmwMultiAsset
  martingaleTransform --> dmwMultiAsset
  lundbergAdjustmentCoefficient --> embeddedRuinBound
  exponentialMartingaleIndependentIncrements --> embeddedRuinBound
  expectedUtility --> entropicRiskCertaintyEquivalent
  equicorrelationMatrix --> equicorrelatedFlatIndexVariance
  equicorrelationMatrix --> equicorrelatedSystematicFloor
  equicorrelationMatrix --> equicorrelationPsd
  expectedUtility --> expectedUtilityAxioms
  expectedUtility --> expectedUtilityIntegral
  localMartingale --> extremeLocalMartingale
  localMartingale --> finiteVariationLocalMartingale
  emm --> firstFtap
  martingaleTransform --> firstFtap
  stiemke --> firstFtap
  changeOfNumeraire --> forwardMeasure
  copula --> frechetHoeffding
  fxForward --> futuresBasisConvergence
  quantile --> gaussianQuantile
  sharpeRatio --> hansenJagannathanBound
  standardNormalCdf --> impliedVolExistence
  hazardSurvival --> intensityDefaultModel
  jumpDiffusionLogReturn --> jumpDiffusionLaw
  blackScholesLaw --> jumpDiffusionMixing
  standardNormalCdf --> jumpDiffusionMixing
  compoundPoissonMgf --> jumpDiffusionMixing
  statePricePricing --> kellyEvenMoneySigmoidPricing
  kellyCriterion --> kellyEvenMoneySigmoidPricing
  utilityStatePriceDensity --> kellyEvenMoneySigmoidPricing
  kellyCriterion --> kellyFixedFractionHorizon
  contract --> keyRateDuration
  contractValue --> keyRateDuration
  quantile --> largePoolLoss
  standardNormalCdf --> largePoolLoss
  brownianMotion --> levyCharacterization
  localMartingale --> levyCharacterization
  constantRateFactor --> lifeInsuranceEpv
  contract --> lifeInsuranceEpv
  contractValue --> lifeInsuranceEpv
  survivalFunction --> lifeInsuranceEpv
  snellEnvelope --> longstaffSchwartzPopulation
  chainLadderPrediction --> mackChainLadder
  emm --> mackChainLadder
  markovPathMeasure --> markovPathLaw
  portfolioVariance --> markowitzKktNecessity
  portfolioVariance --> markowitzLagrangian
  kktSufficiency --> markowitzLagrangian
  hazardSurvival --> marshallOlkin
  survivalFunction --> marshallOlkin
  doobMaximalInequality --> martingaleConvergence
  jumpDiffusionLogReturn --> mertonRiskNeutralDrift
  compoundPoissonMgf --> mertonRiskNeutralDrift
  exponentialMartingaleIndependentIncrements --> mertonRiskNeutralDrift
  standardNormalCdf --> oneFactorCopulaDefault
  compoundPoissonWald --> panjerMean
  panjerRecursion --> panjerMean
  poissonProcess --> poissonInterarrivalIid
  poissonProcess --> poissonProcessWald
  compoundPoissonWald --> poissonProcessWald
  contract --> premiumIsPrice
  contractValue --> premiumIsPrice
  survivalFunction --> premiumIsPrice
  brownianMotion --> pricingEquationDirichlet
  feynmanKacHeatEq --> pricingEquationDirichlet
  brownianMotion --> purgedCvIndependence
  brownianMotion --> quadraticVariation
  quantile --> quantileConvergenceInDistribution
  quantile --> quantileTransform
  brownianMotion --> reflectionPrinciple
  riskContribution --> riskParityFoc
  riskContribution --> riskParityNAsset
  snellEnvelope --> scheduledSnellPredictableAntitone
  portfolioVariance --> singleIndexVarianceByBeta
  snellEnvelope --> snellDoobDecomposition
  doobDecomposition --> snellDoobDecomposition
  snellEnvelope --> snellEnvelope
  snellEnvelope --> snellOptionalSampling
  rawSvi --> ssviSliceIsRawSvi
  contract --> staticParity
  contractValue --> staticParity
  brownianMotion --> strongMarkov
  superhedgingPriceLowerBound --> superhedgingDuality
  survivalFunction --> survivalModel
  survivalProbability --> survivalModel
  rawSvi --> sviPositiveVariance
  hazardSurvival --> thieleReserve
  contract --> trancheLegPrice
  contractValue --> trancheLegPrice
  riskContribution --> twoAssetRiskParity
  portfolioVariance --> uncorrelatedPortfolioDiversification
  contractValue --> unilateralCva
  hazardSurvival --> unilateralCva
  standardNormalCdf --> unilateralCva
  v3PositionValue --> uniswapV3CoveredCall
  emm --> varianceOptimalHedging
  jumpDiffusionLogReturn --> varianceSwapJumpBias
  compoundPoissonMgf --> varianceSwapJumpBias
  riskContribution --> varianceVarRiskParity
  affineBondPde --> vasicekBondPde
  brownianMotion --> willowTreeBrownianCovariance
  americanPrice --> canonicalAmericanPrice
  brownianMotion --> canonicalAmericanPrice
  market --> canonicalAmericanPrice
  dcfFiniteContinuation --> dcfFundamentalDeflatedValue
  contractValue --> exDividendPrice
  market --> exDividendPrice
  pricingFunctional --> exDividendPrice
  valueAtRisk --> expectedShortfall
  copula --> gaussianFactorCopula
  quantile --> gaussianFactorCopula
  standardNormalCdf --> gaussianFactorCopula
  quantileTransform --> gaussianFactorCopula
  brownianMotion --> itoIntegralClm
  brownianNaturalFiltration --> itoIntegralClm
  commonFiltrationItoIntegral --> itoIntegralClm
  isometryExtension --> itoIntegralClm
  brownianMotion --> localItoPathwiseSquareIntegrable
  commonFiltrationItoIntegral --> localItoPathwiseSquareIntegrable
  market --> marketUpperPrice
  pricingFunctional --> marketUpperPrice
  pricingMeasure --> marketUpperPrice
  contract --> stockPriceModel
  market --> stockPriceModel
  pricingFunctional --> stockPriceModel
  pricingMeasure --> stockPriceModel
  blackScholesLaw --> aaveHealthFactorBound
  mertonDefaultProbability --> aaveHealthFactorBound
  standardNormalCdf --> aaveHealthFactorBound
  blackScholesLaw --> aaveLiquidationKmv
  mertonDefaultProbability --> aaveLiquidationKmv
  standardNormalCdf --> aaveLiquidationKmv
  americanPutValue --> americanPutDominatesEuropean
  brownianMotion --> americanPutDominatesEuropean
  brownianNaturalFiltration --> americanPutDominatesEuropean
  commonFiltrationItoIntegral --> americanPutDominatesEuropean
  continuousDoleansExponential --> americanPutDominatesEuropean
  contract --> americanPutDominatesEuropean
  contractValue --> americanPutDominatesEuropean
  gbm --> americanPutDominatesEuropean
  market --> americanPutDominatesEuropean
  pricingFunctional --> americanPutDominatesEuropean
  americanPutFreeBoundaryProblem --> americanPutObstacleComparison
  americanPutSmoothSolution --> americanPutObstacleComparison
  americanPutFreeBoundaryProblem --> americanPutTimeMonotonicity
  americanPutSmoothSolution --> americanPutTimeMonotonicity
  americanPrice --> americanPutTotalReturnMarket
  americanPutValue --> americanPutTotalReturnMarket
  brownianMotion --> americanPutTotalReturnMarket
  contract --> americanPutTotalReturnMarket
  contractValue --> americanPutTotalReturnMarket
  market --> americanPutTotalReturnMarket
  pricingMeasure --> americanPutTotalReturnMarket
  exponentialMartingaleIndependentIncrements --> americanPutTotalReturnMarket
  americanPutValue --> americanPutWaitingInequality
  brownianMotion --> americanPutWaitingInequality
  snellEnvelope --> americanPutWaitingInequality
  bermudanApproximation --> americanPutWaitingInequality
  bermudanSnellEnvelope --> americanPutWaitingInequality
  contract --> aptPricing
  contractValue --> aptPricing
  market --> aptPricing
  pricingFunctional --> aptPricing
  pricingMeasure --> aptPricing
  brownianMotion --> asianPriceBounds
  brownianNaturalFiltration --> asianPriceBounds
  contract --> asianPriceBounds
  contractValue --> asianPriceBounds
  gbm --> asianPriceBounds
  market --> asianPriceBounds
  pricingFunctional --> asianPriceBounds
  pricingMeasure --> asianPriceBounds
  standardNormalCdf --> asianPriceBounds
  exponentialMartingaleIndependentIncrements --> asianPriceBounds
  brownianMotion --> bachelierCall
  brownianNaturalFiltration --> bachelierCall
  contract --> bachelierCall
  contractValue --> bachelierCall
  market --> bachelierCall
  pricingFunctional --> bachelierCall
  standardNormalCdf --> bachelierCall
  contract --> balancerInvariant
  contractValue --> balancerInvariant
  market --> balancerInvariant
  pricingFunctional --> balancerInvariant
  americanPrice --> binomialAmericanMarket
  coinFlipMeasure --> binomialAmericanMarket
  contract --> binomialAmericanMarket
  contractValue --> binomialAmericanMarket
  crrRiskNeutralProbability --> binomialAmericanMarket
  market --> binomialAmericanMarket
  snellEnvelope --> binomialAmericanMarket
  statePricePricing --> binomialAmericanMarket
  americanPriceSnellEnvelope --> binomialAmericanMarket
  snellEnvelope --> binomialAmericanMarket
  coinFlipMeasure --> binomialKnockInMarket
  contract --> binomialKnockInMarket
  contractValue --> binomialKnockInMarket
  crrRiskNeutralProbability --> binomialKnockInMarket
  market --> binomialKnockInMarket
  pricingFunctional --> binomialKnockInMarket
  pricingMeasure --> binomialKnockInMarket
  binomialBarrierReflection --> binomialKnockInMarket
  productPathConditioning --> binomialKnockInMarket
  blackScholesLaw --> black76Caplet
  contract --> black76Caplet
  contractValue --> black76Caplet
  standardNormalCdf --> black76Caplet
  forwardMeasure --> black76Caplet
  completeMixability --> boundedLawCompleteMixability
  quantile --> boundedLawCompleteMixability
  quantileTransform --> boundedLawCompleteMixability
  brownianMotion --> bracketCompensator
  brownianNaturalFiltration --> bracketCompensator
  commonFiltrationItoIntegral --> bracketCompensator
  isometryExtension --> bracketCompensator
  blackScholesLaw --> bsCanonicalDelta
  bsCallPrice --> bsCanonicalDelta
  contract --> bsCanonicalDelta
  contractValue --> bsCanonicalDelta
  standardNormalCdf --> bsCanonicalDelta
  bsDelta --> bsCanonicalDelta
  portfolioVariance --> capmFromSharpeStationarity
  capmEquilibrium --> capmFromSharpeStationarity
  blackScholesLaw --> carrLeeMoment
  contract --> carrLeeMoment
  contractValue --> carrLeeMoment
  market --> carrLeeMoment
  pricingFunctional --> carrLeeMoment
  pricingMeasure --> carrLeeMoment
  standardNormalCdf --> carrLeeMoment
  changeOfNumeraire --> cmsConvexityAdjustment
  forwardMeasure --> cmsConvexityAdjustment
  coherentRiskMeasure --> coherentRiskRepresentation
  convexRiskMeasure --> coherentRiskRepresentation
  coneSeparation --> coherentRiskRepresentation
  emm --> conditionalExpectationPricingMeasure
  market --> conditionalExpectationPricingMeasure
  pricingMeasure --> conditionalExpectationPricingMeasure
  admissibleGain --> continuousPriceInterval
  boundedReplication --> continuousPriceInterval
  localMartingale --> continuousPriceInterval
  nflvr --> continuousPriceInterval
  continuousNflvr --> continuousPriceInterval
  admissibleGain --> continuousSecondFtap
  boundedReplication --> continuousSecondFtap
  localMartingale --> continuousSecondFtap
  nflvr --> continuousSecondFtap
  continuousNflvr --> continuousSecondFtap
  localMartingale --> continuousSuperhedging
  nflvr --> continuousSuperhedging
  continuousNflvr --> continuousSuperhedging
  mertonDefaultProbability --> creditPortfolioIsMerton
  quantile --> creditPortfolioIsMerton
  standardNormalCdf --> creditPortfolioIsMerton
  blackScholesLaw --> crrBsCallRate
  coinFlipMeasure --> crrBsCallRate
  contract --> crrBsCallRate
  contractValue --> crrBsCallRate
  crrRiskNeutralProbability --> crrBsCallRate
  standardNormalCdf --> crrBsCallRate
  statePricePricing --> crrBsCallRate
  productPathConditioning --> crrBsCallRate
  staticParity --> crrBsCallRate
  blackScholesLaw --> crrBsConvergence
  coinFlipMeasure --> crrBsConvergence
  contract --> crrBsConvergence
  contractValue --> crrBsConvergence
  crrRiskNeutralProbability --> crrBsConvergence
  standardNormalCdf --> crrBsConvergence
  statePricePricing --> crrBsConvergence
  productPathConditioning --> crrBsConvergence
  staticParity --> crrBsConvergence
  contractValue --> cvaIsPrice
  market --> cvaIsPrice
  pricingFunctional --> cvaIsPrice
  dcfDiscountDenominator --> dcfDeflatedTransversality
  riskNeutralTransversality --> dcfDeflatedTransversality
  dcfFiniteContinuation --> dcfDeflatedTransversality
  dcfDiscountDenominator --> dcfFtap
  emm --> dcfFtap
  dcfGainsEmm --> dcfFtap
  dmwMultiAsset --> dcfFtap
  dcfDiscountDenominator --> dcfFtapContinuation
  emm --> dcfFtapContinuation
  dcfFiniteContinuation --> dcfFtapContinuation
  dcfGainsEmm --> dcfFtapContinuation
  dcfDiscountDenominator --> dcfFtapIntegrable
  emm --> dcfFtapIntegrable
  dcfGainsEmm --> dcfFtapIntegrable
  dmwMultiAsset --> dcfFtapIntegrable
  martingaleTransform --> dcfFtapIntegrable
  dcfDiscountDenominator --> dcfRiskFreeDebtInterest
  emm --> dcfRiskFreeDebtInterest
  dcfGainsEmm --> dcfRiskFreeDebtInterest
  riskNeutralTransversality --> dcfTransversalityUniformIntegrability
  dcfFiniteContinuation --> dcfTransversalityUniformIntegrability
  costOfCapital --> dcfValuation
  dcfDiscountDenominator --> dcfValuation
  dcfFiniteContinuation --> dcfValuation
  emm --> dmwFtap
  market --> dmwFtap
  pricingMeasure --> dmwFtap
  dmwMultiAsset --> dmwFtap
  martingaleTransform --> dmwFtap
  brownianMotion --> dupireZeroRates
  brownianNaturalFiltration --> dupireZeroRates
  commonFiltrationItoIntegral --> dupireZeroRates
  carrMadan --> dupireZeroRates
  isometryExtension --> dupireZeroRates
  emm --> dynamicSuperhedging
  martingaleTransform --> dynamicSuperhedging
  superhedgingDuality --> dynamicSuperhedging
  contract --> esscherPremiumIsPrice
  contractValue --> esscherPremiumIsPrice
  market --> esscherPremiumIsPrice
  pricingFunctional --> esscherPremiumIsPrice
  expectedUtility --> expectedUtilityRiskAversion
  entropicRiskCertaintyEquivalent --> expectedUtilityRiskAversion
  finiteStationaryDistribution --> finiteChainVisitConvergence
  markovPathMeasure --> finiteChainVisitConvergence
  markovPathLaw --> finiteChainVisitConvergence
  contract --> finiteCompleteSuperhedging
  contractValue --> finiteCompleteSuperhedging
  market --> finiteCompleteSuperhedging
  pricingFunctional --> finiteCompleteSuperhedging
  pricingMeasure --> finiteCompleteSuperhedging
  statePricePricing --> finiteCompleteSuperhedging
  superhedgingDuality --> finiteCompleteSuperhedging
  superhedgingPriceLowerBound --> finiteCompleteSuperhedging
  brownianMotion --> firstPassageIncrement
  standardNormalCdf --> firstPassageIncrement
  reflectionPrinciple --> firstPassageIncrement
  strongMarkov --> firstPassageIncrement
  portfolioVariance --> gaussianPortfolioVar
  quantile --> gaussianPortfolioVar
  valueAtRisk --> gaussianPortfolioVar
  gaussianQuantile --> gaussianPortfolioVar
  brownianMotion --> girsanovBrownianCharacterisation
  brownianNaturalFiltration --> girsanovBrownianCharacterisation
  commonFiltrationItoIntegral --> girsanovBrownianCharacterisation
  continuousDoleansExponential --> girsanovBrownianCharacterisation
  brownianMotion --> girsanovContinuousEmm
  brownianNaturalFiltration --> girsanovContinuousEmm
  commonFiltrationItoIntegral --> girsanovContinuousEmm
  continuousDoleansExponential --> girsanovContinuousEmm
  emm --> girsanovContinuousEmm
  quantile --> glivenkoCantelli
  monteCarloConsistency --> glivenkoCantelli
  quantileTransform --> glivenkoCantelli
  dcfDiscountDenominator --> gordonGrowthTransversality
  dcfFiniteContinuation --> gordonGrowthTransversality
  emm --> gridReplication
  market --> gridReplication
  pricingFunctional --> gridReplication
  pricingMeasure --> gridReplication
  martingaleTransform --> gridReplication
  hestonAffineIntercept --> hestonPde
  hestonTransform --> hestonPde
  contract --> immunizationMarketPrice
  contractValue --> immunizationMarketPrice
  market --> immunizationMarketPrice
  pricingFunctional --> immunizationMarketPrice
  bondImmunization --> immunizationMarketPrice
  blackScholesLaw --> impliedVolLargeStrike
  contract --> impliedVolLargeStrike
  contractValue --> impliedVolLargeStrike
  market --> impliedVolLargeStrike
  pricingFunctional --> impliedVolLargeStrike
  pricingMeasure --> impliedVolLargeStrike
  standardNormalCdf --> impliedVolLargeStrike
  standardNormalCdf --> impliedVolNewton
  impliedVolExistence --> impliedVolNewton
  admissibleGain --> integrableSuperhedging
  localMartingale --> integrableSuperhedging
  nflvr --> integrableSuperhedging
  continuousNflvr --> integrableSuperhedging
  contract --> interestRateParity
  contractValue --> interestRateParity
  fxForward --> interestRateParity
  market --> interestRateParity
  pricingFunctional --> interestRateParity
  statePricePricing --> interestRateParity
  brownianFamily --> itoFormulaFamilyRandomStart
  brownianMotion --> itoFormulaFamilyRandomStart
  commonFiltrationItoIntegral --> itoFormulaFamilyRandomStart
  isometryExtension --> itoFormulaFamilyRandomStart
  brownianMotion --> itoIntegralMartingale
  brownianNaturalFiltration --> itoIntegralMartingale
  commonFiltrationItoIntegral --> itoIntegralMartingale
  brownianMotion --> itoProcessLocalMartingaleIffZeroDrift
  brownianNaturalFiltration --> itoProcessLocalMartingaleIffZeroDrift
  commonFiltrationItoIntegral --> itoProcessLocalMartingaleIffZeroDrift
  localMartingale --> itoProcessLocalMartingaleIffZeroDrift
  finiteVariationLocalMartingale --> itoProcessLocalMartingaleIffZeroDrift
  isometryExtension --> itoProcessLocalMartingaleIffZeroDrift
  contract --> jumpDiffusionIncompleteness
  contractValue --> jumpDiffusionIncompleteness
  jumpDiffusionLogReturn --> jumpDiffusionIncompleteness
  market --> jumpDiffusionIncompleteness
  pricingFunctional --> jumpDiffusionIncompleteness
  compoundPoissonMgf --> jumpDiffusionIncompleteness
  blackScholesLaw --> jumpDiffusionPrice
  contract --> jumpDiffusionPrice
  contractValue --> jumpDiffusionPrice
  jumpDiffusionLogReturn --> jumpDiffusionPrice
  market --> jumpDiffusionPrice
  pricingFunctional --> jumpDiffusionPrice
  standardNormalCdf --> jumpDiffusionPrice
  compoundPoissonMgf --> jumpDiffusionPrice
  keyRateDuration --> keyRateGridInterpolation
  emm --> kyleMarketPricingMeasure
  market --> kyleMarketPricingMeasure
  pricingMeasure --> kyleMarketPricingMeasure
  forwardMeasure --> lmmForwardMartingale
  localMartingale --> localMartingaleIffZeroDrift
  finiteVariationLocalMartingale --> localMartingaleIffZeroDrift
  coherentRiskMeasure --> logUtilityAcceptance
  expectedUtility --> logUtilityAcceptance
  admissibleGain --> lowerBoundedPriceInterval
  localMartingale --> lowerBoundedPriceInterval
  nflvr --> lowerBoundedPriceInterval
  continuousNflvr --> lowerBoundedPriceInterval
  contract --> lpPositionPrice
  contractValue --> lpPositionPrice
  market --> lpPositionPrice
  pricingFunctional --> lpPositionPrice
  v3PositionValue --> lpPositionPrice
  lundbergAdjustmentCoefficient --> lundbergRuinBound
  embeddedRuinBound --> lundbergRuinBound
  contract --> marginalUtilityIsSdf
  contractValue --> marginalUtilityIsSdf
  market --> marginalUtilityIsSdf
  pricingFunctional --> marginalUtilityIsSdf
  pricingMeasure --> marginalUtilityIsSdf
  utilityStatePriceDensity --> marginalUtilityIsSdf
  blackScholesLaw --> margrabe
  bsCallPrice --> margrabe
  contract --> margrabe
  contractValue --> margrabe
  standardNormalCdf --> margrabe
  esscherTilt --> margrabe
  contract --> marketCallPriceNormalized
  contractValue --> marketCallPriceNormalized
  market --> marketCallPriceNormalized
  pricingFunctional --> marketCallPriceNormalized
  pricingMeasure --> marketCallPriceNormalized
  contract --> marketCallSurface
  contractValue --> marketCallSurface
  market --> marketCallSurface
  pricingFunctional --> marketCallSurface
  pricingMeasure --> marketCallSurface
  breedenLitzenberger --> marketCallSurface
  contract --> marketCarrMadan
  contractValue --> marketCarrMadan
  market --> marketCarrMadan
  pricingFunctional --> marketCarrMadan
  pricingMeasure --> marketCarrMadan
  carrMadan --> marketCarrMadan
  localMartingale --> marketContinuousFtap
  market --> marketContinuousFtap
  nflvr --> marketContinuousFtap
  pricingMeasure --> marketContinuousFtap
  continuousNflvr --> marketContinuousFtap
  emm --> marketFtap
  market --> marketFtap
  pricingMeasure --> marketFtap
  dmwMultiAsset --> marketFtap
  martingaleTransform --> marketFtap
  contract --> marketHansenJagannathan
  contractValue --> marketHansenJagannathan
  market --> marketHansenJagannathan
  pricingFunctional --> marketHansenJagannathan
  pricingMeasure --> marketHansenJagannathan
  sharpeRatio --> marketHansenJagannathan
  hansenJagannathanBound --> marketHansenJagannathan
  admissibleGain --> marketPriceProcess
  boundedReplication --> marketPriceProcess
  contract --> marketPriceProcess
  localMartingale --> marketPriceProcess
  market --> marketPriceProcess
  pricingMeasure --> marketPriceProcess
  contract --> marketSdfCapm
  contractValue --> marketSdfCapm
  market --> marketSdfCapm
  pricingFunctional --> marketSdfCapm
  pricingMeasure --> marketSdfCapm
  sdfCapmHansenJagannathan --> marketSdfCapm
  localMartingale --> marketStaticCalibration
  market --> marketStaticCalibration
  pricingFunctional --> marketStaticCalibration
  pricingMeasure --> marketStaticCalibration
  blackScholesLaw --> mertonStructuralDefault
  mertonDefaultProbability --> mertonStructuralDefault
  standardNormalCdf --> mertonStructuralDefault
  contract --> modelFreeVariance
  contractValue --> modelFreeVariance
  market --> modelFreeVariance
  pricingFunctional --> modelFreeVariance
  pricingMeasure --> modelFreeVariance
  carrMadan --> modelFreeVariance
  market --> monteCarloPricing
  pricingFunctional --> monteCarloPricing
  pricingMeasure --> monteCarloPricing
  monteCarloConsistency --> monteCarloPricing
  brownianMotion --> novikovGirsanov
  brownianNaturalFiltration --> novikovGirsanov
  commonFiltrationItoIntegral --> novikovGirsanov
  continuousDoleansExponential --> novikovGirsanov
  admissibleGain --> oneLawReplication
  localMartingale --> oneLawReplication
  nflvr --> oneLawReplication
  continuousNflvr --> oneLawReplication
  brownianMotion --> physicalMeasurePricing
  brownianNaturalFiltration --> physicalMeasurePricing
  commonFiltrationItoIntegral --> physicalMeasurePricing
  continuousDoleansExponential --> physicalMeasurePricing
  contract --> physicalMeasurePricing
  contractValue --> physicalMeasurePricing
  gbm --> physicalMeasurePricing
  lundbergAdjustmentCoefficient --> poissonRuin
  poissonProcess --> poissonRuin
  embeddedRuinBound --> poissonRuin
  poissonInterarrivalIid --> poissonRuin
  gaussianValueAtRisk --> potentialFutureExposure
  quantile --> potentialFutureExposure
  valueAtRisk --> potentialFutureExposure
  gaussianQuantile --> potentialFutureExposure
  contract --> putCallParity
  contractValue --> putCallParity
  staticParity --> putCallParity
  brownianMotion --> reflectedOuHalfNormal
  brownianNaturalFiltration --> reflectedOuHalfNormal
  commonFiltrationItoIntegral --> reflectedOuHalfNormal
  wienerIntegral --> reflectedOuHalfNormal
  isometryExtension --> reflectedOuHalfNormal
  reflectionPrinciple --> reflectedOuHalfNormal
  market --> revealedMarket
  pricingMeasure --> revealedMarket
  coherentRiskMeasure --> riskMeasureFamilies
  convexRiskMeasure --> riskMeasureFamilies
  quantile --> riskMeasureFamilies
  standardNormalCdf --> riskMeasureFamilies
  entropicRiskCertaintyEquivalent --> riskMeasureFamilies
  snellEnvelope --> scheduledSnellCompensator
  snellDoobDecomposition --> scheduledSnellCompensator
  brownianMotion --> sdePathwiseUniqueness
  brownianNaturalFiltration --> sdePathwiseUniqueness
  commonFiltrationItoIntegral --> sdePathwiseUniqueness
  brownianMotion --> sdeStrongSolution
  brownianNaturalFiltration --> sdeStrongSolution
  commonFiltrationItoIntegral --> sdeStrongSolution
  isometryExtension --> sdeStrongSolution
  emm --> secondFtap
  firstFtap --> secondFtap
  martingaleTransform --> secondFtap
  emm --> secondFtapConverse
  dmwMultiAsset --> secondFtapConverse
  martingaleTransform --> secondFtapConverse
  calibratedMartingaleMeasures --> semistaticNoArbitrage
  emm --> semistaticNoArbitrage
  semistaticStrategy --> semistaticNoArbitrage
  martingaleTransform --> semistaticNoArbitrage
  quantile --> sklar
  quantileTransform --> sklar
  copula --> sklarGeneral
  quantile --> sklarGeneral
  quantileTransform --> sklarGeneral
  brownianMotion --> stochasticFubiniProcess
  commonFiltrationItoIntegral --> stochasticFubiniProcess
  doobMaximalInequality --> stochasticFubiniProcess
  isometryExtension --> stochasticFubiniProcess
  coherentRiskMeasure --> superhedgingCoherent
  convexRiskMeasure --> superhedgingCoherent
  superhedgingDuality --> superhedgingCoherent
  rawSvi --> sviDurrlemanCallConvexity
  standardNormalCdf --> sviDurrlemanCallConvexity
  sviDurrlemanFunction --> sviDurrlemanCallConvexity
  rawSvi --> sviPolynomialSignCertificate
  sviDurrlemanFunction --> sviPolynomialSignCertificate
  sviPositiveVariance --> sviPolynomialSignCertificate
  markowitzLagrangian --> tangentPortfolioEfficient
  quantile --> varNotSubadditive
  valueAtRisk --> varNotSubadditive
  brownianMotion --> vasicekMarket
  brownianNaturalFiltration --> vasicekMarket
  market --> vasicekMarket
  pricingMeasure --> vasicekMarket
  wienerIntegral --> vasicekMarket
  brownianMotion --> vasicekPriceSolvesPde
  brownianNaturalFiltration --> vasicekPriceSolvesPde
  contract --> vasicekPriceSolvesPde
  contractValue --> vasicekPriceSolvesPde
  market --> vasicekPriceSolvesPde
  pricingFunctional --> vasicekPriceSolvesPde
  wienerIntegral --> vasicekPriceSolvesPde
  vasicekBondPde --> vasicekPriceSolvesPde
  brownianMotion --> vasicekShortRateLaw
  wienerIntegral --> vasicekShortRateLaw
  expectedUtility --> vonNeumannMorgenstern
  expectedUtilityAxioms --> vonNeumannMorgenstern
  contract --> zeroCouponBondPrice
  contractValue --> zeroCouponBondPrice
  market --> zeroCouponBondPrice
  pricingFunctional --> zeroCouponBondPrice
  exDividendPrice --> netExDividendValue
  market --> netExDividendValue
  admissibleGain --> admissibleReplication
  boundedReplication --> admissibleReplication
  contract --> admissibleReplication
  localMartingale --> admissibleReplication
  market --> admissibleReplication
  nflvr --> admissibleReplication
  pricingFunctional --> admissibleReplication
  pricingMeasure --> admissibleReplication
  continuousNflvr --> admissibleReplication
  continuousSecondFtap --> admissibleReplication
  americanPrice --> americanPutDiscountedSupermartingale
  americanPutValue --> americanPutDiscountedSupermartingale
  brownianMotion --> americanPutDiscountedSupermartingale
  canonicalAmericanPrice --> americanPutDiscountedSupermartingale
  market --> americanPutDiscountedSupermartingale
  pricingMeasure --> americanPutDiscountedSupermartingale
  snellEnvelope --> americanPutDiscountedSupermartingale
  americanPutSpotConvexity --> americanPutDiscountedSupermartingale
  americanPutTotalReturnMarket --> americanPutDiscountedSupermartingale
  americanPutWaitingInequality --> americanPutDiscountedSupermartingale
  bermudanApproximation --> americanPutDiscountedSupermartingale
  bermudanSnellEnvelope --> americanPutDiscountedSupermartingale
  americanPutFreeBoundaryProblem --> americanPutNearExpiry
  americanPutSmoothSolution --> americanPutNearExpiry
  americanPutObstacleComparison --> americanPutNearExpiry
  americanPrice --> americanPutPremium
  coinFlipMeasure --> americanPutPremium
  contract --> americanPutPremium
  contractValue --> americanPutPremium
  crrRiskNeutralProbability --> americanPutPremium
  emm --> americanPutPremium
  market --> americanPutPremium
  pricingFunctional --> americanPutPremium
  pricingMeasure --> americanPutPremium
  statePricePricing --> americanPutPremium
  binomialAmericanMarket --> americanPutPremium
  productPathConditioning --> americanPutPremium
  admissibleGain --> bachelierPricingLaw
  boundedReplication --> bachelierPricingLaw
  brownianMotion --> bachelierPricingLaw
  brownianNaturalFiltration --> bachelierPricingLaw
  commonFiltrationItoIntegral --> bachelierPricingLaw
  itoIntegralClm --> bachelierPricingLaw
  localMartingale --> bachelierPricingLaw
  market --> bachelierPricingLaw
  nflvr --> bachelierPricingLaw
  pricingMeasure --> bachelierPricingLaw
  continuousNflvr --> bachelierPricingLaw
  continuousSecondFtap --> bachelierPricingLaw
  exponentialMartingaleIndependentIncrements --> bachelierPricingLaw
  isometryExtension --> bachelierPricingLaw
  brownianMotion --> blackScholesMarket
  brownianNaturalFiltration --> blackScholesMarket
  commonFiltrationItoIntegral --> blackScholesMarket
  continuousDoleansExponential --> blackScholesMarket
  gbm --> blackScholesMarket
  market --> blackScholesMarket
  pricingMeasure --> blackScholesMarket
  exponentialMartingaleIndependentIncrements --> blackScholesMarket
  girsanovBrownianCharacterisation --> blackScholesMarket
  admissibleGain --> brownianStockPricingLaw
  boundedReplication --> brownianStockPricingLaw
  brownianMotion --> brownianStockPricingLaw
  brownianNaturalFiltration --> brownianStockPricingLaw
  commonFiltrationItoIntegral --> brownianStockPricingLaw
  itoIntegralClm --> brownianStockPricingLaw
  localMartingale --> brownianStockPricingLaw
  market --> brownianStockPricingLaw
  nflvr --> brownianStockPricingLaw
  pricingMeasure --> brownianStockPricingLaw
  continuousNflvr --> brownianStockPricingLaw
  continuousSecondFtap --> brownianStockPricingLaw
  exponentialMartingaleIndependentIncrements --> brownianStockPricingLaw
  isometryExtension --> brownianStockPricingLaw
  itoIntegralMartingale --> brownianStockPricingLaw
  brownianMotion --> brownianUnhedgeableClaim
  brownianNaturalFiltration --> brownianUnhedgeableClaim
  commonFiltrationItoIntegral --> brownianUnhedgeableClaim
  itoIntegralClm --> brownianUnhedgeableClaim
  isometryExtension --> brownianUnhedgeableClaim
  brownianMotion --> brownianVarianceOptimalHedge
  brownianNaturalFiltration --> brownianVarianceOptimalHedge
  commonFiltrationItoIntegral --> brownianVarianceOptimalHedge
  itoIntegralClm --> brownianVarianceOptimalHedge
  exponentialMartingaleIndependentIncrements --> brownianVarianceOptimalHedge
  isometryExtension --> brownianVarianceOptimalHedge
  blackScholesLaw --> bsCall
  brownianMotion --> bsCall
  brownianNaturalFiltration --> bsCall
  bsCallPrice --> bsCall
  commonFiltrationItoIntegral --> bsCall
  continuousDoleansExponential --> bsCall
  contract --> bsCall
  contractValue --> bsCall
  gbm --> bsCall
  market --> bsCall
  pricingFunctional --> bsCall
  standardNormalCdf --> bsCall
  girsanovBrownianCharacterisation --> bsCall
  physicalMeasurePricing --> bsCall
  exDividendPrice --> cashflowDeflatedGains
  market --> cashflowDeflatedGains
  contract --> cashflowExDividendNumeraire
  exDividendPrice --> cashflowExDividendNumeraire
  market --> cashflowExDividendNumeraire
  changeOfNumeraire --> cashflowExDividendNumeraire
  contract --> cashflowPriceAtDecomposition
  exDividendPrice --> cashflowPriceAtDecomposition
  market --> cashflowPriceAtDecomposition
  pricingFunctional --> cashflowPriceAtDecomposition
  emm --> completeMarketScheduledExerciseHedgeAe
  snellEnvelope --> completeMarketScheduledExerciseHedgeAe
  martingaleTransform --> completeMarketScheduledExerciseHedgeAe
  scheduledSnellCompensator --> completeMarketScheduledExerciseHedgeAe
  scheduledSnellPredictableAntitone --> completeMarketScheduledExerciseHedgeAe
  secondFtapConverse --> completeMarketScheduledExerciseHedgeAe
  blackScholesLaw --> continuousDownOutValue
  brownianMotion --> continuousDownOutValue
  brownianNaturalFiltration --> continuousDownOutValue
  commonFiltrationItoIntegral --> continuousDownOutValue
  continuousDoleansExponential --> continuousDownOutValue
  contract --> continuousDownOutValue
  contractValue --> continuousDownOutValue
  gbm --> continuousDownOutValue
  standardNormalCdf --> continuousDownOutValue
  girsanovBrownianCharacterisation --> continuousDownOutValue
  emm --> continuousGridCompleteness
  localMartingale --> continuousGridCompleteness
  market --> continuousGridCompleteness
  nflvr --> continuousGridCompleteness
  pricingMeasure --> continuousGridCompleteness
  continuousNflvr --> continuousGridCompleteness
  dmwMultiAsset --> continuousGridCompleteness
  martingaleTransform --> continuousGridCompleteness
  secondFtapConverse --> continuousGridCompleteness
  blackScholesLaw --> crrMarketCallLimit
  bsCallPrice --> crrMarketCallLimit
  coinFlipMeasure --> crrMarketCallLimit
  contract --> crrMarketCallLimit
  contractValue --> crrMarketCallLimit
  crrRiskNeutralProbability --> crrMarketCallLimit
  emm --> crrMarketCallLimit
  market --> crrMarketCallLimit
  pricingFunctional --> crrMarketCallLimit
  pricingMeasure --> crrMarketCallLimit
  standardNormalCdf --> crrMarketCallLimit
  statePricePricing --> crrMarketCallLimit
  crrBsCallRate --> crrMarketCallLimit
  dcfFundamentalDeflatedValue --> dcfFundamentalLimit
  dcfFiniteContinuation --> dcfFundamentalLimit
  contract --> dcfMarketPriceAt
  dcfDiscountDenominator --> dcfMarketPriceAt
  emm --> dcfMarketPriceAt
  market --> dcfMarketPriceAt
  pricingFunctional --> dcfMarketPriceAt
  dcfFtapContinuation --> dcfMarketPriceAt
  costOfCapital --> dcfMilesEzzell
  dcfDiscountDenominator --> dcfMilesEzzell
  dcfFiniteContinuation --> dcfMilesEzzell
  dcfValuation --> dcfMilesEzzell
  emm --> dynamicMarketGridSuperhedging
  market --> dynamicMarketGridSuperhedging
  marketUpperPrice --> dynamicMarketGridSuperhedging
  pricingFunctional --> dynamicMarketGridSuperhedging
  pricingMeasure --> dynamicMarketGridSuperhedging
  dmwFtap --> dynamicMarketGridSuperhedging
  dynamicSuperhedging --> dynamicMarketGridSuperhedging
  emm --> dynamicSuperhedgeAttainment
  dynamicSuperhedging --> dynamicSuperhedgeAttainment
  martingaleTransform --> dynamicSuperhedgeAttainment
  glivenkoCantelli --> empiricalCdfStrongLaw
  convexOrder --> esConvexOrder
  expectedShortfall --> esConvexOrder
  quantile --> esConvexOrder
  valueAtRisk --> esConvexOrder
  quantileTransform --> esConvexOrder
  quantile --> eulerAllocation
  riskContribution --> eulerAllocation
  valueAtRisk --> eulerAllocation
  gaussianPortfolioVar --> eulerAllocation
  coherentRiskMeasure --> expectedShortfallCoherent
  convexRiskMeasure --> expectedShortfallCoherent
  expectedShortfall --> expectedShortfallCoherent
  lawInvariant --> expectedShortfallCoherent
  quantile --> expectedShortfallCoherent
  valueAtRisk --> expectedShortfallCoherent
  quantileTransform --> expectedShortfallCoherent
  expectedShortfall --> expectedShortfallDual
  quantile --> expectedShortfallDual
  valueAtRisk --> expectedShortfallDual
  quantileTransform --> expectedShortfallDual
  expectedShortfall --> expectedShortfallMeanEquality
  quantile --> expectedShortfallMeanEquality
  valueAtRisk --> expectedShortfallMeanEquality
  quantileTransform --> expectedShortfallMeanEquality
  expectedShortfall --> expectedShortfallNotElicitable
  quantile --> expectedShortfallNotElicitable
  valueAtRisk --> expectedShortfallNotElicitable
  quantileTransform --> expectedShortfallNotElicitable
  expectedShortfall --> expectileMeanShortfall
  quantile --> expectileMeanShortfall
  valueAtRisk --> expectileMeanShortfall
  quantileTransform --> expectileMeanShortfall
  boundedReplication --> extremeLawUniqueness
  localMartingale --> extremeLawUniqueness
  nflvr --> extremeLawUniqueness
  continuousNflvr --> extremeLawUniqueness
  continuousSecondFtap --> extremeLawUniqueness
  extremeLocalMartingale --> extremeLawUniqueness
  blackScholesLaw --> forwardStartCall
  brownianMotion --> forwardStartCall
  brownianNaturalFiltration --> forwardStartCall
  commonFiltrationItoIntegral --> forwardStartCall
  continuousDoleansExponential --> forwardStartCall
  contract --> forwardStartCall
  contractValue --> forwardStartCall
  gbm --> forwardStartCall
  market --> forwardStartCall
  pricingFunctional --> forwardStartCall
  standardNormalCdf --> forwardStartCall
  girsanovBrownianCharacterisation --> forwardStartCall
  physicalMeasurePricing --> forwardStartCall
  quantile --> gaussianPortfolioVarGradient
  valueAtRisk --> gaussianPortfolioVarGradient
  gaussianPortfolioVar --> gaussianPortfolioVarGradient
  expectedShortfall --> gaussianRiskKktSufficiency
  portfolioVariance --> gaussianRiskKktSufficiency
  quantile --> gaussianRiskKktSufficiency
  valueAtRisk --> gaussianRiskKktSufficiency
  quantileTransform --> gaussianRiskKktSufficiency
  market --> glostenMilgromPricingMeasure
  pricingMeasure --> glostenMilgromPricingMeasure
  conditionalExpectationPricingMeasure --> glostenMilgromPricingMeasure
  coinFlipMeasure --> hedgedPositionRisk
  contract --> hedgedPositionRisk
  contractValue --> hedgedPositionRisk
  crrRiskNeutralProbability --> hedgedPositionRisk
  expectedShortfall --> hedgedPositionRisk
  quantile --> hedgedPositionRisk
  statePricePricing --> hedgedPositionRisk
  valueAtRisk --> hedgedPositionRisk
  binomialRepresentation --> hedgedPositionRisk
  productPathConditioning --> hedgedPositionRisk
  brownianFamily --> hestonCf
  brownianMotion --> hestonCf
  brownianNaturalFiltration --> hestonCf
  commonFiltrationItoIntegral --> hestonCf
  itoIntegralClm --> hestonCf
  isometryExtension --> hestonCf
  itoFormulaFamilyRandomStart --> hestonCf
  sdeStrongSolution --> hestonCf
  brownianMotion --> hjmAffineModels
  brownianNaturalFiltration --> hjmAffineModels
  commonFiltrationItoIntegral --> hjmAffineModels
  hjmModel --> hjmAffineModels
  wienerIntegral --> hjmAffineModels
  isometryExtension --> hjmAffineModels
  zeroCouponBondPrice --> hjmAffineModels
  copula --> hoeffdingCovariance
  quantile --> hoeffdingCovariance
  quantileTransform --> hoeffdingCovariance
  sklar --> hoeffdingCovariance
  contract --> impermanentLoss
  contractValue --> impermanentLoss
  market --> impermanentLoss
  pricingFunctional --> impermanentLoss
  v3PositionValue --> impermanentLoss
  lpPositionPrice --> impermanentLoss
  brownianMotion --> itoFormulaC2
  brownianNaturalFiltration --> itoFormulaC2
  commonFiltrationItoIntegral --> itoFormulaC2
  itoIntegralClm --> itoFormulaC2
  isometryExtension --> itoFormulaC2
  brownianFamily --> itoFormulaFamilyLocalEnergy
  brownianMotion --> itoFormulaFamilyLocalEnergy
  commonFiltrationItoIntegral --> itoFormulaFamilyLocalEnergy
  localItoPathwiseSquareIntegrable --> itoFormulaFamilyLocalEnergy
  isometryExtension --> itoFormulaFamilyLocalEnergy
  itoFormulaFamilyRandomStart --> itoFormulaFamilyLocalEnergy
  contractValue --> jointCvaGrid
  cvaIsPrice --> jointCvaGrid
  contract --> keyRateMarketPrice
  contractValue --> keyRateMarketPrice
  market --> keyRateMarketPrice
  pricingFunctional --> keyRateMarketPrice
  keyRateDuration --> keyRateMarketPrice
  zeroCouponBondPrice --> keyRateMarketPrice
  market --> kyleEquilibrium
  pricingMeasure --> kyleEquilibrium
  kyleMarketPricingMeasure --> kyleEquilibrium
  market --> logOptimalNumeraireOnePeriod
  pricingMeasure --> logOptimalNumeraireOnePeriod
  marginalUtilityIsSdf --> logOptimalNumeraireOnePeriod
  bsCallPrice --> margrabeNumeraire
  changeOfNumeraire --> margrabeNumeraire
  margrabe --> margrabeNumeraire
  brownianMotion --> marketCompleteness
  brownianNaturalFiltration --> marketCompleteness
  commonFiltrationItoIntegral --> marketCompleteness
  contract --> marketCompleteness
  contractValue --> marketCompleteness
  itoIntegralClm --> marketCompleteness
  market --> marketCompleteness
  pricingFunctional --> marketCompleteness
  pricingMeasure --> marketCompleteness
  exponentialMartingaleIndependentIncrements --> marketCompleteness
  isometryExtension --> marketCompleteness
  itoIntegralMartingale --> marketCompleteness
  admissibleGain --> marketContinuousSecondFtap
  boundedReplication --> marketContinuousSecondFtap
  localMartingale --> marketContinuousSecondFtap
  market --> marketContinuousSecondFtap
  nflvr --> marketContinuousSecondFtap
  pricingMeasure --> marketContinuousSecondFtap
  continuousNflvr --> marketContinuousSecondFtap
  continuousSecondFtap --> marketContinuousSecondFtap
  brownianMotion --> marketDupire
  brownianNaturalFiltration --> marketDupire
  contract --> marketDupire
  contractValue --> marketDupire
  market --> marketDupire
  pricingFunctional --> marketDupire
  dupireZeroRates --> marketDupire
  contract --> marketGridSuperhedging
  contractValue --> marketGridSuperhedging
  emm --> marketGridSuperhedging
  market --> marketGridSuperhedging
  marketUpperPrice --> marketGridSuperhedging
  pricingFunctional --> marketGridSuperhedging
  pricingMeasure --> marketGridSuperhedging
  dmwFtap --> marketGridSuperhedging
  superhedgingDuality --> marketGridSuperhedging
  superhedgingPriceLowerBound --> marketGridSuperhedging
  brownianMotion --> martingaleRepresentation
  brownianNaturalFiltration --> martingaleRepresentation
  commonFiltrationItoIntegral --> martingaleRepresentation
  itoIntegralClm --> martingaleRepresentation
  exponentialMartingaleIndependentIncrements --> martingaleRepresentation
  isometryExtension --> martingaleRepresentation
  market --> oneDateMarket
  pricingMeasure --> oneDateMarket
  revealedMarket --> oneDateMarket
  finiteStationaryDistribution --> perronFrobeniusMarkov
  markovPathMeasure --> perronFrobeniusMarkov
  finiteChainVisitConvergence --> perronFrobeniusMarkov
  markovPathLaw --> perronFrobeniusMarkov
  blackScholesLaw --> piterbargCounterexample
  contract --> piterbargCounterexample
  contractValue --> piterbargCounterexample
  expMomentIndex --> piterbargCounterexample
  market --> piterbargCounterexample
  pricingFunctional --> piterbargCounterexample
  pricingMeasure --> piterbargCounterexample
  standardNormalCdf --> piterbargCounterexample
  stockPriceModel --> piterbargCounterexample
  impliedVolExistence --> piterbargCounterexample
  impliedVolLargeStrike --> piterbargCounterexample
  revealedMarket --> piterbargCounterexample
  blackScholesLaw --> piterbargCriterion
  contract --> piterbargCriterion
  contractValue --> piterbargCriterion
  expMomentIndex --> piterbargCriterion
  market --> piterbargCriterion
  pricingFunctional --> piterbargCriterion
  pricingMeasure --> piterbargCriterion
  standardNormalCdf --> piterbargCriterion
  stockPriceModel --> piterbargCriterion
  impliedVolExistence --> piterbargCriterion
  impliedVolLargeStrike --> piterbargCriterion
  revealedMarket --> piterbargCriterion
  expectedShortfall --> quantileElicitability
  quantile --> quantileElicitability
  valueAtRisk --> quantileElicitability
  quantileTransform --> quantileElicitability
  expectedShortfall --> rockafellarUryasev
  quantile --> rockafellarUryasev
  valueAtRisk --> rockafellarUryasev
  quantileTransform --> rockafellarUryasev
  brownianMotion --> runningMinimumDrift
  brownianNaturalFiltration --> runningMinimumDrift
  commonFiltrationItoIntegral --> runningMinimumDrift
  continuousDoleansExponential --> runningMinimumDrift
  standardNormalCdf --> runningMinimumDrift
  girsanovBrownianCharacterisation --> runningMinimumDrift
  reflectionPrinciple --> runningMinimumDrift
  brownianMotion --> schwartzCommodityFutures
  contract --> schwartzCommodityFutures
  contractValue --> schwartzCommodityFutures
  market --> schwartzCommodityFutures
  pricingFunctional --> schwartzCommodityFutures
  wienerIntegral --> schwartzCommodityFutures
  vasicekShortRateLaw --> schwartzCommodityFutures
  brownianMotion --> sdeContinuousSolution
  brownianNaturalFiltration --> sdeContinuousSolution
  commonFiltrationItoIntegral --> sdeContinuousSolution
  isometryExtension --> sdeContinuousSolution
  sdeStrongSolution --> sdeContinuousSolution
  coherentRiskMeasure --> spectralStepCoherence
  convexRiskMeasure --> spectralStepCoherence
  expectedShortfall --> spectralStepCoherence
  quantile --> spectralStepCoherence
  valueAtRisk --> spectralStepCoherence
  quantileTransform --> spectralStepCoherence
  brownianMotion --> stochasticFubini
  brownianNaturalFiltration --> stochasticFubini
  itoIntegralClm --> stochasticFubini
  brownianMotion --> stoppedLocalItoEnergy
  commonFiltrationItoIntegral --> stoppedLocalItoEnergy
  localItoPathwiseSquareIntegrable --> stoppedLocalItoEnergy
  isometryExtension --> stoppedLocalItoEnergy
  blackScholesLaw --> sviSigmaZeroCertificate
  bsCallPrice --> sviSigmaZeroCertificate
  contract --> sviSigmaZeroCertificate
  contractValue --> sviSigmaZeroCertificate
  rawSvi --> sviSigmaZeroCertificate
  standardNormalCdf --> sviSigmaZeroCertificate
  sviDurrlemanFunction --> sviSigmaZeroCertificate
  sviDurrlemanCallConvexity --> sviSigmaZeroCertificate
  sviPolynomialSignCertificate --> sviSigmaZeroCertificate
  dcfDiscountDenominator --> valuationEquivalence
  gordonGrowthTransversality --> valuationEquivalence
  americanPutFreeBoundaryProblem --> americanPutClassicalBoundaryConvexity
  americanPutSmoothSolution --> americanPutClassicalBoundaryConvexity
  americanPutBoundaryMonotone --> americanPutClassicalBoundaryConvexity
  americanPutNearExpiry --> americanPutClassicalBoundaryConvexity
  americanPutTimeMonotonicity --> americanPutClassicalBoundaryConvexity
  americanPutFreeBoundaryProblem --> americanPutClassicalVerification
  americanPutSmoothSolution --> americanPutClassicalVerification
  americanPutValue --> americanPutClassicalVerification
  brownianMotion --> americanPutClassicalVerification
  brownianNaturalFiltration --> americanPutClassicalVerification
  commonFiltrationItoIntegral --> americanPutClassicalVerification
  localMartingale --> americanPutClassicalVerification
  americanPutVerification --> americanPutClassicalVerification
  feynmanKacHeatEq --> americanPutClassicalVerification
  isometryExtension --> americanPutClassicalVerification
  itoFormulaC2 --> americanPutClassicalVerification
  americanPrice --> americanPutOptimalExercise
  americanPutValue --> americanPutOptimalExercise
  brownianMotion --> americanPutOptimalExercise
  canonicalAmericanPrice --> americanPutOptimalExercise
  market --> americanPutOptimalExercise
  pricingMeasure --> americanPutOptimalExercise
  snellEnvelope --> americanPutOptimalExercise
  americanPutDiscountedSupermartingale --> americanPutOptimalExercise
  americanPutSpotConvexity --> americanPutOptimalExercise
  americanPutTotalReturnMarket --> americanPutOptimalExercise
  bermudanApproximation --> americanPutOptimalExercise
  americanPutValue --> americanPutPremiumStrict
  blackScholesLaw --> americanPutPremiumStrict
  brownianMotion --> americanPutPremiumStrict
  brownianNaturalFiltration --> americanPutPremiumStrict
  bsCallPrice --> americanPutPremiumStrict
  commonFiltrationItoIntegral --> americanPutPremiumStrict
  continuousDoleansExponential --> americanPutPremiumStrict
  contract --> americanPutPremiumStrict
  contractValue --> americanPutPremiumStrict
  gbm --> americanPutPremiumStrict
  market --> americanPutPremiumStrict
  pricingFunctional --> americanPutPremiumStrict
  pricingMeasure --> americanPutPremiumStrict
  standardNormalCdf --> americanPutPremiumStrict
  blackScholesMarket --> americanPutPremiumStrict
  girsanovBrownianCharacterisation --> americanPutPremiumStrict
  physicalMeasurePricing --> americanPutPremiumStrict
  staticParity --> americanPutPremiumStrict
  blackScholesLaw --> asianOneFixing
  brownianMotion --> asianOneFixing
  brownianNaturalFiltration --> asianOneFixing
  contract --> asianOneFixing
  contractValue --> asianOneFixing
  gbm --> asianOneFixing
  market --> asianOneFixing
  pricingFunctional --> asianOneFixing
  standardNormalCdf --> asianOneFixing
  asianPriceBounds --> asianOneFixing
  forwardStartCall --> asianOneFixing
  brownianFamily --> batesTerminalCf
  brownianMotion --> batesTerminalCf
  commonFiltrationItoIntegral --> batesTerminalCf
  hestonCf --> batesTerminalCf
  isometryExtension --> batesTerminalCf
  itoFormulaFamilyRandomStart --> batesTerminalCf
  jumpDiffusionLaw --> batesTerminalCf
  brownianMotion --> blackCoxDefault
  gbm --> blackCoxDefault
  mertonDefaultProbability --> blackCoxDefault
  standardNormalCdf --> blackCoxDefault
  runningMinimumDrift --> blackCoxDefault
  brownianMotion --> brownianClaimDisagreement
  brownianNaturalFiltration --> brownianClaimDisagreement
  commonFiltrationItoIntegral --> brownianClaimDisagreement
  itoIntegralClm --> brownianClaimDisagreement
  brownianVarianceOptimalHedge --> brownianClaimDisagreement
  isometryExtension --> brownianClaimDisagreement
  brownianMotion --> brownianPriceSensitivity
  brownianNaturalFiltration --> brownianPriceSensitivity
  commonFiltrationItoIntegral --> brownianPriceSensitivity
  itoIntegralClm --> brownianPriceSensitivity
  brownianVarianceOptimalHedge --> brownianPriceSensitivity
  isometryExtension --> brownianPriceSensitivity
  admissibleGain --> brownianSecondFtap
  boundedReplication --> brownianSecondFtap
  brownianMotion --> brownianSecondFtap
  brownianNaturalFiltration --> brownianSecondFtap
  commonFiltrationItoIntegral --> brownianSecondFtap
  itoIntegralClm --> brownianSecondFtap
  localMartingale --> brownianSecondFtap
  market --> brownianSecondFtap
  nflvr --> brownianSecondFtap
  pricingMeasure --> brownianSecondFtap
  brownianUnhedgeableClaim --> brownianSecondFtap
  continuousNflvr --> brownianSecondFtap
  continuousSecondFtap --> brownianSecondFtap
  exponentialMartingaleIndependentIncrements --> brownianSecondFtap
  isometryExtension --> brownianSecondFtap
  itoIntegralMartingale --> brownianSecondFtap
  americanPrice --> bsAmericanMarket
  americanPutValue --> bsAmericanMarket
  brownianMotion --> bsAmericanMarket
  brownianNaturalFiltration --> bsAmericanMarket
  canonicalAmericanPrice --> bsAmericanMarket
  commonFiltrationItoIntegral --> bsAmericanMarket
  continuousDoleansExponential --> bsAmericanMarket
  contract --> bsAmericanMarket
  contractValue --> bsAmericanMarket
  gbm --> bsAmericanMarket
  market --> bsAmericanMarket
  pricingMeasure --> bsAmericanMarket
  snellEnvelope --> bsAmericanMarket
  americanPutTotalReturnMarket --> bsAmericanMarket
  bermudanApproximation --> bsAmericanMarket
  bermudanSnellEnvelope --> bsAmericanMarket
  blackScholesMarket --> bsAmericanMarket
  girsanovBrownianCharacterisation --> bsAmericanMarket
  blackScholesLaw --> bsDeltaHedge
  brownianMotion --> bsDeltaHedge
  brownianNaturalFiltration --> bsDeltaHedge
  bsCallPrice --> bsDeltaHedge
  commonFiltrationItoIntegral --> bsDeltaHedge
  contract --> bsDeltaHedge
  contractValue --> bsDeltaHedge
  standardNormalCdf --> bsDeltaHedge
  bsDelta --> bsDeltaHedge
  feynmanKacHeatEq --> bsDeltaHedge
  isometryExtension --> bsDeltaHedge
  itoFormulaC2 --> bsDeltaHedge
  brownianMotion --> bsPricingMeasureL2
  brownianNaturalFiltration --> bsPricingMeasureL2
  commonFiltrationItoIntegral --> bsPricingMeasureL2
  continuousDoleansExponential --> bsPricingMeasureL2
  gbm --> bsPricingMeasureL2
  itoIntegralClm --> bsPricingMeasureL2
  market --> bsPricingMeasureL2
  pricingMeasure --> bsPricingMeasureL2
  blackScholesMarket --> bsPricingMeasureL2
  exponentialMartingaleIndependentIncrements --> bsPricingMeasureL2
  girsanovBrownianCharacterisation --> bsPricingMeasureL2
  isometryExtension --> bsPricingMeasureL2
  exDividendPrice --> cashflowCutoffRecursion
  market --> cashflowCutoffRecursion
  cashflowDeflatedGains --> cashflowCutoffRecursion
  emm --> completeMarketScheduledExerciseHedge
  snellEnvelope --> completeMarketScheduledExerciseHedge
  completeMarketScheduledExerciseHedgeAe --> completeMarketScheduledExerciseHedge
  blackScholesLaw --> continuousDownOutCall
  brownianMotion --> continuousDownOutCall
  bsCallPrice --> continuousDownOutCall
  contract --> continuousDownOutCall
  contractValue --> continuousDownOutCall
  gbm --> continuousDownOutCall
  standardNormalCdf --> continuousDownOutCall
  continuousDownOutValue --> continuousDownOutCall
  exDividendPrice --> contractExposureScenarioVersion
  market --> contractExposureScenarioVersion
  netExDividendValue --> contractExposureScenarioVersion
  quantile --> contractExposureScenarioVersion
  valueAtRisk --> contractExposureScenarioVersion
  dcfFundamentalDeflatedValue --> dcfFundamentalContinuation
  dcfFiniteContinuation --> dcfFundamentalContinuation
  dcfFundamentalLimit --> dcfFundamentalContinuation
  dcfFundamentalDeflatedValue --> dcfFundamentalRecursion
  dcfFiniteContinuation --> dcfFundamentalRecursion
  dcfFundamentalLimit --> dcfFundamentalRecursion
  contract --> dcfScheduleExDividend
  emm --> dcfScheduleExDividend
  exDividendPrice --> dcfScheduleExDividend
  market --> dcfScheduleExDividend
  dcfMarketPriceAt --> dcfScheduleExDividend
  blackScholesLaw --> dividendDownOutCall
  brownianMotion --> dividendDownOutCall
  bsCallPrice --> dividendDownOutCall
  contract --> dividendDownOutCall
  contractValue --> dividendDownOutCall
  gbm --> dividendDownOutCall
  standardNormalCdf --> dividendDownOutCall
  continuousDownOutValue --> dividendDownOutCall
  expectedShortfall --> expectedShortfallPerfectHedge
  portfolioVariance --> expectedShortfallPerfectHedge
  quantile --> expectedShortfallPerfectHedge
  valueAtRisk --> expectedShortfallPerfectHedge
  expectedShortfallMeanEquality --> expectedShortfallPerfectHedge
  quantileTransform --> expectedShortfallPerfectHedge
  emm --> finiteOptionalDecomposition
  dynamicSuperhedgeAttainment --> finiteOptionalDecomposition
  dynamicSuperhedging --> finiteOptionalDecomposition
  martingaleTransform --> finiteOptionalDecomposition
  expectedShortfall --> fisslerZiegel
  quantile --> fisslerZiegel
  valueAtRisk --> fisslerZiegel
  quantileElicitability --> fisslerZiegel
  quantileTransform --> fisslerZiegel
  expectedShortfall --> gaussianExpectedShortfall
  gaussianExpectedShortfall --> gaussianExpectedShortfall
  gaussianValueAtRisk --> gaussianExpectedShortfall
  quantile --> gaussianExpectedShortfall
  standardNormalCdf --> gaussianExpectedShortfall
  rockafellarUryasev --> gaussianExpectedShortfall
  market --> glostenMilgromQuote
  pricingMeasure --> glostenMilgromQuote
  glostenMilgromPricingMeasure --> glostenMilgromQuote
  blackScholesLaw --> hestonBsMarketLimit
  brownianMotion --> hestonBsMarketLimit
  brownianNaturalFiltration --> hestonBsMarketLimit
  commonFiltrationItoIntegral --> hestonBsMarketLimit
  continuousDoleansExponential --> hestonBsMarketLimit
  contract --> hestonBsMarketLimit
  contractValue --> hestonBsMarketLimit
  gbm --> hestonBsMarketLimit
  hestonAffineIntercept --> hestonBsMarketLimit
  hestonTransform --> hestonBsMarketLimit
  market --> hestonBsMarketLimit
  pricingFunctional --> hestonBsMarketLimit
  pricingMeasure --> hestonBsMarketLimit
  blackScholesMarket --> hestonBsMarketLimit
  girsanovBrownianCharacterisation --> hestonBsMarketLimit
  blackScholesLaw --> heynenKatIndependent
  brownianMotion --> heynenKatIndependent
  contract --> heynenKatIndependent
  contractValue --> heynenKatIndependent
  standardNormalCdf --> heynenKatIndependent
  runningMinimumDrift --> heynenKatIndependent
  market --> insuredMarket
  pricingMeasure --> insuredMarket
  oneDateMarket --> insuredMarket
  brownianMotion --> itoFormula2d
  brownianNaturalFiltration --> itoFormula2d
  commonFiltrationItoIntegral --> itoFormula2d
  itoIntegralClm --> itoFormula2d
  isometryExtension --> itoFormula2d
  itoFormulaC2 --> itoFormula2d
  brownianFamily --> itoFormulaLocalContdiff
  brownianMotion --> itoFormulaLocalContdiff
  commonFiltrationItoIntegral --> itoFormulaLocalContdiff
  localItoPathwiseSquareIntegrable --> itoFormulaLocalContdiff
  isometryExtension --> itoFormulaLocalContdiff
  itoFormulaFamilyLocalEnergy --> itoFormulaLocalContdiff
  brownianMotion --> itoProductRule
  brownianNaturalFiltration --> itoProductRule
  commonFiltrationItoIntegral --> itoProductRule
  isometryExtension --> itoProductRule
  itoFormulaC2 --> itoProductRule
  jumpDiffusionLogReturn --> jumpDiffusionMarket
  market --> jumpDiffusionMarket
  pricingMeasure --> jumpDiffusionMarket
  compoundPoissonMgf --> jumpDiffusionMarket
  oneDateMarket --> jumpDiffusionMarket
  contract --> kellyIsLogOptimal
  contractValue --> kellyIsLogOptimal
  expectedUtility --> kellyIsLogOptimal
  market --> kellyIsLogOptimal
  pricingFunctional --> kellyIsLogOptimal
  pricingMeasure --> kellyIsLogOptimal
  expectedUtilityIntegral --> kellyIsLogOptimal
  kellyCriterion --> kellyIsLogOptimal
  logOptimalNumeraireOnePeriod --> kellyIsLogOptimal
  oneDateMarket --> kellyIsLogOptimal
  contract --> kellyPositionPricingProbability
  contractValue --> kellyPositionPricingProbability
  market --> kellyPositionPricingProbability
  pricingFunctional --> kellyPositionPricingProbability
  pricingMeasure --> kellyPositionPricingProbability
  oneDateMarket --> kellyPositionPricingProbability
  kyleEquilibrium --> kyleEquilibriumUnique
  kyleEquilibrium --> kylePermanentImpactNoManipulation
  propagatorNoArbitrage --> kylePermanentImpactNoManipulation
  quantile --> largePortfolioLimit
  standardNormalCdf --> largePortfolioLimit
  empiricalCdfStrongLaw --> largePortfolioLimit
  blackScholesLaw --> mertonCalibration
  brownianMotion --> mertonCalibration
  brownianNaturalFiltration --> mertonCalibration
  bsCallPrice --> mertonCalibration
  commonFiltrationItoIntegral --> mertonCalibration
  continuousDoleansExponential --> mertonCalibration
  contract --> mertonCalibration
  contractValue --> mertonCalibration
  gbm --> mertonCalibration
  market --> mertonCalibration
  mertonDefaultProbability --> mertonCalibration
  pricingFunctional --> mertonCalibration
  pricingMeasure --> mertonCalibration
  standardNormalCdf --> mertonCalibration
  blackScholesMarket --> mertonCalibration
  bsCall --> mertonCalibration
  girsanovBrownianCharacterisation --> mertonCalibration
  mertonStructuralDefault --> mertonCalibration
  physicalMeasurePricing --> mertonCalibration
  blackScholesLaw --> mertonCreditSpread
  brownianMotion --> mertonCreditSpread
  brownianNaturalFiltration --> mertonCreditSpread
  commonFiltrationItoIntegral --> mertonCreditSpread
  continuousDoleansExponential --> mertonCreditSpread
  contract --> mertonCreditSpread
  contractValue --> mertonCreditSpread
  gbm --> mertonCreditSpread
  market --> mertonCreditSpread
  pricingFunctional --> mertonCreditSpread
  pricingMeasure --> mertonCreditSpread
  standardNormalCdf --> mertonCreditSpread
  blackScholesMarket --> mertonCreditSpread
  bsCall --> mertonCreditSpread
  contractValue --> nettedFirstToDefaultCloseout
  exDividendPrice --> nettedFirstToDefaultCloseout
  market --> nettedFirstToDefaultCloseout
  netExDividendValue --> nettedFirstToDefaultCloseout
  jointCvaGrid --> nettedFirstToDefaultCloseout
  contract --> smileNoArbitrage
  contractValue --> smileNoArbitrage
  market --> smileNoArbitrage
  pricingFunctional --> smileNoArbitrage
  pricingMeasure --> smileNoArbitrage
  oneDateMarket --> smileNoArbitrage
  blackScholesLaw --> sviTailCondition
  bsCallPrice --> sviTailCondition
  contract --> sviTailCondition
  contractValue --> sviTailCondition
  rawSvi --> sviTailCondition
  standardNormalCdf --> sviTailCondition
  sviSigmaZeroCertificate --> sviTailCondition
  brownianMotion --> timeDependentVolMarket
  brownianNaturalFiltration --> timeDependentVolMarket
  commonFiltrationItoIntegral --> timeDependentVolMarket
  continuousDoleansExponential --> timeDependentVolMarket
  gbm --> timeDependentVolMarket
  market --> timeDependentVolMarket
  pricingMeasure --> timeDependentVolMarket
  blackScholesMarket --> timeDependentVolMarket
  market --> trinomialMomentMatching
  pricingMeasure --> trinomialMomentMatching
  oneDateMarket --> trinomialMomentMatching
  contractValue --> wrongWayGridCva
  jointCvaGrid --> wrongWayGridCva
  americanPutFreeBoundaryProblem --> americanPutBoundarySpeed
  americanPutSmoothSolution --> americanPutBoundarySpeed
  americanPutBoundaryMonotone --> americanPutBoundarySpeed
  americanPutClassicalBoundaryConvexity --> americanPutBoundarySpeed
  americanPutTimeMonotonicity --> americanPutBoundarySpeed
  americanPrice --> americanPutInteriorPde
  americanPutValue --> americanPutInteriorPde
  brownianMotion --> americanPutInteriorPde
  brownianNaturalFiltration --> americanPutInteriorPde
  canonicalAmericanPrice --> americanPutInteriorPde
  commonFiltrationItoIntegral --> americanPutInteriorPde
  localMartingale --> americanPutInteriorPde
  market --> americanPutInteriorPde
  pricingMeasure --> americanPutInteriorPde
  snellEnvelope --> americanPutInteriorPde
  americanPutDiscountedSupermartingale --> americanPutInteriorPde
  americanPutOptimalExercise --> americanPutInteriorPde
  americanPutSpotConvexity --> americanPutInteriorPde
  americanPutTotalReturnMarket --> americanPutInteriorPde
  americanPutWaitingInequality --> americanPutInteriorPde
  bermudanApproximation --> americanPutInteriorPde
  bermudanSnellEnvelope --> americanPutInteriorPde
  isometryExtension --> americanPutInteriorPde
  itoFormulaC2 --> americanPutInteriorPde
  pricingEquationDirichlet --> americanPutInteriorPde
  americanPrice --> americanPutSmoothFit
  americanPutValue --> americanPutSmoothFit
  brownianMotion --> americanPutSmoothFit
  brownianNaturalFiltration --> americanPutSmoothFit
  canonicalAmericanPrice --> americanPutSmoothFit
  commonFiltrationItoIntegral --> americanPutSmoothFit
  localMartingale --> americanPutSmoothFit
  market --> americanPutSmoothFit
  pricingMeasure --> americanPutSmoothFit
  snellEnvelope --> americanPutSmoothFit
  americanPutDiscountedSupermartingale --> americanPutSmoothFit
  americanPutOptimalExercise --> americanPutSmoothFit
  americanPutSpotConvexity --> americanPutSmoothFit
  americanPutTotalReturnMarket --> americanPutSmoothFit
  americanPutWaitingInequality --> americanPutSmoothFit
  bermudanApproximation --> americanPutSmoothFit
  bermudanSnellEnvelope --> americanPutSmoothFit
  isometryExtension --> americanPutSmoothFit
  itoFormulaC2 --> americanPutSmoothFit
  pricingEquationDirichlet --> americanPutSmoothFit
  coinFlipMeasure --> binomialAmericanHedge
  crrRiskNeutralProbability --> binomialAmericanHedge
  emm --> binomialAmericanHedge
  snellEnvelope --> binomialAmericanHedge
  statePricePricing --> binomialAmericanHedge
  binomialAmericanMarket --> binomialAmericanHedge
  binomialRepresentation --> binomialAmericanHedge
  completeMarketScheduledExerciseHedge --> binomialAmericanHedge
  productPathConditioning --> binomialAmericanHedge
  brownianMotion --> brownianClaimReplication
  brownianNaturalFiltration --> brownianClaimReplication
  commonFiltrationItoIntegral --> brownianClaimReplication
  brownianClaimDisagreement --> brownianClaimReplication
  isometryExtension --> brownianClaimReplication
  admissibleGain --> bsPricingMeasureUniqueGeneral
  boundedReplication --> bsPricingMeasureUniqueGeneral
  brownianMotion --> bsPricingMeasureUniqueGeneral
  brownianNaturalFiltration --> bsPricingMeasureUniqueGeneral
  commonFiltrationItoIntegral --> bsPricingMeasureUniqueGeneral
  continuousDoleansExponential --> bsPricingMeasureUniqueGeneral
  gbm --> bsPricingMeasureUniqueGeneral
  localMartingale --> bsPricingMeasureUniqueGeneral
  market --> bsPricingMeasureUniqueGeneral
  nflvr --> bsPricingMeasureUniqueGeneral
  pricingMeasure --> bsPricingMeasureUniqueGeneral
  blackScholesMarket --> bsPricingMeasureUniqueGeneral
  bsPricingMeasureL2 --> bsPricingMeasureUniqueGeneral
  continuousNflvr --> bsPricingMeasureUniqueGeneral
  continuousSecondFtap --> bsPricingMeasureUniqueGeneral
  exDividendPrice --> cashflowStoppingCutoffRecursion
  market --> cashflowStoppingCutoffRecursion
  cashflowCutoffRecursion --> cashflowStoppingCutoffRecursion
  cashflowDeflatedGains --> cashflowStoppingCutoffRecursion
  contractValue --> cdsSpreadExposureCorrection
  wrongWayGridCva --> cdsSpreadExposureCorrection
  dcfFundamentalDeflatedValue --> dcfFundamentalResidual
  dcfFiniteContinuation --> dcfFundamentalResidual
  dcfFundamentalLimit --> dcfFundamentalResidual
  dcfFundamentalRecursion --> dcfFundamentalResidual
  dcfFundamentalDeflatedValue --> dcfFundamentalTransversality
  riskNeutralTransversality --> dcfFundamentalTransversality
  dcfDeflatedTransversality --> dcfFundamentalTransversality
  dcfFundamentalContinuation --> dcfFundamentalTransversality
  equicorrelationMatrix --> equicorrelatedGaussianEsMinimum
  expectedShortfall --> equicorrelatedGaussianEsMinimum
  gaussianExpectedShortfall --> equicorrelatedGaussianEsMinimum
  portfolioVariance --> equicorrelatedGaussianEsMinimum
  quantile --> equicorrelatedGaussianEsMinimum
  valueAtRisk --> equicorrelatedGaussianEsMinimum
  gaussianExpectedShortfall --> equicorrelatedGaussianEsMinimum
  quantileTransform --> equicorrelatedGaussianEsMinimum
  expectedShortfall --> gaussianExpectedShortfallHedge
  gaussianExpectedShortfall --> gaussianExpectedShortfallHedge
  quantile --> gaussianExpectedShortfallHedge
  expectedShortfallMeanEquality --> gaussianExpectedShortfallHedge
  gaussianExpectedShortfall --> gaussianExpectedShortfallHedge
  expectedShortfall --> gaussianMarkowitzEs
  gaussianExpectedShortfall --> gaussianMarkowitzEs
  portfolioVariance --> gaussianMarkowitzEs
  quantile --> gaussianMarkowitzEs
  valueAtRisk --> gaussianMarkowitzEs
  gaussianExpectedShortfall --> gaussianMarkowitzEs
  markowitzKktNecessity --> gaussianMarkowitzEs
  markowitzLagrangian --> gaussianMarkowitzEs
  quantileTransform --> gaussianMarkowitzEs
  contract --> jumpDiffusionMarketIncomplete
  contractValue --> jumpDiffusionMarketIncomplete
  jumpDiffusionLogReturn --> jumpDiffusionMarketIncomplete
  market --> jumpDiffusionMarketIncomplete
  pricingFunctional --> jumpDiffusionMarketIncomplete
  pricingMeasure --> jumpDiffusionMarketIncomplete
  compoundPoissonMgf --> jumpDiffusionMarketIncomplete
  jumpDiffusionIncompleteness --> jumpDiffusionMarketIncomplete
  jumpDiffusionMarket --> jumpDiffusionMarketIncomplete
  oneDateMarket --> jumpDiffusionMarketIncomplete
  brownianMotion --> liquidationFirstPassage
  brownianNaturalFiltration --> liquidationFirstPassage
  commonFiltrationItoIntegral --> liquidationFirstPassage
  continuousDoleansExponential --> liquidationFirstPassage
  gbm --> liquidationFirstPassage
  mertonDefaultProbability --> liquidationFirstPassage
  standardNormalCdf --> liquidationFirstPassage
  aaveLiquidationKmv --> liquidationFirstPassage
  blackCoxDefault --> liquidationFirstPassage
  girsanovBrownianCharacterisation --> liquidationFirstPassage
  americanPrice --> perpetualAmerican
  americanPutValue --> perpetualAmerican
  brownianMotion --> perpetualAmerican
  brownianNaturalFiltration --> perpetualAmerican
  canonicalAmericanPrice --> perpetualAmerican
  commonFiltrationItoIntegral --> perpetualAmerican
  localMartingale --> perpetualAmerican
  market --> perpetualAmerican
  pricingMeasure --> perpetualAmerican
  snellEnvelope --> perpetualAmerican
  americanPutDiscountedSupermartingale --> perpetualAmerican
  americanPutOptimalExercise --> perpetualAmerican
  americanPutSpotConvexity --> perpetualAmerican
  americanPutTotalReturnMarket --> perpetualAmerican
  americanPutWaitingInequality --> perpetualAmerican
  bermudanApproximation --> perpetualAmerican
  bermudanSnellEnvelope --> perpetualAmerican
  exponentialMartingaleIndependentIncrements --> perpetualAmerican
  isometryExtension --> perpetualAmerican
  itoFormulaC2 --> perpetualAmerican
  pricingEquationDirichlet --> perpetualAmerican
  contract --> quotesMarketRealisation
  market --> quotesMarketRealisation
  pricingFunctional --> quotesMarketRealisation
  pricingMeasure --> quotesMarketRealisation
  smileNoArbitrage --> quotesMarketRealisation
  bsCallPrice --> sviMarketRealisation
  contract --> sviMarketRealisation
  market --> sviMarketRealisation
  pricingFunctional --> sviMarketRealisation
  pricingMeasure --> sviMarketRealisation
  rawSvi --> sviMarketRealisation
  smileNoArbitrage --> sviMarketRealisation
  sviTailCondition --> sviMarketRealisation
  americanPrice --> americanPutBoundaryContinuous
  americanPutValue --> americanPutBoundaryContinuous
  brownianMotion --> americanPutBoundaryContinuous
  brownianNaturalFiltration --> americanPutBoundaryContinuous
  canonicalAmericanPrice --> americanPutBoundaryContinuous
  commonFiltrationItoIntegral --> americanPutBoundaryContinuous
  localMartingale --> americanPutBoundaryContinuous
  market --> americanPutBoundaryContinuous
  pricingMeasure --> americanPutBoundaryContinuous
  snellEnvelope --> americanPutBoundaryContinuous
  americanPutDiscountedSupermartingale --> americanPutBoundaryContinuous
  americanPutInteriorPde --> americanPutBoundaryContinuous
  americanPutOptimalExercise --> americanPutBoundaryContinuous
  americanPutSpotConvexity --> americanPutBoundaryContinuous
  americanPutTotalReturnMarket --> americanPutBoundaryContinuous
  americanPutWaitingInequality --> americanPutBoundaryContinuous
  bermudanApproximation --> americanPutBoundaryContinuous
  bermudanSnellEnvelope --> americanPutBoundaryContinuous
  isometryExtension --> americanPutBoundaryContinuous
  itoFormulaC2 --> americanPutBoundaryContinuous
  pricingEquationDirichlet --> americanPutBoundaryContinuous
  americanPrice --> americanPutGapCompleteMonotonicityObstruction
  americanPutValue --> americanPutGapCompleteMonotonicityObstruction
  brownianMotion --> americanPutGapCompleteMonotonicityObstruction
  brownianNaturalFiltration --> americanPutGapCompleteMonotonicityObstruction
  canonicalAmericanPrice --> americanPutGapCompleteMonotonicityObstruction
  commonFiltrationItoIntegral --> americanPutGapCompleteMonotonicityObstruction
  localMartingale --> americanPutGapCompleteMonotonicityObstruction
  market --> americanPutGapCompleteMonotonicityObstruction
  pricingMeasure --> americanPutGapCompleteMonotonicityObstruction
  snellEnvelope --> americanPutGapCompleteMonotonicityObstruction
  americanPutDiscountedSupermartingale --> americanPutGapCompleteMonotonicityObstruction
  americanPutInteriorPde --> americanPutGapCompleteMonotonicityObstruction
  americanPutOptimalExercise --> americanPutGapCompleteMonotonicityObstruction
  americanPutSpotConvexity --> americanPutGapCompleteMonotonicityObstruction
  americanPutTotalReturnMarket --> americanPutGapCompleteMonotonicityObstruction
  americanPutWaitingInequality --> americanPutGapCompleteMonotonicityObstruction
  bermudanApproximation --> americanPutGapCompleteMonotonicityObstruction
  bermudanSnellEnvelope --> americanPutGapCompleteMonotonicityObstruction
  isometryExtension --> americanPutGapCompleteMonotonicityObstruction
  itoFormulaC2 --> americanPutGapCompleteMonotonicityObstruction
  pricingEquationDirichlet --> americanPutGapCompleteMonotonicityObstruction
  americanPutFreeBoundaryProblem --> americanPutStockBoundaryCurvature
  americanPutSmoothSolution --> americanPutStockBoundaryCurvature
  americanPutBoundaryMonotone --> americanPutStockBoundaryCurvature
  americanPutBoundarySpeed --> americanPutStockBoundaryCurvature
  americanPutNearExpiry --> americanPutStockBoundaryCurvature
  americanPutTimeMonotonicity --> americanPutStockBoundaryCurvature
  coinFlipMeasure --> binomialExerciseLeastHedgingCapital
  crrRiskNeutralProbability --> binomialExerciseLeastHedgingCapital
  emm --> binomialExerciseLeastHedgingCapital
  snellEnvelope --> binomialExerciseLeastHedgingCapital
  statePricePricing --> binomialExerciseLeastHedgingCapital
  binomialAmericanHedge --> binomialExerciseLeastHedgingCapital
  martingaleTransform --> binomialExerciseLeastHedgingCapital
  productPathConditioning --> binomialExerciseLeastHedgingCapital
  blackScholesLaw --> bsArbitrageFreePrice
  brownianMotion --> bsArbitrageFreePrice
  brownianNaturalFiltration --> bsArbitrageFreePrice
  bsCallPrice --> bsArbitrageFreePrice
  commonFiltrationItoIntegral --> bsArbitrageFreePrice
  continuousDoleansExponential --> bsArbitrageFreePrice
  contract --> bsArbitrageFreePrice
  contractValue --> bsArbitrageFreePrice
  gbm --> bsArbitrageFreePrice
  itoIntegralClm --> bsArbitrageFreePrice
  market --> bsArbitrageFreePrice
  pricingFunctional --> bsArbitrageFreePrice
  pricingMeasure --> bsArbitrageFreePrice
  standardNormalCdf --> bsArbitrageFreePrice
  blackScholesMarket --> bsArbitrageFreePrice
  bsDelta --> bsArbitrageFreePrice
  bsPricingMeasureUniqueGeneral --> bsArbitrageFreePrice
  exponentialMartingaleIndependentIncrements --> bsArbitrageFreePrice
  feynmanKacHeatEq --> bsArbitrageFreePrice
  girsanovBrownianCharacterisation --> bsArbitrageFreePrice
  isometryExtension --> bsArbitrageFreePrice
  itoFormulaC2 --> bsArbitrageFreePrice
  itoIntegralMartingale --> bsArbitrageFreePrice
  marketCompleteness --> bsArbitrageFreePrice
  physicalMeasurePricing --> bsArbitrageFreePrice
  admissibleGain --> bsCallWealth
  blackScholesLaw --> bsCallWealth
  boundedReplication --> bsCallWealth
  brownianMotion --> bsCallWealth
  brownianNaturalFiltration --> bsCallWealth
  bsCallPrice --> bsCallWealth
  commonFiltrationItoIntegral --> bsCallWealth
  continuousDoleansExponential --> bsCallWealth
  contract --> bsCallWealth
  contractValue --> bsCallWealth
  gbm --> bsCallWealth
  jumpDiffusionLogReturn --> bsCallWealth
  localMartingale --> bsCallWealth
  market --> bsCallWealth
  nflvr --> bsCallWealth
  pricingFunctional --> bsCallWealth
  pricingMeasure --> bsCallWealth
  standardNormalCdf --> bsCallWealth
  admissibleReplication --> bsCallWealth
  blackScholesMarket --> bsCallWealth
  bsPricingMeasureL2 --> bsCallWealth
  bsPricingMeasureUniqueGeneral --> bsCallWealth
  compoundPoissonMgf --> bsCallWealth
  continuousNflvr --> bsCallWealth
  continuousSecondFtap --> bsCallWealth
  girsanovBrownianCharacterisation --> bsCallWealth
  physicalMeasurePricing --> bsCallWealth
  americanPrice --> americanPutFreeBoundarySolution
  americanPutFreeBoundaryProblem --> americanPutFreeBoundarySolution
  americanPutValue --> americanPutFreeBoundarySolution
  brownianMotion --> americanPutFreeBoundarySolution
  brownianNaturalFiltration --> americanPutFreeBoundarySolution
  canonicalAmericanPrice --> americanPutFreeBoundarySolution
  commonFiltrationItoIntegral --> americanPutFreeBoundarySolution
  localMartingale --> americanPutFreeBoundarySolution
  market --> americanPutFreeBoundarySolution
  pricingMeasure --> americanPutFreeBoundarySolution
  snellEnvelope --> americanPutFreeBoundarySolution
  americanPutBoundaryContinuous --> americanPutFreeBoundarySolution
  americanPutDiscountedSupermartingale --> americanPutFreeBoundarySolution
  americanPutInteriorPde --> americanPutFreeBoundarySolution
  americanPutOptimalExercise --> americanPutFreeBoundarySolution
  americanPutSpotConvexity --> americanPutFreeBoundarySolution
  americanPutTotalReturnMarket --> americanPutFreeBoundarySolution
  americanPutWaitingInequality --> americanPutFreeBoundarySolution
  bermudanApproximation --> americanPutFreeBoundarySolution
  bermudanSnellEnvelope --> americanPutFreeBoundarySolution
  isometryExtension --> americanPutFreeBoundarySolution
  itoFormulaC2 --> americanPutFreeBoundarySolution
  pricingEquationDirichlet --> americanPutFreeBoundarySolution
  americanPrice --> americanPutBoundaryConvex
  americanPutFreeBoundaryProblem --> americanPutBoundaryConvex
  americanPutValue --> americanPutBoundaryConvex
  brownianMotion --> americanPutBoundaryConvex
  brownianNaturalFiltration --> americanPutBoundaryConvex
  canonicalAmericanPrice --> americanPutBoundaryConvex
  commonFiltrationItoIntegral --> americanPutBoundaryConvex
  localMartingale --> americanPutBoundaryConvex
  market --> americanPutBoundaryConvex
  pricingMeasure --> americanPutBoundaryConvex
  snellEnvelope --> americanPutBoundaryConvex
  americanPutBoundaryContinuous --> americanPutBoundaryConvex
  americanPutBoundaryMonotone --> americanPutBoundaryConvex
  americanPutDiscountedSupermartingale --> americanPutBoundaryConvex
  americanPutFreeBoundarySolution --> americanPutBoundaryConvex
  americanPutOptimalExercise --> americanPutBoundaryConvex
  americanPutSpotConvexity --> americanPutBoundaryConvex
  americanPutTotalReturnMarket --> americanPutBoundaryConvex
  americanPutWaitingInequality --> americanPutBoundaryConvex
  bermudanApproximation --> americanPutBoundaryConvex
  bermudanSnellEnvelope --> americanPutBoundaryConvex
  isometryExtension --> americanPutBoundaryConvex
  itoFormulaC2 --> americanPutBoundaryConvex
  pricingEquationDirichlet --> americanPutBoundaryConvex
  americanPrice --> americanPutBoundaryHypertranscendental
  americanPutFreeBoundaryProblem --> americanPutBoundaryHypertranscendental
  americanPutValue --> americanPutBoundaryHypertranscendental
  brownianMotion --> americanPutBoundaryHypertranscendental
  brownianNaturalFiltration --> americanPutBoundaryHypertranscendental
  canonicalAmericanPrice --> americanPutBoundaryHypertranscendental
  commonFiltrationItoIntegral --> americanPutBoundaryHypertranscendental
  localMartingale --> americanPutBoundaryHypertranscendental
  market --> americanPutBoundaryHypertranscendental
  pricingMeasure --> americanPutBoundaryHypertranscendental
  snellEnvelope --> americanPutBoundaryHypertranscendental
  americanPutBoundaryContinuous --> americanPutBoundaryHypertranscendental
  americanPutBoundaryMonotone --> americanPutBoundaryHypertranscendental
  americanPutDiscountedSupermartingale --> americanPutBoundaryHypertranscendental
  americanPutFreeBoundarySolution --> americanPutBoundaryHypertranscendental
  americanPutInteriorPde --> americanPutBoundaryHypertranscendental
  americanPutOptimalExercise --> americanPutBoundaryHypertranscendental
  americanPutSpotConvexity --> americanPutBoundaryHypertranscendental
  americanPutTotalReturnMarket --> americanPutBoundaryHypertranscendental
  americanPutWaitingInequality --> americanPutBoundaryHypertranscendental
  bermudanApproximation --> americanPutBoundaryHypertranscendental
  bermudanSnellEnvelope --> americanPutBoundaryHypertranscendental
  isometryExtension --> americanPutBoundaryHypertranscendental
  itoFormulaC2 --> americanPutBoundaryHypertranscendental
  pricingEquationDirichlet --> americanPutBoundaryHypertranscendental
  americanPrice --> americanPutLateMaturityConvexity
  americanPutFreeBoundaryProblem --> americanPutLateMaturityConvexity
  americanPutValue --> americanPutLateMaturityConvexity
  brownianMotion --> americanPutLateMaturityConvexity
  brownianNaturalFiltration --> americanPutLateMaturityConvexity
  canonicalAmericanPrice --> americanPutLateMaturityConvexity
  commonFiltrationItoIntegral --> americanPutLateMaturityConvexity
  localMartingale --> americanPutLateMaturityConvexity
  market --> americanPutLateMaturityConvexity
  pricingMeasure --> americanPutLateMaturityConvexity
  snellEnvelope --> americanPutLateMaturityConvexity
  americanPutBoundaryContinuous --> americanPutLateMaturityConvexity
  americanPutBoundaryMonotone --> americanPutLateMaturityConvexity
  americanPutDiscountedSupermartingale --> americanPutLateMaturityConvexity
  americanPutFreeBoundarySolution --> americanPutLateMaturityConvexity
  americanPutInteriorPde --> americanPutLateMaturityConvexity
  americanPutOptimalExercise --> americanPutLateMaturityConvexity
  americanPutSpotConvexity --> americanPutLateMaturityConvexity
  americanPutTotalReturnMarket --> americanPutLateMaturityConvexity
  americanPutWaitingInequality --> americanPutLateMaturityConvexity
  bermudanApproximation --> americanPutLateMaturityConvexity
  bermudanSnellEnvelope --> americanPutLateMaturityConvexity
  isometryExtension --> americanPutLateMaturityConvexity
  itoFormulaC2 --> americanPutLateMaturityConvexity
  pricingEquationDirichlet --> americanPutLateMaturityConvexity
  americanPrice --> americanPutPriceC1
  americanPutFreeBoundaryProblem --> americanPutPriceC1
  americanPutValue --> americanPutPriceC1
  brownianMotion --> americanPutPriceC1
  brownianNaturalFiltration --> americanPutPriceC1
  canonicalAmericanPrice --> americanPutPriceC1
  commonFiltrationItoIntegral --> americanPutPriceC1
  localMartingale --> americanPutPriceC1
  market --> americanPutPriceC1
  pricingMeasure --> americanPutPriceC1
  snellEnvelope --> americanPutPriceC1
  americanPutBoundaryContinuous --> americanPutPriceC1
  americanPutBoundaryMonotone --> americanPutPriceC1
  americanPutDiscountedSupermartingale --> americanPutPriceC1
  americanPutFreeBoundarySolution --> americanPutPriceC1
  americanPutInteriorPde --> americanPutPriceC1
  americanPutOptimalExercise --> americanPutPriceC1
  americanPutSmoothFit --> americanPutPriceC1
  americanPutSpotConvexity --> americanPutPriceC1
  americanPutTotalReturnMarket --> americanPutPriceC1
  americanPutWaitingInequality --> americanPutPriceC1
  bermudanApproximation --> americanPutPriceC1
  bermudanSnellEnvelope --> americanPutPriceC1
  isometryExtension --> americanPutPriceC1
  itoFormulaC2 --> americanPutPriceC1
  pricingEquationDirichlet --> americanPutPriceC1
  americanPrice --> americanPutSmoothBoundary
  americanPutFreeBoundaryProblem --> americanPutSmoothBoundary
  americanPutSmoothSolution --> americanPutSmoothBoundary
  americanPutValue --> americanPutSmoothBoundary
  brownianMotion --> americanPutSmoothBoundary
  brownianNaturalFiltration --> americanPutSmoothBoundary
  canonicalAmericanPrice --> americanPutSmoothBoundary
  commonFiltrationItoIntegral --> americanPutSmoothBoundary
  localMartingale --> americanPutSmoothBoundary
  market --> americanPutSmoothBoundary
  pricingMeasure --> americanPutSmoothBoundary
  snellEnvelope --> americanPutSmoothBoundary
  americanPutBoundaryContinuous --> americanPutSmoothBoundary
  americanPutBoundaryMonotone --> americanPutSmoothBoundary
  americanPutDiscountedSupermartingale --> americanPutSmoothBoundary
  americanPutFreeBoundarySolution --> americanPutSmoothBoundary
  americanPutInteriorPde --> americanPutSmoothBoundary
  americanPutOptimalExercise --> americanPutSmoothBoundary
  americanPutSpotConvexity --> americanPutSmoothBoundary
  americanPutTotalReturnMarket --> americanPutSmoothBoundary
  americanPutWaitingInequality --> americanPutSmoothBoundary
  bermudanApproximation --> americanPutSmoothBoundary
  bermudanSnellEnvelope --> americanPutSmoothBoundary
  isometryExtension --> americanPutSmoothBoundary
  itoFormulaC2 --> americanPutSmoothBoundary
  pricingEquationDirichlet --> americanPutSmoothBoundary
  brownianMotion --> markovMartingale
  emm --> nondominatedModel
  cramerLundbergClaims --> optimalDividendProblem
  brownianMotion --> pathSignature
  sdeContinuousSolution --> relaxedControlledDiffusion
  sdeContinuousSolution --> sabrModel
  itoIntegralClm --> stochasticVolterraEquation
  sdeContinuousSolution --> stochasticVolterraEquation
  brownianMotion --> supercooledStefanSolution
  itoIntegralClm --> zakaiEquation
  vasicekBondPde --> affineTermStructure
  americanPutDominatesEuropean --> americanPutSuperhedgingPrice
  marketCompleteness --> americanPutSuperhedgingPrice
  asianPriceBounds --> asianConditioningBound
  reflectionPrinciple --> barrierLookbackClosedForms
  bsCall --> barrierLookbackClosedForms
  continuousDownOutCall --> barrierLookbackClosedForms
  batesTerminalCf --> batesCf
  carrMadan --> batesCf
  bracketCompensator --> bracketQuadraticVariation
  quadraticVariation --> bracketQuadraticVariation
  itoIntegralMartingale --> bracketQuadraticVariation
  bsCall --> cevCall
  martingaleRepresentation --> clarkOcone
  convexOrder --> convexOrderMinimalSum
  frechetHoeffding --> convexOrderMinimalSum
  coherentRiskRepresentation --> delbaenRepresentation
  expectedShortfallDual --> delbaenRepresentation
  continuousNflvr --> delbaenSchachermayer
  semimartingaleIntegral --> delbaenSchachermayer
  dmwMultiAsset --> delbaenSchachermayer
  hedgedPositionRisk --> discreteHedgeExpectedShortfall
  bsDeltaHedge --> discreteHedgeExpectedShortfall
  expectedShortfall --> discreteHedgeExpectedShortfall
  bsDelta --> discreteHedgeExpectedShortfall
  bsPde --> dupireLocalVol
  feynmanKacVariableCoefficient --> dupireLocalVol
  dupireZeroRates --> dupireLocalVol
  esscherTilt --> esscherEmmLevy
  jumpDiffusionLaw --> esscherEmmLevy
  pathSignature --> expectedSignatureMomentProblem
  feynmanKacHeatEq --> feynmanKacVariableCoefficient
  sdeContinuousSolution --> feynmanKacVariableCoefficient
  itoFormulaC2 --> feynmanKacVariableCoefficient
  bsPde --> finiteDifferenceScheme
  bsCall --> finiteDifferenceScheme
  affineTermStructure --> futuresForwardConvexity
  hjmLogBondDynamics --> hjmBondDynamics
  itoFormulaC2 --> hjmBondDynamics
  hjmModel --> hjmBondDynamics
  hjmBondDynamics --> hjmDriftCondition
  hjmModel --> hjmDriftCondition
  itoProcessLocalMartingaleIffZeroDrift --> hjmDriftCondition
  stochasticFubiniProcess --> hjmLogBondDynamics
  hjmModel --> hjmLogBondDynamics
  hjmDriftCondition --> hjmMusiela
  hjmDriftCondition --> hjmShortRate
  itoIntegralClm --> itoIntegralHorizonFree
  itoFormulaC2 --> itoIntegralHorizonFree
  itoFormulaC2 --> itoLevyFormula
  itoIntegralClm --> itoLevyFormula
  girsanovBrownianCharacterisation --> jarrowYildirimIndexSde
  black76Caplet --> jarrowYildirimIndexSde
  zeroCouponBondPrice --> jarrowYildirimIndexSde
  jumpDiffusionLaw --> kouJumpDiffusion
  bsCall --> kouJumpDiffusion
  expectedShortfallCoherent --> kusuoka
  coherentRiskMeasure --> kusuoka
  brownianMotion --> lawIteratedLogarithm
  changeOfNumeraire --> logOptimalNumeraire
  continuousFtap --> logOptimalNumeraire
  longstaffSchwartzPopulation --> longstaffSchwartz
  americanPutOptimalExercise --> longstaffSchwartz
  monteCarloPricing --> longstaffSchwartz
  martingaleRepresentation --> martingaleRepresentationVector
  itoLevyFormula --> mertonPide
  jumpDiffusionMixing --> mertonPide
  itoFormulaC2 --> mertonPortfolioFraction
  portfolioVariance --> mertonPortfolioFraction
  optimalDividendProblem --> multidimensionalDividendBoundary
  convexOrder --> rawFiltrationMimickingMartingale
  markovMartingale --> rawFiltrationMimickingMartingale
  sdeContinuousSolution --> reflectedSdeSolution
  brownianFamily --> reflectedSdeSolution
  nondominatedModel --> robustAmericanIrregularDuality
  snellEnvelope --> robustAmericanIrregularDuality
  nondominatedModel --> robustBinomialDuality
  coinFlipMeasure --> robustBinomialDuality
  stochasticVolterraEquation --> roughHestonPathwiseUniqueness
  bsCall --> sabrHagan
  sabrModel --> sabrRightTailCorrection
  calibratedMartingaleMeasures --> schrodingerSpxVix
  modelFreeVariance --> schrodingerSpxVix
  itoIntegralClm --> semimartingaleIntegral
  levyCharacterization --> semimartingaleIntegral
  semistaticNoArbitrage --> semistaticFtap
  dmwFtap --> semistaticFtap
  americanPrice --> shoutFloorValue
  bsCall --> shoutFloorValue
  putCallParity --> shoutFloorValue
  itoFormulaC2 --> siegelParadox
  supercooledStefanSolution --> stefanUniqueness
  stochasticFubini --> stochasticFubiniLevy
  relaxedControlledDiffusion --> timeInconsistentEquilibrium
  margrabe --> twoAssetOptionFormulas
  bsCall --> twoAssetOptionFormulas
  heynenKatIndependent --> twoAssetOptionFormulas
  completeMixability --> uniformConvexCompleteMixability
  frechetHoeffding --> uniformConvexCompleteMixability
  bsCall --> varianceGammaCall
  zakaiEquation --> zakaiUniquenessSingularControl

  classDef proved fill:#d4edda,stroke:#28a745,color:#111;
  classDef upstream fill:#d9e8f6,stroke:#1f6fb2,color:#111;
  classDef partial fill:#ffe5d0,stroke:#d9534f,color:#111;
  classDef frontier fill:#fff3cd,stroke:#d39e00,color:#111;
```

| node | status | issues |
|---|---|---|
| `def:admissible-gain` Admissible gains as limits of trading strategies | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aadmissible-gain%22%20in%3Abody) |
| `def:american-put-free-boundary-problem` The free-boundary problem of the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-put-free-boundary-problem%22%20in%3Abody) |
| `def:american-put-value` The American put value as a supremum over stopping rules | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-put-value%22%20in%3Abody) |
| `def:black-scholes-law` Black–Scholes terminal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ablack-scholes-law%22%20in%3Abody) |
| `def:bounded-replication` Bounded replication by trading limits | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abounded-replication%22%20in%3Abody) |
| `def:brownian-motion` Brownian motion (Mathlib, upstream) | ✅ upstream | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-motion%22%20in%3Abody) |
| `def:brownian-natural-filtration` Natural Brownian filtration | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-natural-filtration%22%20in%3Abody) |
| `def:chain-ladder-prediction` Chain-ladder prediction | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Achain-ladder-prediction%22%20in%3Abody) |
| `def:coin-flip-measure` The coin-flip path law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acoin-flip-measure%22%20in%3Abody) |
| `def:complete-mixability` Complete mixability | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acomplete-mixability%22%20in%3Abody) |
| `def:constant-rate-factor` Constant-rate factor | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconstant-rate-factor%22%20in%3Abody) |
| `def:continuous-doleans-exponential` Continuous Doléans exponential | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontinuous-doleans-exponential%22%20in%3Abody) |
| `def:contract` Contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontract%22%20in%3Abody) |
| `def:contract-value` Value of a cashflow claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontract-value%22%20in%3Abody) |
| `def:convex-order` Convex order | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconvex-order%22%20in%3Abody) |
| `def:convex-risk-measure` Convex risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconvex-risk-measure%22%20in%3Abody) |
| `def:copula` Copula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acopula%22%20in%3Abody) |
| `def:cost-of-capital` Conditional cost of capital | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acost-of-capital%22%20in%3Abody) |
| `def:crr-risk-neutral-probability` Risk-neutral probability of the binomial tree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acrr-risk-neutral-probability%22%20in%3Abody) |
| `def:dcf-discount-denominator` Discounting at deterministic rates | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adcf-discount-denominator%22%20in%3Abody) |
| `def:emm` Equivalent martingale measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aemm%22%20in%3Abody) |
| `def:equicorrelation-matrix` Equicorrelation matrix | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aequicorrelation-matrix%22%20in%3Abody) |
| `def:exp-moment-index` The two exponential-moment indices of a law in a scale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aexp-moment-index%22%20in%3Abody) |
| `def:expected-utility` Expected utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aexpected-utility%22%20in%3Abody) |
| `def:finite-stationary-distribution` Stationary distribution of a finite chain | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afinite-stationary-distribution%22%20in%3Abody) |
| `def:fx-forward` The cost-of-carry forward | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afx-forward%22%20in%3Abody) |
| `def:gaussian-expected-shortfall` Gaussian expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-expected-shortfall%22%20in%3Abody) |
| `def:gaussian-value-at-risk` Gaussian value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-value-at-risk%22%20in%3Abody) |
| `def:gbm` Geometric Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agbm%22%20in%3Abody) |
| `def:hazard-survival` Survival curve of a hazard rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahazard-survival%22%20in%3Abody) |
| `def:heston-affine-intercept` Heston affine intercept | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aheston-affine-intercept%22%20in%3Abody) |
| `def:jump-diffusion-log-return` Jump-diffusion log-return | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ajump-diffusion-log-return%22%20in%3Abody) |
| `def:law-invariant` Law-invariant risk functional | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alaw-invariant%22%20in%3Abody) |
| `def:local-martingale` Local martingale (BrownianMotion, upstream) | ✅ upstream | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alocal-martingale%22%20in%3Abody) |
| `def:lundberg-adjustment-coefficient` Lundberg adjustment coefficient | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alundberg-adjustment-coefficient%22%20in%3Abody) |
| `def:market` Market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarket%22%20in%3Abody) |
| `def:markov-path-measure` The Markov path measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarkov-path-measure%22%20in%3Abody) |
| `def:nflvr` No free lunch with vanishing risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anflvr%22%20in%3Abody) |
| `def:poisson-process` Poisson process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apoisson-process%22%20in%3Abody) |
| `def:poisson-random-measure` Poisson random measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apoisson-random-measure%22%20in%3Abody) |
| `def:portfolio-variance` Portfolio variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aportfolio-variance%22%20in%3Abody) |
| `def:quantile` Quantile function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aquantile%22%20in%3Abody) |
| `def:raw-svi` Raw SVI total variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Araw-svi%22%20in%3Abody) |
| `def:risk-contribution` Risk contribution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-contribution%22%20in%3Abody) |
| `def:risk-neutral-transversality` Risk-neutral conditional transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-neutral-transversality%22%20in%3Abody) |
| `def:semistatic-strategy` Two-date semistatic trading | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asemistatic-strategy%22%20in%3Abody) |
| `def:sharpe-ratio` Sharpe ratio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asharpe-ratio%22%20in%3Abody) |
| `def:snell-envelope` Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asnell-envelope%22%20in%3Abody) |
| `def:standard-normal-cdf` Standard normal distribution function Φ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astandard-normal-cdf%22%20in%3Abody) |
| `def:state-price-pricing` Pricing by state prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astate-price-pricing%22%20in%3Abody) |
| `def:survival-function` Survival function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asurvival-function%22%20in%3Abody) |
| `def:survival-probability` Survival probability of a life aged x | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asurvival-probability%22%20in%3Abody) |
| `def:v3-position-value` Value of a concentrated-liquidity position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Av3-position-value%22%20in%3Abody) |
| `thm:affine-bond-pde` Affine bond prices solve the term-structure equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-bond-pde%22%20in%3Abody) |
| `thm:carr-madan` Carr–Madan spanning identity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acarr-madan%22%20in%3Abody) |
| `thm:change-of-numeraire` Change of numéraire | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Achange-of-numeraire%22%20in%3Abody) |
| `thm:cir-bond-loadings` CIR bond-price loadings | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acir-bond-loadings%22%20in%3Abody) |
| `thm:compound-poisson-mgf` Compound Poisson moment generating function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompound-poisson-mgf%22%20in%3Abody) |
| `thm:compound-poisson-wald` Wald's identity for a Poisson count | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompound-poisson-wald%22%20in%3Abody) |
| `thm:cone-separation` Separation theorem for closed convex cones | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acone-separation%22%20in%3Abody) |
| `thm:dcf-trinomial-factors` Recombining trinomial cash-flow factors | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-trinomial-factors%22%20in%3Abody) |
| `thm:doob-decomposition` Doob decomposition | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adoob-decomposition%22%20in%3Abody) |
| `thm:doob-maximal-inequality` Doob's $L^p$ maximal inequality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adoob-maximal-inequality%22%20in%3Abody) |
| `thm:esscher-tilt` Esscher transform of a Gaussian | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aesscher-tilt%22%20in%3Abody) |
| `thm:exponential-martingale-independent-increments` Exponential martingale from independent increments | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-martingale-independent-increments%22%20in%3Abody) |
| `thm:feynman-kac-heat-eq` Feynman–Kac formula for the heat equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afeynman-kac-heat-eq%22%20in%3Abody) |
| `thm:isometry-extension` An isometry on a dense subspace extends to the closure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aisometry-extension%22%20in%3Abody) |
| `thm:kelly-criterion` The Kelly fraction is a critical point of the growth rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-criterion%22%20in%3Abody) |
| `thm:kkt-sufficiency` Karush–Kuhn–Tucker sufficiency for convex quadratic programs | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akkt-sufficiency%22%20in%3Abody) |
| `thm:martingale-transform` Martingale transform | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-transform%22%20in%3Abody) |
| `thm:monte-carlo-consistency` Consistency of the Monte Carlo sample mean | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amonte-carlo-consistency%22%20in%3Abody) |
| `thm:panjer-recursion` Panjer recursion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apanjer-recursion%22%20in%3Abody) |
| `thm:product-path-conditioning` Conditional expectation on an independent product path | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aproduct-path-conditioning%22%20in%3Abody) |
| `thm:propagator-no-arbitrage` Transient-impact propagator: no price manipulation iff positive semidefinite | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apropagator-no-arbitrage%22%20in%3Abody) |
| `thm:sdf-capm-hansen-jagannathan` CAPM from a discount factor affine in the market return | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asdf-capm-hansen-jagannathan%22%20in%3Abody) |
| `thm:stiemke` Stiemke's lemma | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astiemke%22%20in%3Abody) |
| `thm:superhedging-price-lower-bound` The superhedging price dominates every martingale price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-price-lower-bound%22%20in%3Abody) |
| `thm:utility-state-price-density` Marginal utility is a state-price density | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Autility-state-price-density%22%20in%3Abody) |
| `def:american-price` The American price of an exercise right | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-price%22%20in%3Abody) |
| `def:american-put-smooth-solution` Classical solution of the American put problem with a smooth boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-put-smooth-solution%22%20in%3Abody) |
| `def:brownian-family` Independent Brownian family on a filtration | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-family%22%20in%3Abody) |
| `def:bs-call-price` Canonical Black–Scholes call price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abs-call-price%22%20in%3Abody) |
| `def:calibrated-martingale-measures` Calibration to a terminal price law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acalibrated-martingale-measures%22%20in%3Abody) |
| `def:coherent-risk-measure` Coherent risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acoherent-risk-measure%22%20in%3Abody) |
| `def:common-filtration-ito-integral` Filtered Brownian Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acommon-filtration-ito-integral%22%20in%3Abody) |
| `def:heston-transform` The explicit Heston transform | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aheston-transform%22%20in%3Abody) |
| `def:hjm-model` Heath–Jarrow–Morton model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahjm-model%22%20in%3Abody) |
| `def:merton-default-probability` Merton's default probability | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amerton-default-probability%22%20in%3Abody) |
| `def:pricing-functional` The pricing functional | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apricing-functional%22%20in%3Abody) |
| `def:pricing-measure` Pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apricing-measure%22%20in%3Abody) |
| `def:real-erf` The error function erf, erfc and erfinv | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Areal-erf%22%20in%3Abody) |
| `def:svi-durrleman-function` Durrleman's function of an SVI slice | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asvi-durrleman-function%22%20in%3Abody) |
| `def:value-at-risk` Value-at-risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Avalue-at-risk%22%20in%3Abody) |
| `def:wiener-integral` Wiener integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Awiener-integral%22%20in%3Abody) |
| `thm:american-price-snell-envelope` The binomial American price is the Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-price-snell-envelope%22%20in%3Abody) |
| `thm:american-put-boundary-monotone` The exercise boundary of a time-monotone solution is monotone | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-monotone%22%20in%3Abody) |
| `thm:american-put-spot-convexity` Convexity of the American put value in the spot | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-spot-convexity%22%20in%3Abody) |
| `thm:american-put-verification` Verification theorem for the American put value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-verification%22%20in%3Abody) |
| `thm:attainable-claim` Attainability of a claim in a finite-state market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aattainable-claim%22%20in%3Abody) |
| `thm:bermudan-approximation` Bermudan approximation of the American put value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abermudan-approximation%22%20in%3Abody) |
| `thm:bermudan-callable-snell` Callable bonds and Bermudan swaptions by Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abermudan-callable-snell%22%20in%3Abody) |
| `thm:bermudan-snell-envelope` The Bermudan put value is the Snell envelope of the discounted payoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abermudan-snell-envelope%22%20in%3Abody) |
| `thm:binomial-barrier-reflection` Binomial barrier prices via reflection | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-barrier-reflection%22%20in%3Abody) |
| `thm:binomial-representation` Martingale representation in the binomial model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-representation%22%20in%3Abody) |
| `thm:black-litterman-scalar-mixed-estimation` Gaussian conditioning and mixed estimation for a single view | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-litterman-scalar-mixed-estimation%22%20in%3Abody) |
| `thm:bond-immunization` Duration and immunization | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abond-immunization%22%20in%3Abody) |
| `thm:breeden-litzenberger` Breeden–Litzenberger formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abreeden-litzenberger%22%20in%3Abody) |
| `thm:brownian-doob-maximal` Doob's maximal inequality for Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-doob-maximal%22%20in%3Abody) |
| `thm:brownian-nowhere-differentiable` Brownian paths are nowhere differentiable | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-nowhere-differentiable%22%20in%3Abody) |
| `thm:bs-delta` Spot derivative of the Black–Scholes call formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-delta%22%20in%3Abody) |
| `thm:bs-pde` The Black–Scholes formula solves the Black–Scholes equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-pde%22%20in%3Abody) |
| `thm:buhlmann-credibility` Bühlmann credibility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abuhlmann-credibility%22%20in%3Abody) |
| `thm:capm-equilibrium` CAPM beta relation, given tangency of the market portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acapm-equilibrium%22%20in%3Abody) |
| `thm:cir-bond-pde` The CIR bond price solves the CIR term-structure equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acir-bond-pde%22%20in%3Abody) |
| `thm:cml-risk-free-mix` A unique risky and risk-free blend at each Capital Market Line volatility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acml-risk-free-mix%22%20in%3Abody) |
| `thm:coin-flip-markov` The coin-flip law is a Markov chain's path law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acoin-flip-markov%22%20in%3Abody) |
| `thm:compensated-claims-martingale` Compensated claims martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompensated-claims-martingale%22%20in%3Abody) |
| `thm:compensated-poisson-integral` Compensated-Poisson integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompensated-poisson-integral%22%20in%3Abody) |
| `thm:complete-mix-convex-order-minimum` A complete mix is the convex-order minimum of the sum | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomplete-mix-convex-order-minimum%22%20in%3Abody) |
| `thm:continuous-ftap` An equivalent martingale measure excludes simple arbitrage in continuous time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-ftap%22%20in%3Abody) |
| `thm:continuous-nflvr` First fundamental theorem for continuous paths and admissible limits | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-nflvr%22%20in%3Abody) |
| `thm:cramer-lundberg-claims` Cramér–Lundberg claims | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acramer-lundberg-claims%22%20in%3Abody) |
| `thm:dcf-constant-cost-counterexample` Risk-neutral transversality in the constant-cost example | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-constant-cost-counterexample%22%20in%3Abody) |
| `thm:dcf-finite-continuation` Conditional DCF through a finite cutoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-finite-continuation%22%20in%3Abody) |
| `thm:dcf-gains-emm` Discounted gains and the one-period pricing equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-gains-emm%22%20in%3Abody) |
| `thm:dcf-recombining-cash-flow` Martingale cash flows on a recombining trinomial tree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-recombining-cash-flow%22%20in%3Abody) |
| `thm:dmw-multi-asset` Dalang–Morton–Willinger for several assets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Admw-multi-asset%22%20in%3Abody) |
| `thm:embedded-ruin-bound` Lundberg's inequality for the embedded walk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aembedded-ruin-bound%22%20in%3Abody) |
| `thm:entropic-risk-certainty-equivalent` Entropic risk is the certainty equivalent of exponential utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropic-risk-certainty-equivalent%22%20in%3Abody) |
| `thm:equicorrelated-flat-index-variance` Variance of an equally weighted equicorrelated index | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aequicorrelated-flat-index-variance%22%20in%3Abody) |
| `thm:equicorrelated-systematic-floor` Systematic variance floor under equicorrelation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aequicorrelated-systematic-floor%22%20in%3Abody) |
| `thm:equicorrelation-psd` Admissible equicorrelation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aequicorrelation-psd%22%20in%3Abody) |
| `thm:expected-utility-axioms` Expected utility satisfies independence and continuity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-utility-axioms%22%20in%3Abody) |
| `thm:expected-utility-integral` Expected utility is the integral against the lottery | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-utility-integral%22%20in%3Abody) |
| `thm:extreme-local-martingale` Extremality and density of trading gains | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aextreme-local-martingale%22%20in%3Abody) |
| `thm:finite-variation-local-martingale` A continuous local martingale of finite variation vanishes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-variation-local-martingale%22%20in%3Abody) |
| `thm:first-ftap` First fundamental theorem on a finite space (Harrison–Pliska) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afirst-ftap%22%20in%3Abody) |
| `thm:forward-measure` Forward measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aforward-measure%22%20in%3Abody) |
| `thm:frechet-hoeffding` Fréchet–Hoeffding bounds | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afrechet-hoeffding%22%20in%3Abody) |
| `thm:futures-basis-convergence` Contango, backwardation and basis convergence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afutures-basis-convergence%22%20in%3Abody) |
| `thm:gaussian-quantile` Gaussian quantile function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-quantile%22%20in%3Abody) |
| `thm:hansen-jagannathan-bound` The Hansen–Jagannathan bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahansen-jagannathan-bound%22%20in%3Abody) |
| `thm:implied-vol-existence` Implied volatility for every arbitrage-free price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-existence%22%20in%3Abody) |
| `thm:intensity-default-model` Intensity model of default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintensity-default-model%22%20in%3Abody) |
| `thm:jump-diffusion-law` Compound-Poisson and jump-diffusion law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-law%22%20in%3Abody) |
| `thm:jump-diffusion-mixing` Merton's jump-diffusion formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-mixing%22%20in%3Abody) |
| `thm:kelly-even-money-sigmoid-pricing` The sigmoid Kelly stake makes the even-money bet fair | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-even-money-sigmoid-pricing%22%20in%3Abody) |
| `thm:kelly-fixed-fraction-horizon` The Kelly fraction maximizes log growth across iid repetitions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-fixed-fraction-horizon%22%20in%3Abody) |
| `thm:key-rate-duration` Key-rate durations | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-rate-duration%22%20in%3Abody) |
| `thm:large-pool-loss` Large homogeneous pool loss law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-pool-loss%22%20in%3Abody) |
| `thm:levy-characterization` Lévy's characterization of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alevy-characterization%22%20in%3Abody) |
| `thm:life-insurance-epv` Whole-life insurance and the life annuity-due: A = 1 − d ä | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alife-insurance-epv%22%20in%3Abody) |
| `thm:longstaff-schwartz-population` Population Longstaff-Schwartz convergence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alongstaff-schwartz-population%22%20in%3Abody) |
| `thm:mack-chain-ladder` Mack's model: the chain-ladder predictions are a martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amack-chain-ladder%22%20in%3Abody) |
| `thm:markov-path-law` Ionescu–Tulcea theorem: the law of a Markov chain | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkov-path-law%22%20in%3Abody) |
| `thm:markowitz-kkt-necessity` Markowitz first-order conditions are necessary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkowitz-kkt-necessity%22%20in%3Abody) |
| `thm:markowitz-lagrangian` Markowitz mean–variance optimality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkowitz-lagrangian%22%20in%3Abody) |
| `thm:marshall-olkin` Marshall–Olkin first-to-default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarshall-olkin%22%20in%3Abody) |
| `thm:martingale-convergence` Convergence of L²-bounded martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-convergence%22%20in%3Abody) |
| `thm:merton-risk-neutral-drift` Risk-neutral drift of a jump-diffusion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-risk-neutral-drift%22%20in%3Abody) |
| `thm:one-factor-copula-default` One-factor Gaussian copula default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-factor-copula-default%22%20in%3Abody) |
| `thm:panjer-mean` The mean of Panjer's law is Wald's mean | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apanjer-mean%22%20in%3Abody) |
| `thm:poisson-interarrival-iid` Poisson interarrivals are iid exponential | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-interarrival-iid%22%20in%3Abody) |
| `thm:poisson-process-wald` Wald's identity along a Poisson process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-process-wald%22%20in%3Abody) |
| `thm:premium-is-price` The life annuity-due is a contract value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apremium-is-price%22%20in%3Abody) |
| `thm:pricing-equation-dirichlet` Existence for the local Dirichlet problem of the pricing equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apricing-equation-dirichlet%22%20in%3Abody) |
| `thm:purged-cv-independence` Purged cross-validation: σ-algebra independence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apurged-cv-independence%22%20in%3Abody) |
| `thm:quadratic-variation` Quadratic variation of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquadratic-variation%22%20in%3Abody) |
| `thm:quantile-convergence-in-distribution` Quantiles under convergence in distribution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-convergence-in-distribution%22%20in%3Abody) |
| `thm:quantile-transform` Quantile transform and probability integral transform | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-transform%22%20in%3Abody) |
| `thm:reflection-principle` Reflection principle for Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflection-principle%22%20in%3Abody) |
| `thm:risk-parity-foc` The log-barrier first-order condition gives risk parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-parity-foc%22%20in%3Abody) |
| `thm:risk-parity-n-asset` N-asset risk parity exists and is unique | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-parity-n-asset%22%20in%3Abody) |
| `thm:scheduled-snell-predictable-antitone` The scheduled Snell predictable part is nonincreasing | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ascheduled-snell-predictable-antitone%22%20in%3Abody) |
| `thm:single-index-variance-by-beta` Single-index variance decomposition by portfolio beta | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asingle-index-variance-by-beta%22%20in%3Abody) |
| `thm:snell-doob-decomposition` Doob decomposition of the Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asnell-doob-decomposition%22%20in%3Abody) |
| `thm:snell-envelope` Snell's theorem: the envelope is the value of optimal stopping | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asnell-envelope%22%20in%3Abody) |
| `thm:snell-optional-sampling` Optional sampling under the Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asnell-optional-sampling%22%20in%3Abody) |
| `thm:ssvi-slice-is-raw-svi` An SSVI slice is a raw SVI slice | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Assvi-slice-is-raw-svi%22%20in%3Abody) |
| `thm:static-parity` Static parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astatic-parity%22%20in%3Abody) |
| `thm:strong-markov` Strong Markov property of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astrong-markov%22%20in%3Abody) |
| `thm:superhedging-duality` Superhedging duality, one period and finitely many states | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-duality%22%20in%3Abody) |
| `thm:survival-model` Survival model and life tables | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asurvival-model%22%20in%3Abody) |
| `thm:svi-positive-variance` Positivity of the raw SVI total variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-positive-variance%22%20in%3Abody) |
| `thm:thiele-reserve` Thiele's differential equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Athiele-reserve%22%20in%3Abody) |
| `thm:tranche-leg-price` A CDO tranche leg is a contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atranche-leg-price%22%20in%3Abody) |
| `thm:two-asset-risk-parity` Risk parity for two assets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atwo-asset-risk-parity%22%20in%3Abody) |
| `thm:uncorrelated-portfolio-diversification` Diversification of uncorrelated returns | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auncorrelated-portfolio-diversification%22%20in%3Abody) |
| `thm:unilateral-cva` Credit valuation adjustment | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aunilateral-cva%22%20in%3Abody) |
| `thm:uniswap-v3-covered-call` A concentrated-liquidity position is dominated by a covered call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniswap-v3-covered-call%22%20in%3Abody) |
| `thm:variance-optimal-hedging` Variance-optimal hedging in a finite-state market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-optimal-hedging%22%20in%3Abody) |
| `thm:variance-swap-jump-bias` Variance swap and the log contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-swap-jump-bias%22%20in%3Abody) |
| `thm:variance-var-risk-parity` Variance risk parity and centered component value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-var-risk-parity%22%20in%3Abody) |
| `thm:vasicek-bond-pde` The Vasicek bond price solves the term-structure equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-bond-pde%22%20in%3Abody) |
| `thm:willow-tree-brownian-covariance` The willow tree reproduces Brownian covariance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awillow-tree-brownian-covariance%22%20in%3Abody) |
| `def:canonical-american-price` The canonical American put price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acanonical-american-price%22%20in%3Abody) |
| `def:dcf-fundamental-deflated-value` Fundamental deflated cashflow value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adcf-fundamental-deflated-value%22%20in%3Abody) |
| `def:ex-dividend-price` Ex-dividend price of a dated claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aex-dividend-price%22%20in%3Abody) |
| `def:expected-shortfall` Expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aexpected-shortfall%22%20in%3Abody) |
| `def:gaussian-factor-copula` One-factor Gaussian copula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-factor-copula%22%20in%3Abody) |
| `def:ito-integral-clm` Itô integral and Itô isometry | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aito-integral-clm%22%20in%3Abody) |
| `def:local-ito-pathwise-square-integrable` Predictable Brownian integral by energy localization | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alocal-ito-pathwise-square-integrable%22%20in%3Abody) |
| `def:market-upper-price` The upper market price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarket-upper-price%22%20in%3Abody) |
| `def:stock-price-model` Stock-price model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astock-price-model%22%20in%3Abody) |
| `thm:aave-health-factor-bound` Aave multi-asset health factor: a liquidation bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaave-health-factor-bound%22%20in%3Abody) |
| `thm:aave-liquidation-kmv` Liquidation of a lending position is Merton default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaave-liquidation-kmv%22%20in%3Abody) |
| `thm:american-put-dominates-european` The American put value dominates the Black–Scholes European price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-dominates-european%22%20in%3Abody) |
| `thm:american-put-obstacle-comparison` Comparison with subsolutions for a classical solution, across the obstacle | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-obstacle-comparison%22%20in%3Abody) |
| `thm:american-put-time-monotonicity` More time to expiry cannot reduce the price of a classical solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-time-monotonicity%22%20in%3Abody) |
| `thm:american-put-total-return-market` The American dividend put in the total-return Black–Scholes market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-total-return-market%22%20in%3Abody) |
| `thm:american-put-waiting-inequality` Dynamic programming: the American put value dominates its discounted evolution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-waiting-inequality%22%20in%3Abody) |
| `thm:apt-pricing` APT exact-factor pricing | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aapt-pricing%22%20in%3Abody) |
| `thm:asian-price-bounds` Arithmetic average-strike call under Black–Scholes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-price-bounds%22%20in%3Abody) |
| `thm:bachelier-call` Bachelier call price formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abachelier-call%22%20in%3Abody) |
| `thm:balancer-invariant` Balancer constant-mean AMM | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abalancer-invariant%22%20in%3Abody) |
| `thm:binomial-american-market` The binomial American put is the market's American price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-american-market%22%20in%3Abody) |
| `thm:binomial-knock-in-market` The binomial market prices the knock-in by reflection | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-knock-in-market%22%20in%3Abody) |
| `thm:black76-caplet` Black's caplet formula, given a lognormal forward rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack76-caplet%22%20in%3Abody) |
| `thm:bounded-law-complete-mixability` Complete mixability of bounded absolutely continuous laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abounded-law-complete-mixability%22%20in%3Abody) |
| `thm:bracket-compensator` Bracket of the Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abracket-compensator%22%20in%3Abody) |
| `thm:bs-canonical-delta` Spot derivative of the canonical Black–Scholes call price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-canonical-delta%22%20in%3Abody) |
| `thm:capm-from-sharpe-stationarity` CAPM from stationary squared Sharpe in a two-asset market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acapm-from-sharpe-stationarity%22%20in%3Abody) |
| `thm:carr-lee-moment` Lee's moment formula for implied variance at large strikes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acarr-lee-moment%22%20in%3Abody) |
| `thm:cms-convexity-adjustment` CMS convexity adjustment in the linear terminal swap-rate model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acms-convexity-adjustment%22%20in%3Abody) |
| `thm:coherent-risk-representation` Robust representation of coherent risk measures on a finite space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acoherent-risk-representation%22%20in%3Abody) |
| `thm:conditional-expectation-pricing-measure` A conditional-expectation process is priced by its own measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconditional-expectation-pricing-measure%22%20in%3Abody) |
| `thm:continuous-price-interval` Open price interval for a nonreplicable bounded claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-price-interval%22%20in%3Abody) |
| `thm:continuous-second-ftap` The second fundamental theorem on a chosen information set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-second-ftap%22%20in%3Abody) |
| `thm:continuous-superhedging` Least cost of a superhedge for a bounded claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-superhedging%22%20in%3Abody) |
| `thm:credit-portfolio-is-merton` The one-factor credit portfolio is Merton's | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acredit-portfolio-is-merton%22%20in%3Abody) |
| `thm:crr-bs-call-rate` An explicit inverse-step error bound for the CRR European call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-bs-call-rate%22%20in%3Abody) |
| `thm:crr-bs-convergence` Cox–Ross–Rubinstein convergence to Black–Scholes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-bs-convergence%22%20in%3Abody) |
| `thm:cva-is-price` CVA is the price of the default loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acva-is-price%22%20in%3Abody) |
| `thm:dcf-deflated-transversality` Fixed-measure DCF uniqueness under transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-deflated-transversality%22%20in%3Abody) |
| `thm:dcf-ftap` Finite-horizon FTAP for discounted cash flow | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-ftap%22%20in%3Abody) |
| `thm:dcf-ftap-continuation` Discounted cash-flow valuation under a gains martingale measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-ftap-continuation%22%20in%3Abody) |
| `thm:dcf-ftap-integrable` Finite-horizon DCF under integrable cash flows | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-ftap-integrable%22%20in%3Abody) |
| `thm:dcf-risk-free-debt-interest` Interest on default-free refinanced debt | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-risk-free-debt-interest%22%20in%3Abody) |
| `thm:dcf-transversality-uniform-integrability` Uniform integrability and subjective conditional transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-transversality-uniform-integrability%22%20in%3Abody) |
| `thm:dcf-valuation` Finite-horizon discounted cash-flow valuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-valuation%22%20in%3Abody) |
| `thm:dmw-ftap` Dalang–Morton–Willinger FTAP on a market trading grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Admw-ftap%22%20in%3Abody) |
| `thm:dupire-zero-rates` Dupire's formula at zero rates, from the conditional local variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adupire-zero-rates%22%20in%3Abody) |
| `thm:dynamic-superhedging` Dynamic superhedging on a finite state space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-superhedging%22%20in%3Abody) |
| `thm:esscher-premium-is-price` The Esscher premium is a price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aesscher-premium-is-price%22%20in%3Abody) |
| `thm:expected-utility-risk-aversion` Arrow–Pratt risk aversion gives the Gaussian CARA risk premium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-utility-risk-aversion%22%20in%3Abody) |
| `thm:finite-chain-visit-convergence` Convergence of finite-chain visit probabilities | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-chain-visit-convergence%22%20in%3Abody) |
| `thm:finite-complete-superhedging` Superhedging at the unique price in a finite complete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-complete-superhedging%22%20in%3Abody) |
| `thm:first-passage-increment` First-passage increments of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afirst-passage-increment%22%20in%3Abody) |
| `thm:gaussian-portfolio-var` Value-at-risk of a Gaussian portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-portfolio-var%22%20in%3Abody) |
| `thm:girsanov-brownian-characterisation` Girsanov's theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agirsanov-brownian-characterisation%22%20in%3Abody) |
| `thm:girsanov-continuous-emm` Girsanov EMM from the Itô tower | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agirsanov-continuous-emm%22%20in%3Abody) |
| `thm:glivenko-cantelli` Glivenko–Cantelli theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglivenko-cantelli%22%20in%3Abody) |
| `thm:gordon-growth-transversality` Gordon–Shapiro valuation and transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agordon-growth-transversality%22%20in%3Abody) |
| `thm:grid-replication` Replication of terminal claims at the market price on a complete grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agrid-replication%22%20in%3Abody) |
| `thm:heston-pde` The explicit Heston transform solves the pricing equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-pde%22%20in%3Abody) |
| `thm:immunization-market-price` Immunization for market prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimmunization-market-price%22%20in%3Abody) |
| `thm:implied-vol-large-strike` Gulisashvili's formula: implied volatility at large strikes and the tail index | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-large-strike%22%20in%3Abody) |
| `thm:implied-vol-newton` Bracketed iteration with a Newton proposal: enclosure and bisection rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-newton%22%20in%3Abody) |
| `thm:integrable-superhedging` Finite superhedging cost for claims bounded below | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintegrable-superhedging%22%20in%3Abody) |
| `thm:interest-rate-parity` Covered interest-rate parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainterest-rate-parity%22%20in%3Abody) |
| `thm:ito-formula-family-random-start` Itô's formula from a random start on a Brownian family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-family-random-start%22%20in%3Abody) |
| `thm:ito-integral-martingale` General-integrand Itô process is a martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-integral-martingale%22%20in%3Abody) |
| `thm:ito-process-local-martingale-iff-zero-drift` An Itô process is a local martingale iff its drift vanishes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-process-local-martingale-iff-zero-drift%22%20in%3Abody) |
| `thm:jump-diffusion-incompleteness` Incompleteness of jump-diffusion markets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-incompleteness%22%20in%3Abody) |
| `thm:jump-diffusion-price` Jump-diffusion prices under the Esscher pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-price%22%20in%3Abody) |
| `thm:key-rate-grid-interpolation` Interpolation between key-rate tenors | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-rate-grid-interpolation%22%20in%3Abody) |
| `thm:kyle-market-pricing-measure` The Kyle market is priced by its own measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-market-pricing-measure%22%20in%3Abody) |
| `thm:lmm-forward-martingale` LIBOR market model forward martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Almm-forward-martingale%22%20in%3Abody) |
| `thm:local-martingale-iff-zero-drift` A drift plus a local martingale is a local martingale iff the drift vanishes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alocal-martingale-iff-zero-drift%22%20in%3Abody) |
| `thm:log-utility-acceptance` Acceptance sets from expected utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-utility-acceptance%22%20in%3Abody) |
| `thm:lower-bounded-price-interval` Price intervals for claims bounded below | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alower-bounded-price-interval%22%20in%3Abody) |
| `thm:lp-position-price` An AMM liquidity position is a contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alp-position-price%22%20in%3Abody) |
| `thm:lundberg-ruin-bound` Lundberg ruin bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alundberg-ruin-bound%22%20in%3Abody) |
| `thm:marginal-utility-is-sdf` Marginal utility is the stochastic discount factor of a complete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarginal-utility-is-sdf%22%20in%3Abody) |
| `thm:margrabe` Margrabe's exchange option formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amargrabe%22%20in%3Abody) |
| `thm:market-call-price-normalized` A pricing measure gives a normalised call price function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-call-price-normalized%22%20in%3Abody) |
| `thm:market-call-surface` Breeden–Litzenberger for a market's call prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-call-surface%22%20in%3Abody) |
| `thm:market-carr-madan` Carr–Madan replication in a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-carr-madan%22%20in%3Abody) |
| `thm:market-continuous-ftap` Pricing measures for a continuous market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-continuous-ftap%22%20in%3Abody) |
| `thm:market-ftap` Grid FTAP for a finite reference measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-ftap%22%20in%3Abody) |
| `thm:market-hansen-jagannathan` The Hansen–Jagannathan bound for a market with a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-hansen-jagannathan%22%20in%3Abody) |
| `thm:market-price-process` A common continuous version of the deflated contract price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-price-process%22%20in%3Abody) |
| `thm:market-sdf-capm` The security market line for a market with a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-sdf-capm%22%20in%3Abody) |
| `thm:market-static-calibration` Simultaneous calibration of cashflow prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-static-calibration%22%20in%3Abody) |
| `thm:merton-structural-default` Merton's structural model of default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-structural-default%22%20in%3Abody) |
| `thm:model-free-variance` Model-free implied variance as a $1/K^2$ strip of options | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amodel-free-variance%22%20in%3Abody) |
| `thm:monte-carlo-pricing` Monte Carlo pricing of a measurable European payoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amonte-carlo-pricing%22%20in%3Abody) |
| `thm:novikov-girsanov` Girsanov's theorem under Novikov's condition | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anovikov-girsanov%22%20in%3Abody) |
| `thm:one-law-replication` Testing exact admissible replication at a single price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-law-replication%22%20in%3Abody) |
| `thm:physical-measure-pricing` Black–Scholes pricing under the physical measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aphysical-measure-pricing%22%20in%3Abody) |
| `thm:poisson-ruin` Lundberg's inequality from Poisson arrivals | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-ruin%22%20in%3Abody) |
| `thm:potential-future-exposure` Potential future exposure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apotential-future-exposure%22%20in%3Abody) |
| `thm:put-call-parity` Put-call parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aput-call-parity%22%20in%3Abody) |
| `thm:reflected-ou-half-normal` Reflected Ornstein–Uhlenbeck law at a fixed time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflected-ou-half-normal%22%20in%3Abody) |
| `thm:revealed-market` The market of a value revealed at a random time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arevealed-market%22%20in%3Abody) |
| `thm:risk-measure-families` Entropic, distortion and expectile risk measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-measure-families%22%20in%3Abody) |
| `thm:scheduled-snell-compensator` The scheduled Snell compensator through first contact | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ascheduled-snell-compensator%22%20in%3Abody) |
| `thm:sde-pathwise-uniqueness` Pathwise uniqueness for Itô SDEs with Lipschitz coefficients | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-pathwise-uniqueness%22%20in%3Abody) |
| `thm:sde-strong-solution` The Picard map of a Lipschitz SDE has a unique fixed point on every horizon | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-strong-solution%22%20in%3Abody) |
| `thm:second-ftap` Second fundamental theorem on a finite space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-ftap%22%20in%3Abody) |
| `thm:second-ftap-converse` The second fundamental theorem on a general probability space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-ftap-converse%22%20in%3Abody) |
| `thm:semistatic-no-arbitrage` Calibration and the absence of semistatic arbitrage | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemistatic-no-arbitrage%22%20in%3Abody) |
| `thm:sklar` Sklar's theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asklar%22%20in%3Abody) |
| `thm:sklar-general` Sklar's theorem for arbitrary margins | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asklar-general%22%20in%3Abody) |
| `thm:stochastic-fubini-process` Stochastic Fubini for the integral process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini-process%22%20in%3Abody) |
| `thm:superhedging-coherent` The superhedging price is a coherent risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-coherent%22%20in%3Abody) |
| `thm:svi-durrleman-call-convexity` Durrleman's condition is the convexity of the call in strike | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-durrleman-call-convexity%22%20in%3Abody) |
| `thm:svi-polynomial-sign-certificate` Polynomial-sign certificate for butterfly-free raw SVI | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-polynomial-sign-certificate%22%20in%3Abody) |
| `thm:tangent-portfolio-efficient` Tangent portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atangent-portfolio-efficient%22%20in%3Abody) |
| `thm:var-not-subadditive` Value-at-risk is not subadditive | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avar-not-subadditive%22%20in%3Abody) |
| `thm:vasicek-market` The Vasicek bond market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-market%22%20in%3Abody) |
| `thm:vasicek-price-solves-pde` The Vasicek market price solves the Vasicek PDE | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-price-solves-pde%22%20in%3Abody) |
| `thm:vasicek-short-rate-law` The Vasicek short rate is Gaussian | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-short-rate-law%22%20in%3Abody) |
| `thm:von-neumann-morgenstern` von Neumann–Morgenstern representation theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avon-neumann-morgenstern%22%20in%3Abody) |
| `thm:zero-coupon-bond-price` The zero-coupon bond price is a price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Azero-coupon-bond-price%22%20in%3Abody) |
| `def:net-ex-dividend-value` Ex-dividend mark of a finite netting set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anet-ex-dividend-value%22%20in%3Abody) |
| `thm:admissible-replication` The value process of an integrable contract bounded below | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aadmissible-replication%22%20in%3Abody) |
| `thm:american-put-discounted-supermartingale` The discounted American put price is a supermartingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-discounted-supermartingale%22%20in%3Abody) |
| `thm:american-put-near-expiry` Near-expiry behaviour of the exercise boundary of a classical solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-near-expiry%22%20in%3Abody) |
| `thm:american-put-premium` American put early-exercise premium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-premium%22%20in%3Abody) |
| `thm:bachelier-pricing-law` Uniqueness of the terminal pricing law in Bachelier | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abachelier-pricing-law%22%20in%3Abody) |
| `thm:black-scholes-market` Black–Scholes is a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-scholes-market%22%20in%3Abody) |
| `thm:brownian-stock-pricing-law` A Brownian stock determines the terminal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-stock-pricing-law%22%20in%3Abody) |
| `thm:brownian-unhedgeable-claim` One bounded claim witnesses both failures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-unhedgeable-claim%22%20in%3Abody) |
| `thm:brownian-variance-optimal-hedge` Variance-optimal hedging with Brownian price portfolios | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-variance-optimal-hedge%22%20in%3Abody) |
| `thm:bs-call` The Black–Scholes price of a call in the Black–Scholes market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-call%22%20in%3Abody) |
| `thm:cashflow-deflated-gains` Deflated gains of a dated claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-deflated-gains%22%20in%3Abody) |
| `thm:cashflow-ex-dividend-numeraire` Change of numéraire for an ex-dividend schedule | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-ex-dividend-numeraire%22%20in%3Abody) |
| `thm:cashflow-price-at-decomposition` Conditional price of the whole cashflow claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-price-at-decomposition%22%20in%3Abody) |
| `thm:complete-market-scheduled-exercise-hedge-ae` Almost-sure scheduled exercise hedging | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomplete-market-scheduled-exercise-hedge-ae%22%20in%3Abody) |
| `thm:continuous-down-out-value` Reflection and the continuously monitored cashflow | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-down-out-value%22%20in%3Abody) |
| `thm:continuous-grid-completeness` When a finite grid in a continuous market is complete | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-grid-completeness%22%20in%3Abody) |
| `thm:crr-market-call-limit` The CRR market call price converges to the Black–Scholes price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-market-call-limit%22%20in%3Abody) |
| `thm:dcf-fundamental-limit` The conditional cashflow sums converge to fundamental value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-limit%22%20in%3Abody) |
| `thm:dcf-market-price-at` DCF and the conditional market pricing functional | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-market-price-at%22%20in%3Abody) |
| `thm:dcf-miles-ezzell` The Miles–Ezzell WACC adjustment | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-miles-ezzell%22%20in%3Abody) |
| `thm:dynamic-market-grid-superhedging` Dynamic superhedging in the sampled market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-market-grid-superhedging%22%20in%3Abody) |
| `thm:dynamic-superhedge-attainment` Attainment of the dynamic hedging cost | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-superhedge-attainment%22%20in%3Abody) |
| `thm:empirical-cdf-strong-law` Strong law for the empirical distribution function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aempirical-cdf-strong-law%22%20in%3Abody) |
| `thm:es-convex-order` Expected shortfall respects convex order | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aes-convex-order%22%20in%3Abody) |
| `thm:euler-allocation` Euler allocation of Gaussian value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aeuler-allocation%22%20in%3Abody) |
| `thm:expected-shortfall-coherent` Expected shortfall is a law-invariant coherent risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-coherent%22%20in%3Abody) |
| `thm:expected-shortfall-dual` Dual representation of expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-dual%22%20in%3Abody) |
| `thm:expected-shortfall-mean-equality` Expected shortfall equals the mean only for a constant loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-mean-equality%22%20in%3Abody) |
| `thm:expected-shortfall-not-elicitable` Expected shortfall is not elicitable | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-not-elicitable%22%20in%3Abody) |
| `thm:expectile-mean-shortfall` Upper expectiles lie between the mean and expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpectile-mean-shortfall%22%20in%3Abody) |
| `thm:extreme-law-uniqueness` One extreme local martingale law implies uniqueness | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aextreme-law-uniqueness%22%20in%3Abody) |
| `thm:forward-start-call` The forward-start call in the Black–Scholes market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aforward-start-call%22%20in%3Abody) |
| `thm:gaussian-portfolio-var-gradient` The gradient of Gaussian portfolio value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-portfolio-var-gradient%22%20in%3Abody) |
| `thm:gaussian-risk-kkt-sufficiency` Mean–variance KKT conditions for Gaussian risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-risk-kkt-sufficiency%22%20in%3Abody) |
| `thm:glosten-milgrom-pricing-measure` The Glosten–Milgrom quote sequence is a martingale for the dealer's measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglosten-milgrom-pricing-measure%22%20in%3Abody) |
| `thm:hedged-position-risk` Risk of a hedged position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahedged-position-risk%22%20in%3Abody) |
| `thm:heston-cf` Heston log-price characteristic function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-cf%22%20in%3Abody) |
| `thm:hjm-affine-models` HJM with exponential volatility gives the Hull–White bond | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-affine-models%22%20in%3Abody) |
| `thm:hoeffding-covariance` Hoeffding's covariance identity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahoeffding-covariance%22%20in%3Abody) |
| `thm:impermanent-loss` Impermanent loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimpermanent-loss%22%20in%3Abody) |
| `thm:ito-formula-c2` Itô's formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-c2%22%20in%3Abody) |
| `thm:ito-formula-family-local-energy` Itô's formula for continuous unbounded coefficients on a Brownian family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-family-local-energy%22%20in%3Abody) |
| `thm:joint-cva-grid` Default-loss valuation on exact default dates | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajoint-cva-grid%22%20in%3Abody) |
| `thm:key-rate-market-price` Key-rate durations for market prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-rate-market-price%22%20in%3Abody) |
| `thm:kyle-equilibrium` Kyle single-period equilibrium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-equilibrium%22%20in%3Abody) |
| `thm:log-optimal-numeraire-one-period` A stationary log portfolio is the numéraire portfolio, one period | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-optimal-numeraire-one-period%22%20in%3Abody) |
| `thm:margrabe-numeraire` Margrabe's formula under the $S^2$-numéraire measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amargrabe-numeraire%22%20in%3Abody) |
| `thm:market-completeness` Brownian market: the superreplication price is the market price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-completeness%22%20in%3Abody) |
| `thm:market-continuous-second-ftap` Completeness and the pricing law at maturity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-continuous-second-ftap%22%20in%3Abody) |
| `thm:market-dupire` Dupire's formula for a market's call prices, at zero rates | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-dupire%22%20in%3Abody) |
| `thm:market-grid-superhedging` Superhedging duality on a one-period market grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-grid-superhedging%22%20in%3Abody) |
| `thm:martingale-representation` Martingale representation theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-representation%22%20in%3Abody) |
| `thm:one-date-market` The one-date market and its pricing measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-date-market%22%20in%3Abody) |
| `thm:perron-frobenius-markov` Ergodicity of a finite irreducible Markov chain | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aperron-frobenius-markov%22%20in%3Abody) |
| `thm:piterbarg-counterexample` A law and a continuous scale for which formula (55) fails | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apiterbarg-counterexample%22%20in%3Abody) |
| `thm:piterbarg-criterion` Piterbarg's formula in Gulisashvili's class: exactly the scales with no sharp rises | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apiterbarg-criterion%22%20in%3Abody) |
| `thm:quantile-elicitability` Elicitability of the quantile | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-elicitability%22%20in%3Abody) |
| `thm:rockafellar-uryasev` Rockafellar–Uryasev formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arockafellar-uryasev%22%20in%3Abody) |
| `thm:running-minimum-drift` Running minimum of a Brownian motion with drift | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arunning-minimum-drift%22%20in%3Abody) |
| `thm:schwartz-commodity-futures` Schwartz commodity futures price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aschwartz-commodity-futures%22%20in%3Abody) |
| `thm:sde-continuous-solution` Continuous strong solutions on every horizon | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-continuous-solution%22%20in%3Abody) |
| `thm:spectral-step-coherence` Coherence of finite mixtures of expected-shortfall spectra | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspectral-step-coherence%22%20in%3Abody) |
| `thm:stochastic-fubini` Stochastic Fubini theorem for the Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini%22%20in%3Abody) |
| `thm:stopped-local-ito-energy` Energy stops give true Brownian integral martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astopped-local-ito-energy%22%20in%3Abody) |
| `thm:svi-sigma-zero-certificate` Convexity of the SVI call including the zero-scale slice | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-sigma-zero-certificate%22%20in%3Abody) |
| `thm:valuation-equivalence` Termwise equivalence of subjective and risk-neutral valuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avaluation-equivalence%22%20in%3Abody) |
| `thm:american-put-classical-boundary-convexity` Convexity of the exercise boundary of a classical American put solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-classical-boundary-convexity%22%20in%3Abody) |
| `thm:american-put-classical-verification` A classical solution of the free-boundary problem is the American put value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-classical-verification%22%20in%3Abody) |
| `thm:american-put-optimal-exercise` Optimal exercise of the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-optimal-exercise%22%20in%3Abody) |
| `thm:american-put-premium-strict` Strict American put premium in the deep-in-the-money strip | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-premium-strict%22%20in%3Abody) |
| `thm:asian-one-fixing` One fixing gives the forward-start price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-one-fixing%22%20in%3Abody) |
| `thm:bates-terminal-cf` Bates terminal log-price characteristic function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abates-terminal-cf%22%20in%3Abody) |
| `thm:black-cox-default` Black–Cox first-passage default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-cox-default%22%20in%3Abody) |
| `thm:brownian-claim-disagreement` Two prices for a given unspanned Brownian claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-claim-disagreement%22%20in%3Abody) |
| `thm:brownian-price-sensitivity` Minimum hedging error as a sharp bound on changes of price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-price-sensitivity%22%20in%3Abody) |
| `thm:brownian-second-ftap` Second fundamental theorem for prices driven by one Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-second-ftap%22%20in%3Abody) |
| `thm:bs-american-market` The Black–Scholes market's American put is the canonical American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-american-market%22%20in%3Abody) |
| `thm:bs-delta-hedge` Black–Scholes delta hedging | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-delta-hedge%22%20in%3Abody) |
| `thm:bs-pricing-measure-l2` Uniqueness of the Black–Scholes pricing measure among square-integrable densities | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-pricing-measure-l2%22%20in%3Abody) |
| `thm:cashflow-cutoff-recursion` Cutoff valuation of a dated claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-cutoff-recursion%22%20in%3Abody) |
| `thm:complete-market-scheduled-exercise-hedge` A statewise scheduled exercise hedge in a complete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomplete-market-scheduled-exercise-hedge%22%20in%3Abody) |
| `thm:continuous-down-out-call` The continuously monitored down-and-out Black–Scholes call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-down-out-call%22%20in%3Abody) |
| `thm:contract-exposure-scenario-version` Scenario exposure is invariant across conditional pricing versions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontract-exposure-scenario-version%22%20in%3Abody) |
| `thm:dcf-fundamental-continuation` The residual is the limit of expected continuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-continuation%22%20in%3Abody) |
| `thm:dcf-fundamental-recursion` Fundamental value satisfies the deflated pricing recursion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-recursion%22%20in%3Abody) |
| `thm:dcf-schedule-ex-dividend` DCF of an actual cutoff payment schedule | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-schedule-ex-dividend%22%20in%3Abody) |
| `thm:dividend-down-out-call` Barrier reflection with a continuous dividend yield | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-down-out-call%22%20in%3Abody) |
| `thm:expected-shortfall-perfect-hedge` A perfect hedge uniquely minimizes expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-perfect-hedge%22%20in%3Abody) |
| `thm:finite-optional-decomposition` Optional decomposition on a finite state space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-optional-decomposition%22%20in%3Abody) |
| `thm:fissler-ziegel` A strictly consistent score for value at risk and expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afissler-ziegel%22%20in%3Abody) |
| `thm:gaussian-expected-shortfall` Expected shortfall of a Gaussian loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-expected-shortfall%22%20in%3Abody) |
| `thm:glosten-milgrom-quote` Glosten–Milgrom bid and ask quotes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglosten-milgrom-quote%22%20in%3Abody) |
| `thm:heston-bs-market-limit` As vol-of-vol vanishes the Heston transform is a Black–Scholes price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-bs-market-limit%22%20in%3Abody) |
| `thm:heynen-kat-independent` Heynen–Kat two-asset options with independent drivers | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheynen-kat-independent%22%20in%3Abody) |
| `thm:insured-market` The insured market and its Esscher pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainsured-market%22%20in%3Abody) |
| `thm:ito-formula-2d` Two-process Itô formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-2d%22%20in%3Abody) |
| `thm:ito-formula-local-contdiff` Itô's formula for spatially twice continuously differentiable functions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-local-contdiff%22%20in%3Abody) |
| `thm:ito-product-rule` Itô's product rule | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-product-rule%22%20in%3Abody) |
| `thm:jump-diffusion-market` The jump-diffusion market at one date | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-market%22%20in%3Abody) |
| `thm:kelly-is-log-optimal` The Kelly wealth is the numéraire portfolio of the betting market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-is-log-optimal%22%20in%3Abody) |
| `thm:kelly-position-pricing-probability` The physical and pricing probabilities determine the Kelly position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-position-pricing-probability%22%20in%3Abody) |
| `thm:kyle-equilibrium-unique` Uniqueness of the Kyle equilibrium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-equilibrium-unique%22%20in%3Abody) |
| `thm:kyle-permanent-impact-no-manipulation` Kyle's equilibrium slope, as a constant propagator, admits no price manipulation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-permanent-impact-no-manipulation%22%20in%3Abody) |
| `thm:large-portfolio-limit` Vasicek's large-portfolio limit | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-portfolio-limit%22%20in%3Abody) |
| `thm:merton-calibration` Unique Merton calibration from equity value and volatility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-calibration%22%20in%3Abody) |
| `thm:merton-credit-spread` Merton's credit spread | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-credit-spread%22%20in%3Abody) |
| `thm:netted-first-to-default-closeout` First-to-default CVA and DVA from a cashflow book | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anetted-first-to-default-closeout%22%20in%3Abody) |
| `thm:smile-no-arbitrage` Roper's converse: every normalised call price function is a market's | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmile-no-arbitrage%22%20in%3Abody) |
| `thm:svi-tail-condition` The tail condition for raw SVI and butterfly-free slices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-tail-condition%22%20in%3Abody) |
| `thm:time-dependent-vol-market` Black–Scholes with a deterministic volatility clock is a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-dependent-vol-market%22%20in%3Abody) |
| `thm:trinomial-moment-matching` Trinomial lattice step as a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atrinomial-moment-matching%22%20in%3Abody) |
| `thm:wrong-way-grid-cva` Wrong-way risk correction on a default grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awrong-way-grid-cva%22%20in%3Abody) |
| `thm:american-put-boundary-speed` Strictly negative speed of the exercise boundary of a classical solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-speed%22%20in%3Abody) |
| `thm:american-put-interior-pde` The American put price solves the pricing equation in the continuation region | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-interior-pde%22%20in%3Abody) |
| `thm:american-put-smooth-fit` Smooth fit for the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-smooth-fit%22%20in%3Abody) |
| `thm:binomial-american-hedge` The binomial exercise hedge with predictable consumption | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-american-hedge%22%20in%3Abody) |
| `thm:brownian-claim-replication` Replication at a proposed price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-claim-replication%22%20in%3Abody) |
| `thm:bs-pricing-measure-unique-general` Black–Scholes uniqueness for every pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-pricing-measure-unique-general%22%20in%3Abody) |
| `thm:cashflow-stopping-cutoff-recursion` Dated cashflow valuation through a stopping time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-stopping-cutoff-recursion%22%20in%3Abody) |
| `thm:cds-spread-exposure-correction` One-period CDS spread and the dependence correction | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acds-spread-exposure-correction%22%20in%3Abody) |
| `thm:dcf-fundamental-residual` The residual of a deflated firm value is a nonnegative martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-residual%22%20in%3Abody) |
| `thm:dcf-fundamental-transversality` Transversality selects the fundamental value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-transversality%22%20in%3Abody) |
| `thm:equicorrelated-gaussian-es-minimum` Equal weights minimize expected shortfall under equicorrelation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aequicorrelated-gaussian-es-minimum%22%20in%3Abody) |
| `thm:gaussian-expected-shortfall-hedge` The Gaussian expected-shortfall hedge ratio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-expected-shortfall-hedge%22%20in%3Abody) |
| `thm:gaussian-markowitz-es` Markowitz conditions for Gaussian portfolio expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-markowitz-es%22%20in%3Abody) |
| `thm:jump-diffusion-market-incomplete` The jump-diffusion market has two pricing measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-market-incomplete%22%20in%3Abody) |
| `thm:liquidation-first-passage` Liquidation before maturity as first passage | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aliquidation-first-passage%22%20in%3Abody) |
| `thm:perpetual-american` Perpetual American option | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aperpetual-american%22%20in%3Abody) |
| `thm:quotes-market-realisation` Arbitrage-free call quotes are the prices of a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquotes-market-realisation%22%20in%3Abody) |
| `thm:svi-market-realisation` A butterfly-free SVI slice is a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-market-realisation%22%20in%3Abody) |
| `thm:american-put-boundary-continuous` Continuity of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-continuous%22%20in%3Abody) |
| `thm:american-put-gap-complete-monotonicity-obstruction` A Pick obstruction for the American put boundary gaps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-gap-complete-monotonicity-obstruction%22%20in%3Abody) |
| `thm:american-put-stock-boundary-curvature` Strict convexity of the exercise boundary in stock units for a classical solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-stock-boundary-curvature%22%20in%3Abody) |
| `thm:binomial-exercise-least-hedging-capital` The binomial exercise value is the least hedging capital | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-exercise-least-hedging-capital%22%20in%3Abody) |
| `thm:bs-arbitrage-free-price` The Black–Scholes call price and its stock hedge | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-arbitrage-free-price%22%20in%3Abody) |
| `thm:bs-call-wealth` The admissible wealth process for a Black–Scholes call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-call-wealth%22%20in%3Abody) |
| `thm:american-put-free-boundary-solution` The American put price solves the free-boundary problem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-free-boundary-solution%22%20in%3Abody) |
| `thm:american-put-boundary-convex` Convexity of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-convex%22%20in%3Abody) |
| `thm:american-put-boundary-hypertranscendental` Hypertranscendence of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-hypertranscendental%22%20in%3Abody) |
| `thm:american-put-late-maturity-convexity` Strict convexity of the American put boundary beyond an explicit maturity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-late-maturity-convexity%22%20in%3Abody) |
| `thm:american-put-price-c1` The canonical American put market price is jointly C¹ at positive maturities | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-price-c1%22%20in%3Abody) |
| `thm:american-put-smooth-boundary` Smoothness of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-smooth-boundary%22%20in%3Abody) |
| `def:marchenko-pastur-law` The Marchenko–Pastur law | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarchenko-pastur-law%22%20in%3Abody) |
| `def:markov-martingale` Markov martingales | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarkov-martingale%22%20in%3Abody) |
| `def:nondominated-model` Nondominated models | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anondominated-model%22%20in%3Abody) |
| `def:optimal-dividend-problem` Optimal dividend problems | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aoptimal-dividend-problem%22%20in%3Abody) |
| `def:path-signature` Signatures of paths | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apath-signature%22%20in%3Abody) |
| `def:relaxed-controlled-diffusion` Relaxed controlled diffusions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arelaxed-controlled-diffusion%22%20in%3Abody) |
| `def:sabr-model` The SABR model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asabr-model%22%20in%3Abody) |
| `def:stochastic-volterra-equation` Stochastic Volterra equations | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astochastic-volterra-equation%22%20in%3Abody) |
| `def:supercooled-stefan-solution` Physical solutions of the supercooled Stefan problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asupercooled-stefan-solution%22%20in%3Abody) |
| `def:zakai-equation` The Zakai equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Azakai-equation%22%20in%3Abody) |
| `thm:affine-term-structure` Affine term structure | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-term-structure%22%20in%3Abody) |
| `thm:american-put-superhedging-price` The American put value is the superhedging price | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-superhedging-price%22%20in%3Abody) |
| `thm:asian-conditioning-bound` Conditional variance of the average-strike payoff difference | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-conditioning-bound%22%20in%3Abody) |
| `thm:barrier-lookback-closed-forms` Barrier and lookback closed forms | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abarrier-lookback-closed-forms%22%20in%3Abody) |
| `thm:bates-cf` Bates European call pricing | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abates-cf%22%20in%3Abody) |
| `thm:bracket-quadratic-variation` Bracket is the quadratic variation of an Itô integral | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abracket-quadratic-variation%22%20in%3Abody) |
| `thm:cev-call` CEV European call | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acev-call%22%20in%3Abody) |
| `thm:clark-ocone` L¹ martingale representation and Clark–Ocone | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aclark-ocone%22%20in%3Abody) |
| `thm:convex-order-minimal-sum` Convex-order minimal sums | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-order-minimal-sum%22%20in%3Abody) |
| `thm:delbaen-representation` Delbaen's representation of coherent risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelbaen-representation%22%20in%3Abody) |
| `thm:delbaen-schachermayer` Delbaen–Schachermayer: no free lunch with vanishing risk | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelbaen-schachermayer%22%20in%3Abody) |
| `thm:discrete-hedge-expected-shortfall` Expected shortfall of a discretely rebalanced delta hedge | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-hedge-expected-shortfall%22%20in%3Abody) |
| `thm:dupire-local-vol` Dupire local volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adupire-local-vol%22%20in%3Abody) |
| `thm:esscher-emm-levy` Esscher EMM for exponential-Lévy markets | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aesscher-emm-levy%22%20in%3Abody) |
| `thm:expected-signature-moment-problem` Expected signature of stopped Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-signature-moment-problem%22%20in%3Abody) |
| `thm:feynman-kac-variable-coefficient` Variable-coefficient Feynman–Kac | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afeynman-kac-variable-coefficient%22%20in%3Abody) |
| `thm:finite-difference-scheme` Finite-difference schemes for the Black–Scholes equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-difference-scheme%22%20in%3Abody) |
| `thm:futures-forward-convexity` Futures–forward convexity adjustment | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afutures-forward-convexity%22%20in%3Abody) |
| `thm:hjm-bond-dynamics` HJM bond-price dynamics | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-bond-dynamics%22%20in%3Abody) |
| `thm:hjm-drift-condition` HJM drift condition | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-drift-condition%22%20in%3Abody) |
| `thm:hjm-log-bond-dynamics` HJM log-bond dynamics | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-log-bond-dynamics%22%20in%3Abody) |
| `thm:hjm-musiela` HJM Musiela parametrization | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-musiela%22%20in%3Abody) |
| `thm:hjm-short-rate` HJM induces a short-rate model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-short-rate%22%20in%3Abody) |
| `thm:ito-integral-horizon-free` The Itô integral of a continuous integrand on every horizon at once | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-integral-horizon-free%22%20in%3Abody) |
| `thm:ito-levy-formula` Itô–Lévy change of variables | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-levy-formula%22%20in%3Abody) |
| `thm:jarrow-yildirim-index-sde` Jarrow–Yildirim level-index and forward-index dynamics on a common filtration | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajarrow-yildirim-index-sde%22%20in%3Abody) |
| `thm:kou-jump-diffusion` Kou double-exponential jump-diffusion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akou-jump-diffusion%22%20in%3Abody) |
| `thm:kusuoka` Kusuoka representation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akusuoka%22%20in%3Abody) |
| `thm:law-iterated-logarithm` Law of the iterated logarithm | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-iterated-logarithm%22%20in%3Abody) |
| `thm:log-optimal-numeraire` Log-optimal portfolio is the numéraire | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-optimal-numeraire%22%20in%3Abody) |
| `thm:longstaff-schwartz` Longstaff–Schwartz regression for American options | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alongstaff-schwartz%22%20in%3Abody) |
| `thm:martingale-representation-vector` Vector martingale representation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-representation-vector%22%20in%3Abody) |
| `thm:merton-pide` Merton PIDE | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-pide%22%20in%3Abody) |
| `thm:merton-portfolio-fraction` Merton myopic risky fraction | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-portfolio-fraction%22%20in%3Abody) |
| `thm:multidimensional-dividend-boundary` Optimal dividends of several insurers on the free boundary | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultidimensional-dividend-boundary%22%20in%3Abody) |
| `thm:raw-filtration-mimicking-martingale` Mimicking Markov martingales for the raw filtration | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Araw-filtration-mimicking-martingale%22%20in%3Abody) |
| `thm:reflected-sde-solution` Reflected SDEs: existence and uniqueness | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflected-sde-solution%22%20in%3Abody) |
| `thm:robust-american-irregular-duality` Robust American hedging with irregular payoffs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-american-irregular-duality%22%20in%3Abody) |
| `thm:robust-binomial-duality` Quasi-sure duality for the robust multi-period binomial model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-binomial-duality%22%20in%3Abody) |
| `thm:rough-heston-pathwise-uniqueness` Rough-Heston pathwise uniqueness | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-heston-pathwise-uniqueness%22%20in%3Abody) |
| `thm:sabr-hagan` SABR Hagan asymptotic implied vol | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-hagan%22%20in%3Abody) |
| `thm:sabr-right-tail-correction` SABR right tail: the k^{3/2} correction | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-right-tail-correction%22%20in%3Abody) |
| `thm:schrodinger-spx-vix` Schrödinger calibration of SPX/VIX | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aschrodinger-spx-vix%22%20in%3Abody) |
| `thm:semimartingale-integral` The stochastic integral against a semimartingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemimartingale-integral%22%20in%3Abody) |
| `thm:semistatic-ftap` Semistatic FTAP with entropy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemistatic-ftap%22%20in%3Abody) |
| `thm:shout-floor-value` The shout floor is the at-the-money put when r ≤ q | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashout-floor-value%22%20in%3Abody) |
| `thm:siegel-paradox` Siegel's paradox | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asiegel-paradox%22%20in%3Abody) |
| `thm:stefan-uniqueness` Stefan uniqueness with accumulating jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astefan-uniqueness%22%20in%3Abody) |
| `thm:stochastic-fubini-levy` Stochastic Fubini for Itô–Lévy integrals | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini-levy%22%20in%3Abody) |
| `thm:time-inconsistent-equilibrium` Relaxed equilibria under time inconsistency | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-inconsistent-equilibrium%22%20in%3Abody) |
| `thm:two-asset-option-formulas` Stulz and Heynen–Kat two-asset formulas | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atwo-asset-option-formulas%22%20in%3Abody) |
| `thm:uniform-convex-complete-mixability` Complete mixability of uniform laws on convex bodies | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniform-convex-complete-mixability%22%20in%3Abody) |
| `thm:variance-gamma-call` Variance-gamma European call | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-gamma-call%22%20in%3Abody) |
| `thm:weak-forward-flow-gaussian` A constant-coefficient weak forward flow is the initial law convolved with a Gaussian | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aweak-forward-flow-gaussian%22%20in%3Abody) |
| `thm:zakai-uniqueness-singular-control` Zakai uniqueness under singular control | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Azakai-uniqueness-singular-control%22%20in%3Abody) |
<!-- END GENERATED SPINE -->

## The spine, stage by stage

The graph above lists every node. This section follows the arc that starts at Brownian motion and
ends at pricing, and says for each stage what is proved, in which declarations, and what is not.
The exact statements, with their scope, are on the
[landmarks page](https://formal-applied-math.github.io/mathfinlib/landmarks.html) and in the
README's Limitations.

### Brownian motion and the Itô integral

The definition of Brownian motion, `IsPreBrownianReal`, comes from Mathlib, and the continuous
modification and the filtered versions come from the BrownianMotion package. The library proves
the quadratic variation of Brownian motion in L² (`tendsto_qv`) and the adapted Itô isometry for
simple integrands (`ito_isometry_discrete`). The isometry extends to a continuous linear isometry
`itoIntegralCLM` from the predictable L² processes on `[0,T]` to L²
([`ItoIntegralCLM.lean`](../MathFinLib/Probability/Brownian/Ito/ItoIntegralCLM.lean)). The stochastic
integral is Brownian only. An integral against a general continuous semimartingale is a frontier
node (`thm:semimartingale-integral`).

### Itô's formula

For `f(t,x)` with continuous `f`, `f_t`, `f_x` and `f_xx` and no growth condition,
`ito_formula_unrestricted` states that `f(t,B_t) − f(0,B_0) − ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds` is a
continuous local martingale for the augmented Brownian filtration. For an Itô process built from one
Brownian motion, with continuous adapted coefficients, the full change-of-variables formula holds
almost surely at every `t ≤ T` at once
(`ItoFormulaAdapted.ito_formula_adapted_unbounded_process`). Not proved: the formula for a
continuous semimartingale not built from `B`, and a quadratic-variation process for a general
continuous local martingale.

### Change of measure

For bounded predictable `θ`, `Btheta_isFilteredPreBrownian_predictable_of_bdd` shows that under the
measure with density `exp(−∫₀ᵀ θ dB − ½∫₀ᵀ θ² dt)` an adapted modification of
`B_t + ∫₀^{t∧T} θ_s ds` is a Brownian motion for the Brownian filtration. Lévy's characterization
(`LevyCharacterization.isFilteredPreBrownian_of_localMartingale`) is proved with the hypothesis that
`M² − t` is a local martingale. The static form for a Gaussian is the Esscher tilt
(`gaussianReal_withDensity_esscher`, in
[`GaussianGirsanov.lean`](../MathFinLib/Models/BlackScholes/GaussianGirsanov.lean)). Not proved:
unbounded `θ`, Novikov's condition (`thm:novikov-girsanov`) and the general form of Girsanov's
theorem, which are reduced cores in the corpus.

### Martingale representation and completeness

`exists_replicating_strategy` shows that every square-integrable `F^B_T`-measurable claim is its
mean plus a stochastic integral of a unique integrand, so it is replicated from initial wealth
`E[H]` by a unique strategy. On the binomial tree the hedge is identified node by node
(`binomial_martingale_representation`). Not proved: the identification of the Brownian hedge, which
needs the Clark–Ocone formula (`thm:clark-ocone`). In the Black–Scholes market the pricing measure
on `𝓕_T` is unique among those with a density square-integrable under the Girsanov measure
(`BlackScholes.trim_eq_of_isPricingMeasure_withDensity`); a pricing measure with an arbitrary
density is not covered.

### Pricing: the fundamental theorems, the Black–Scholes model, contracts

`ftap_discrete` is the first theorem of asset pricing in discrete time: no arbitrage if and only if
an equivalent martingale measure exists (`IsEMM`), on a finite space of full support, and for one
asset on any probability space (`OneAsset.noArbitrage_iff_exists_isEMM`). `ftap_two` gives the
second theorem for one risky asset on a finite space. In continuous time only the easy direction is
proved: an equivalent martingale measure precludes arbitrage by simple strategies
(`discountedGBM_isMartingale` is its Black–Scholes instance, via the Wald exponential). The
Dalang–Morton–Willinger theorem for several assets rests on a named conditional one-period
hypothesis, and the Delbaen–Schachermayer theorem is a frontier node.

In the Black–Scholes model, `bs_call_formula` gives the call price `S₀Φ(d₁) − Ke^{−rT}Φ(d₂)` and
`bs_pde_holds` the partial differential equation. The PDE is also derived from the heat equation for
the Gaussian kernel without differentiating the closed form
(`bsV_satisfies_bs_pde_via_feynmanKac`), and `bs_delta_hedge_replication` proves
`e^{−rt}C(t,S_t) = C(0,S₀) + ∫₀ᵗ Δ σ e^{−rs} S_s dB_s` on `[0,T']` for `T' < T`; the hedge is not
packaged as an admissible self-financing strategy. The binomial price converges to the Black–Scholes
price (`binomialPrice_call_tendsto_bs`).

Contracts are terms of a payoff language, priced in a model by `Contract.value`
([`Pricing/Value.lean`](../MathFinLib/Pricing/Value.lean)). In any model whose discounted price is a
martingale, `value_europeanCall_sub_put_of_martingale` is put–call parity. The models, risk
measures, term-structure and other limbs build on these objects; their results are in the graph and
catalogued in [`coverage.md`](coverage.md).

## The frontier

A frontier node is a result that is stated and not yet in Lean. It has a label (`thm:` or `def:`
followed by a kebab-case name), a one-sentence statement, the nodes it `uses`, and the `area` of the
library it belongs to. Its entry lives in [`blueprint_frontier.toml`](blueprint_frontier.toml); the
graph and table above show it, and the site's blueprint page prints its statement. The statement
says what proving the node would establish. It is not a claim that the result holds: a node
marked as an open problem is a question, and a node whose resolution has been reported but not
checked says so in its sentence.

A frontier node grows from the proved part of the map. Its `uses` reach a proved node through other
frontier nodes if need be, or its `ground` field names the Mathlib material it builds on. A `core`
field lists the corpus entries that already prove part of the node, which the program tree draws as
partly grown.

The node is tied to three other records.

- Issues. Every open issue that does mathematical work carries a body line `Blueprint: <label>`, and
  every frontier node is named by at least one open issue. The `issues` link in the table opens the
  search for the label. `python3 -m tools.verify.blueprint_issues check` holds both directions.
- A Lean statement. When the proposition can be written down in Lean before it can be proved, the
  entry's `lean` field names the declaration, stated and closed by `sorry`, in
  [`MathFinLibFrontier/`](../MathFinLibFrontier). That directory is the [frontier
  connector](glossary.md#frontier-connector) and is outside the library, so the library itself
  stays sorry-free.
- The research catalogue. The field's open problems are recorded with stable ids `MF-OP-NNN` in
  [`research-problems/`](research-problems/README.md), with their literature status and the
  frontier definitions they need. A frontier statement names its id when it has one.

To deliver a frontier node, prove it under `MathFinLib/`, tag the declaration in
[`MathFinLib/Blueprint.lean`](../MathFinLib/Blueprint.lean) with the same label, and delete the entry
from `blueprint_frontier.toml`. Regenerate this page with `python3 tools/blueprint_render.py`
(the graph is extracted by `lake exe blueprint_export MathFinLib.Blueprint > docs/blueprint_nodes.json`
inside the verify container). [`CONTRIBUTING.md`](../CONTRIBUTING.md) describes the checks a pull
request passes. To add a result the map does not have, add a frontier entry first, with an issue
that carries its label; a node folded into a larger one later is recorded in
`blueprint_retired.toml`.
