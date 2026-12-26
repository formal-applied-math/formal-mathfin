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
  arrivalCount["Counting process of waiting times"]:::proved
  attainableWealth["Attainable terminal wealth"]:::proved
  binomialDensity["Density of one change of coin"]:::proved
  bivariateNormal["The standard bivariate normal law"]:::proved
  blackScholesLaw["Black–Scholes terminal law"]:::proved
  bondConvexity["Convexity of a bond portfolio"]:::proved
  bondDuration["Duration of a bond portfolio"]:::proved
  boundedReplication["Bounded replication by trading limits"]:::proved
  brownianMotion["Brownian motion (Mathlib, upstream)"]:::upstream
  brownianNaturalFiltration["Natural Brownian filtration"]:::proved
  callTransform["Call prices of a law"]:::proved
  chainLadderPrediction["Chain-ladder prediction"]:::proved
  claytonCopula["The Clayton copula function"]:::proved
  coinFlipMeasure["The coin-flip path law"]:::proved
  completeMixability["Complete mixability"]:::proved
  compoundMass["Law of the aggregate claims"]:::proved
  conditionalLaws["Families of laws with conditional laws"]:::proved
  constantMeanInvariant["Invariant of a constant-mean pool"]:::proved
  constantRateFactor["Constant-rate factor"]:::proved
  continuousDoleansExponential["Continuous Doléans exponential"]:::proved
  contract["Contract"]:::proved
  contractValue["Value of a cashflow claim"]:::proved
  convexOrder["Convex order"]:::proved
  convexRiskMeasure["Convex risk measure"]:::proved
  copula["Copula"]:::proved
  copulaOfVector["The copula of a random vector"]:::proved
  costOfCapital["Conditional cost of capital"]:::proved
  coxDefaultTime["Default time of a hazard process"]:::proved
  crrRiskNeutralProbability["Risk-neutral probability of the binomial tree"]:::proved
  dcfDiscountDenominator["Discounting at deterministic rates"]:::proved
  emm["Equivalent martingale measure"]:::proved
  entropyProjection["The law of least relative entropy in a set"]:::proved
  equicorrelationMatrix["Equicorrelation matrix"]:::proved
  essSupLoss["The essential supremum as a risk measure"]:::proved
  expMomentIndex["The two exponential-moment indices of a law in a scale"]:::proved
  expectedUtility["Expected utility"]:::proved
  fatouProperty["The Fatou property of a risk measure"]:::proved
  finiteStationaryDistribution["Stationary distribution of a finite chain"]:::proved
  fxForward["The cost-of-carry forward"]:::proved
  gaussianExpectedShortfall["Gaussian expected shortfall"]:::proved
  gaussianValueAtRisk["Gaussian value at risk"]:::proved
  gbm["Geometric Brownian motion"]:::proved
  generalizedPareto["The generalized Pareto tail"]:::proved
  gev["The generalized extreme value distribution"]:::proved
  glostenMilgromPosterior["Belief after a buy order"]:::proved
  hazardSurvival["Survival curve of a hazard rate"]:::proved
  heatSolution["The heat-kernel solution"]:::proved
  hestonAffineIntercept["Heston affine intercept"]:::proved
  integralOperator["Integral of the locally bounded predictable processes"]:::proved
  interpolationKnots["Quotes at finitely many strikes"]:::proved
  jumpDiffusionLogReturn["Jump-diffusion log-return"]:::proved
  lambdaValueAtRisk["Lambda value at risk for a capacity"]:::proved
  latentMixture["Claims that are independent given a risk parameter"]:::proved
  lawInvariant["Law-invariant risk functional"]:::proved
  lendingExchangeRate["Exchange rate of a lending pool"]:::proved
  levelAnnuity["Level annuity"]:::proved
  localMartingale["Local martingale (BrownianMotion, upstream)"]:::upstream
  lundbergAdjustmentCoefficient["Lundberg adjustment coefficient"]:::proved
  malliavinDerivative["The Malliavin derivative"]:::proved
  marchenkoPasturLaw["The Marchenko–Pastur law"]:::proved
  market["Market"]:::proved
  marketBeta["Market beta"]:::proved
  markovMartingale["Markov martingales"]:::proved
  markovPathMeasure["The Markov path measure"]:::proved
  mertonSpot["The compensated spot after n jumps"]:::proved
  nflvr["No free lunch with vanishing risk"]:::proved
  noArbitrage["No arbitrage in discrete time"]:::proved
  onePeriodOptimalPortfolio["Optimal portfolio in one period"]:::proved
  optimalDividendProblem["The optimal dividend problem of several insurers"]:::proved
  optimalPlanBidAsk["Optimal consumption plan at bid and ask prices"]:::proved
  pathCovariation["The covariation of one path along grids"]:::proved
  payerSwap["Value of a payer swap"]:::proved
  poissonProcess["Poisson process"]:::proved
  poissonRandomMeasure["Poisson random measure"]:::proved
  portfolioVariance["Portfolio variance"]:::proved
  quantile["Quantile function"]:::proved
  quantoForward["The quanto forward"]:::proved
  randomSign["The law of a fair sign"]:::proved
  ratingBuckets["Rating bucket of a latent return"]:::proved
  rawSvi["Raw SVI total variance"]:::proved
  reflectedWalk["The reflected walk"]:::proved
  riskContribution["Risk contribution"]:::proved
  riskNeutralTransversality["Risk-neutral conditional transversality"]:::proved
  riskRepresentingDensities["The stress densities a risk measure admits"]:::proved
  robustBinomialModel["The robust binomial model"]:::proved
  robustSnellEnvelope["Snell envelope for a family of laws"]:::proved
  sabrBackbone["The SABR backbone"]:::proved
  sabrImpliedVol["The SABR implied volatility formula"]:::proved
  saccrEffectiveNotional["SA-CCR effective notional of an interest-rate hedging set"]:::proved
  semistaticStrategy["Two-date semistatic trading"]:::proved
  sharpeRatio["Sharpe ratio"]:::proved
  signedGraphBalance["Balanced signed graph"]:::proved
  simpleForwardRate["Simple forward rate"]:::proved
  singleIndexCovariance["Covariance of the single-index model"]:::proved
  snellEnvelope["Snell envelope"]:::proved
  splitLoss["The excess loss of a claim"]:::proved
  stableswapInvariant["The StableSwap invariant"]:::proved
  standardDeviationPrinciple["The standard-deviation premium principle"]:::proved
  standardNormalCdf["Standard normal distribution function Φ"]:::proved
  statePricePricing["Pricing by state prices"]:::proved
  stoppingRule["Bounded stopping rule"]:::proved
  studentT["The Student-t law"]:::proved
  superReplication["Super-replication on finitely many states"]:::proved
  survivalFunction["Survival function"]:::proved
  survivalProbability["Survival probability of a life aged x"]:::proved
  systemicRiskSet["Systemic risk as a set of capital vectors"]:::proved
  tailDependence["Tail dependence"]:::proved
  treynorRatio["Treynor ratio"]:::proved
  upperSemianalytic["Upper semianalytic functions"]:::proved
  utilityConjugate["Inada utility functions, their conjugates and asymptotic elasticity"]:::proved
  v3PositionValue["Value of a concentrated-liquidity position"]:::proved
  vasicekBondCoefficient["The Vasicek bond coefficient"]:::proved
  viscositySolution["Viscosity solutions of second-order equations"]:::proved
  weakForwardFlow["Weak solution of the forward equation"]:::proved
  affineBondPde["Affine bond prices solve the term-structure equation"]:::proved
  alexandrov["Alexandrov's theorem"]:::proved
  bernoulliMixture["Joint default in a Bernoulli mixture"]:::proved
  bipolarL0["The bipolar theorem for nonnegative random variables"]:::proved
  boundedSmoothingHasDensity["A finite measure with bounded smoothings has a square integrable density"]:::proved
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
  exponentialRuinBound["The exponential bound on ruin"]:::proved
  feynmanKacHeatEq["Feynman–Kac formula for the heat equation"]:::proved
  hoeffdingCovariance["Hoeffding's covariance identity"]:::proved
  isometryExtension["An isometry on a dense subspace extends to the closure"]:::proved
  kellyCriterion["The Kelly fraction is a critical point of the growth rate"]:::proved
  keyRenewalDensity["The key renewal theorem for a law with a density"]:::proved
  kktSufficiency["Karush–Kuhn–Tucker sufficiency for convex quadratic programs"]:::proved
  lindebergClt["Lindeberg's central limit theorem"]:::proved
  martingaleTransform["Martingale transform"]:::proved
  monteCarloConsistency["Consistency of the Monte Carlo sample mean"]:::proved
  movingFrameFiniteVariation["A moving frame removes a path of finite variation, jumps included"]:::proved
  nondominatedLinftyDuality["The duality l(L^∞) = E' and atomic laws"]:::proved
  optionalSectionRawFiltration["Optional section without the usual conditions"]:::proved
  osgoodLemma["Osgood's lemma"]:::proved
  predictableSection["The predictable section theorem"]:::proved
  productPathConditioning["Conditional expectation on an independent product path"]:::proved
  propagatorNoArbitrage["Transient-impact propagator: no price manipulation iff positive semidefinite"]:::proved
  separatedPotentialsClosed["Sums of separated potentials are closed under almost everywhere limits"]:::proved
  stiemke["Stiemke's lemma"]:::proved
  universallyMeasurableSection["Jankov–von Neumann: a universally measurable section"]:::proved
  utilityStatePriceDensity["Marginal utility is a state-price density"]:::proved
  zakaiSmoothingEstimate["The smoothing estimate for the Zakai equation"]:::proved
  allMartingaleLaws["The family of all martingale laws"]:::proved
  americanPrice["The American price of an exercise right"]:::proved
  americanPutValue["The American put value as a supremum over stopping rules"]:::proved
  brownianFamily["Independent Brownian family on a filtration"]:::proved
  bsCallPrice["Canonical Black–Scholes call price"]:::proved
  calibratedMartingaleMeasures["Calibration to a terminal price law"]:::proved
  coherentRiskMeasure["Coherent risk measure"]:::proved
  compensator["Predictable compensator"]:::proved
  covarianceRate["The covariance rate of the prices of a market"]:::proved
  densityProcess["The density process of a change of measure"]:::proved
  emeryTopology["Convergence in the semimartingale topology"]:::proved
  filteredBrownianMotion["Brownian motion of a filtration (BrownianMotion, upstream)"]:::upstream
  finiteGainPricing["Pricing probabilities for a finite gains subspace"]:::proved
  hestonTransform["The explicit Heston transform"]:::proved
  localTime["Local time of a continuous semimartingale"]:::proved
  matrixBracket["Local martingales with brackets of the rate $\sigma\sigma^\top$"]:::proved
  mertonDefaultProbability["Merton's default probability"]:::proved
  noncentralChiSquared["The noncentral chi-squared law"]:::proved
  pricingFunctional["The pricing functional"]:::proved
  pricingMeasure["Pricing measure"]:::proved
  proportionalCostMarket["Markets with proportional transaction costs and consistent price systems"]:::proved
  quadraticCovariation["Quadratic covariation"]:::proved
  realErf["The error function erf, erfc and erfinv"]:::proved
  revealed["The market of a value revealed at a random time"]:::proved
  sigmaMartingale["σ-martingales"]:::proved
  sviDurrlemanFunction["Durrleman's function of an SVI slice"]:::proved
  valueAtRisk["Value-at-risk"]:::proved
  wienerIntegral["Wiener integral"]:::proved
  abstractUtilityDuality["Utility duality between two polar sets of random variables"]:::proved
  americanPutNearExpiry["Near-expiry behaviour of the exercise boundary"]:::proved
  analyticSelection["Jankov–von Neumann: selection from an analytic set"]:::proved
  bermudanCallableSnell["Callable bonds and Bermudan swaptions by Snell envelope"]:::proved
  binomialBarrierReflection["Binomial barrier prices via reflection"]:::proved
  binomialGirsanov["Girsanov on the binomial tree"]:::proved
  binomialLawInRobustModel["The classical binomial law is a law of the robust model"]:::proved
  binomialRepresentation["Martingale representation in the binomial model"]:::proved
  blackLittermanScalarMixedEstimation["Gaussian conditioning and mixed estimation for a single view"]:::proved
  blackSwaption["Black's swaption formula"]:::proved
  bondImmunization["Duration and immunization"]:::proved
  breedenLitzenberger["Breeden–Litzenberger formula"]:::proved
  brownianCharacterisation["The textbook definition of Brownian motion"]:::proved
  brownianNowhereDifferentiable["Brownian paths are nowhere differentiable"]:::proved
  brownianSimpleMarkov["Brownian motion restarts at a fixed time"]:::proved
  bsPde["The Black–Scholes formula solves the Black–Scholes equation"]:::proved
  buhlmannCredibility["Bühlmann credibility"]:::proved
  capmEquilibrium["CAPM from market clearing"]:::proved
  capmFromSharpeStationarity["CAPM from stationary squared Sharpe in a two-asset market"]:::proved
  cdsParSpread["CDS value and par spread"]:::proved
  cirBondPde["The CIR bond price solves the CIR term-structure equation"]:::proved
  claytonIsCopula["The Clayton function is a copula"]:::proved
  cmlRiskFreeMix["A unique risky and risk-free blend at each Capital Market Line volatility"]:::proved
  coinFlipMarkov["The coin-flip law is a Markov chain's path law"]:::proved
  compensatedClaimsMartingale["Compensated claims martingale"]:::proved
  compensatedPoissonIntegral["Compensated-Poisson integral"]:::proved
  completeMarketScheduledExerciseHedge["Hedging scheduled exercise in a complete market"]:::proved
  completeMixConvexOrderMinimum["A complete mix is the convex-order minimum of the sum"]:::proved
  continuityFromAboveFails["On an atomless space the essential supremum is not continuous from above"]:::proved
  continuousFtap["An equivalent martingale measure excludes simple arbitrage in continuous time"]:::proved
  convexRiskRepresentation["Representation of convex risk measures"]:::proved
  coxDefaultConstruction["Default times with a random intensity"]:::proved
  cramerLundbergClaims["Cramér–Lundberg claims"]:::proved
  creditmetricsJointDefault["Joint default in the threshold model"]:::proved
  crrBsCallRate["An explicit inverse-step error bound for the CRR European call"]:::proved
  crrBsConvergence["Cox–Ross–Rubinstein convergence to Black–Scholes"]:::proved
  csiszarInequality["Csiszár's inequality for the law of least entropy"]:::proved
  dcfConstantCostCounterexample["Risk-neutral transversality in the constant-cost example"]:::proved
  dcfExitTransversality["Risk-neutral transversality without subjective transversality"]:::proved
  dcfFiniteContinuation["Conditional DCF through a finite cutoff"]:::proved
  dcfGainsEmm["Discounted gains and the one-period pricing equation"]:::proved
  dcfRecombiningCashFlow["Martingale cash flows on a recombining trinomial tree"]:::proved
  defaultableClaimValue["A claim subject to default is discounted at the short rate plus the intensity"]:::proved
  dividendBoundaryWaiting["Waiting on the free boundary of the dividend problem"]:::proved
  dividendValuePoisson["The dividend problem along a Poisson process"]:::proved
  dmwMultiAsset["Dalang–Morton–Willinger for several assets"]:::proved
  donskerInvariance["Donsker's invariance principle"]:::proved
  dynkinGameSaddle["A stopping game in discrete time has a saddle point"]:::proved
  entropicRiskCertaintyEquivalent["Entropic risk is the certainty equivalent of exponential utility"]:::proved
  equicorrelationPsd["Admissible equicorrelation"]:::proved
  expMomentAgree["When the two exponential-moment indices agree"]:::proved
  expectedUtilityAxioms["Expected utility satisfies independence and continuity"]:::proved
  expectedUtilityIntegral["Expected utility is the integral against the lottery"]:::proved
  extremeLocalMartingale["Extremality and density of trading gains"]:::proved
  finiteVariationLocalMartingale["A continuous local martingale of finite variation vanishes"]:::proved
  firstFtap["First fundamental theorem on a finite space (Harrison–Pliska)"]:::proved
  firstToDefaultSpread["First to default: the hazard curves of independent names add"]:::proved
  forwardMeasure["Forward measure"]:::proved
  frechetHoeffding["Fréchet–Hoeffding bounds"]:::proved
  futuresBasisConvergence["Contango, backwardation and basis convergence"]:::proved
  gaussianQuantile["Gaussian quantile function"]:::proved
  gpdDomainOfAttraction["Maxima of generalized Pareto losses"]:::proved
  hansenJagannathanBound["The Hansen–Jagannathan bound"]:::proved
  impliedVolExistence["Implied volatility for every arbitrage-free price"]:::proved
  intensityDefaultModel["Intensity model of default"]:::proved
  ishiiLemma["Ishii's lemma"]:::proved
  jumpDiffusionLaw["Compound-Poisson and jump-diffusion law"]:::proved
  jumpIntegralLocalMartingale["The integral against a local martingale with jumps is a local martingale"]:::proved
  kellyEvenMoneySigmoidPricing["The sigmoid Kelly stake makes the even-money bet fair"]:::proved
  kellyFixedFractionHorizon["The Kelly fraction maximizes log growth across iid repetitions"]:::proved
  keyRateDuration["Key-rate durations"]:::proved
  krepsYan["The Kreps–Yan theorem"]:::proved
  lambdaVarInfConvolution["Sharing a loss between two Lambda values at risk need not give a third"]:::proved
  largePoolLoss["Large homogeneous pool loss law"]:::proved
  lawInvariantGaussianPortfolio["Gaussian losses: a law-invariant, cash-additive, homogeneous risk measure is mean plus deviation"]:::proved
  lawInvariantHedgeRatio["One hedge ratio for every law-invariant risk measure"]:::proved
  lendingRateContinuousBound["Interest accrual in a lending pool"]:::proved
  levelAnnuityValue["A level annuity priced as a contract"]:::proved
  levyCharacterization["Lévy's characterization of Brownian motion"]:::proved
  lifeInsuranceEpv["Whole-life insurance and the life annuity-due: A = 1 − d ä"]:::proved
  localMartingaleIntegrator["Local martingales with jumps are integrators"]:::proved
  longstaffSchwartzPopulation["Population Longstaff-Schwartz convergence"]:::proved
  mackChainLadder["Mack's model: the chain-ladder predictions are a martingale"]:::proved
  marchenkoPasturMean["The mean of the Marchenko–Pastur law"]:::proved
  markovPathLaw["Ionescu–Tulcea theorem: the law of a Markov chain"]:::proved
  markowitzKktNecessity["Markowitz first-order conditions are necessary"]:::proved
  markowitzLagrangian["Markowitz mean–variance optimality"]:::proved
  marshallOlkin["Marshall–Olkin first-to-default"]:::proved
  martingaleConvergence["Convergence of L²-bounded martingales"]:::proved
  meanDeviationKktOptimality["A mean–variance KKT point minimizes the matching mean plus deviation risk"]:::proved
  mertonPortfolioFraction["The Merton fraction"]:::proved
  mertonRiskNeutralDrift["Risk-neutral drift of a jump-diffusion"]:::proved
  mertonSeries["Merton's series for a call"]:::proved
  onePeriodMarginalUtilityPricing["Marginal utility at the optimal wealth is a pricing density"]:::proved
  onePeriodUtilityMaximisation["An optimal portfolio exists exactly when there is no arbitrage"]:::proved
  panjerRecursion["Panjer recursion"]:::proved
  pathwiseItoFormula["Föllmer's Itô formula for one path"]:::proved
  payerSwapValue["A payer swap priced as a contract"]:::proved
  poissonInterarrivalIid["Poisson interarrivals are iid exponential"]:::proved
  poissonProcessWald["Wald's identity along a Poisson process"]:::proved
  poissonRandomMeasureCounts["The jumps with marks in disjoint sets are independent Poisson processes"]:::proved
  poissonRandomMeasureExists["Poisson random measures exist"]:::proved
  premiumIsPrice["The life annuity-due is a contract value"]:::proved
  purgedCvIndependence["Purged cross-validation: σ-algebra independence"]:::proved
  putCallParity["Put-call parity"]:::proved
  quantileConvergenceInDistribution["Quantiles under convergence in distribution"]:::proved
  quantileTransform["Quantile transform and probability integral transform"]:::proved
  quantoCall["The quanto call is Black on the quanto forward"]:::proved
  reflectionPrinciple["Reflection principle for Brownian motion"]:::proved
  riskParityFoc["The log-barrier first-order condition gives risk parity"]:::proved
  riskParityNAsset["N-asset risk parity exists and is unique"]:::proved
  robustBinomialDuality["Quasi-sure duality for the robust multi-period binomial model"]:::proved
  robustSnellOneLawDiscrete["One law and discrete time: the library's Snell envelope"]:::proved
  sabrAtmPrice["SABR call prices near the money"]:::proved
  saccrEffectiveNotionalVariance["The effective notional is a standard deviation"]:::proved
  sdfCapmHansenJagannathan["CAPM from a discount factor affine in the market return"]:::proved
  secondOrderImmunization["Second-order immunization"]:::proved
  shadowPriceFinite["Shadow prices exist on a finite probability space"]:::proved
  signedGraphConditioningBalance["Equal conditioning of a signed network does not force balance"]:::proved
  singleIndexNetworkBalanced["The correlation network of a one-factor market is balanced"]:::proved
  singleIndexVarianceByBeta["Single-index variance decomposition by portfolio beta"]:::proved
  snellDoobDecomposition["Doob decomposition of the Snell envelope"]:::proved
  snellEnvelope["Snell's theorem: the envelope is the value of optimal stopping"]:::proved
  splitLossCorrelation["The primary loss of one claim and the excess loss of another"]:::proved
  ssviSliceIsRawSvi["An SSVI slice is a raw SVI slice"]:::proved
  stableswapInvariant["StableSwap between constant product and constant sum"]:::proved
  staticParity["Static parity"]:::proved
  stochasticFubiniIntegrator["Stochastic Fubini for a general integrator"]:::proved
  strassenMartingaleKernel["Strassen's theorem: convex order is a martingale kernel"]:::proved
  superhedgingPriceLowerBound["The superhedging price dominates every martingale price"]:::proved
  survivalModel["Survival model and life tables"]:::proved
  sviPositiveVariance["Positivity of the raw SVI total variance"]:::proved
  systemicVarEsLevelSets["The sets of systemic value at risk and expected shortfall have no convex level sets"]:::proved
  thieleReserve["Thiele's differential equation"]:::proved
  trancheLegPrice["A CDO tranche leg is a contract"]:::proved
  treynorSharpe["Treynor and Sharpe ratios"]:::proved
  twoAssetRiskParity["Risk parity for two assets"]:::proved
  twoFund["The two-fund theorem"]:::proved
  uncorrelatedNotIndependent["Uncorrelated normal variables may be dependent"]:::proved
  uncorrelatedPortfolioDiversification["Diversification of uncorrelated returns"]:::proved
  unilateralCva["Credit valuation adjustment"]:::proved
  uniswapV3CoveredCall["A concentrated-liquidity position is dominated by a covered call"]:::proved
  varianceOptimalHedging["Variance-optimal hedging in a finite-state market"]:::proved
  varianceVarRiskParity["Variance risk parity and centered component value at risk"]:::proved
  vasicekBondPde["The Vasicek bond price solves the term-structure equation"]:::proved
  willowTreeBrownianCovariance["The willow tree reproduces Brownian covariance"]:::proved
  dcfFundamentalDeflatedValue["Fundamental deflated cashflow value"]:::proved
  exDividendPrice["Ex-dividend price of a dated claim"]:::proved
  expectedShortfall["Expected shortfall"]:::proved
  fullHorizonItoIntegral["Itô integral on the half-line"]:::proved
  gaussianFactorCopula["One-factor Gaussian copula"]:::proved
  hedgedEntropicRisk["Entropic risk after trading"]:::proved
  jumpDiffusionDrivers["The drivers of a jump-diffusion"]:::proved
  marketUpperPrice["The upper market price"]:::proved
  simpleItoIntegral["Itô integral of a simple process"]:::proved
  stochasticExponential["Stochastic exponential of a process with jumps"]:::proved
  stockPriceModel["Stock-price model"]:::proved
  aaveHealthFactorBound["Aave multi-asset health factor: a liquidation bound"]:::proved
  aaveLiquidationKmv["Liquidation of a lending position is Merton default"]:::proved
  almgrenChrissContinuous["The Almgren–Chriss schedule is the mean–variance optimal liquidation"]:::proved
  aptPricing["APT exact-factor pricing"]:::proved
  asianPriceBounds["Arithmetic average-strike call under Black–Scholes"]:::proved
  attainableClaim["Attainability of a claim in a finite-state market"]:::proved
  bachelierCall["Bachelier call price formula"]:::proved
  balancerInvariant["Balancer constant-mean AMM"]:::proved
  bermudanApproximation["Bermudan approximation of the American put value"]:::proved
  binomialAmericanMarket["The binomial American price is the market's American price"]:::proved
  binomialKnockInMarket["The binomial market prices the knock-in by reflection"]:::proved
  black76Caplet["Black's caplet formula, given a lognormal forward rate"]:::proved
  boundedLawCompleteMixability["Complete mixability of bounded absolutely continuous laws"]:::proved
  boundedSemistaticFtap["Bounded Fatou FTAP with a quoted terminal law"]:::proved
  brownianDoobMaximal["Doob's maximal inequality for Brownian motion"]:::proved
  bsGreeks["The Black–Scholes Greeks"]:::proved
  burkholderStochasticIntegral["Burkholder's weak-type inequality for stochastic integrals"]:::proved
  carrLeeMoment["Lee's moment formula for implied variance at large strikes"]:::proved
  cmsConvexityAdjustment["CMS convexity adjustment in the linear terminal swap-rate model"]:::proved
  coherentRiskRepresentation["Robust representation of coherent risk measures on a finite space"]:::proved
  conditionalExpectationPricingMeasure["Efficient prices are martingales"]:::proved
  continuousMartingaleBracket["The bracket of a continuous local martingale"]:::proved
  continuousNflvr["First fundamental theorem for continuous paths and admissible limits"]:::proved
  convertibleBondGame["A callable convertible bond is a game between holder and issuer"]:::proved
  cramerRuinAsymptotics["The exact exponential decay of the ruin probability (Cramér)"]:::proved
  creditPortfolioIsMerton["The one-factor credit portfolio is Merton's"]:::proved
  crrMarketCallLimit["The CRR market call price converges to the Black–Scholes price"]:::proved
  crrPathLimit["The path of the binomial tree converges to geometric Brownian motion"]:::proved
  cvaIsPrice["CVA is the price of the default loss"]:::proved
  dcfDeflatedTransversality["Fixed-measure DCF uniqueness under transversality"]:::proved
  dcfFtap["Finite-horizon FTAP for discounted cash flow"]:::proved
  dcfFtapContinuation["Discounted cash-flow valuation under a gains martingale measure"]:::proved
  dcfFtapIntegrable["Finite-horizon DCF under integrable cash flows"]:::proved
  dcfRiskFreeDebtInterest["Interest on default-free refinanced debt"]:::proved
  dcfTransversalityUniformIntegrability["Uniform integrability and subjective conditional transversality"]:::proved
  dcfValuation["Finite-horizon discounted cash-flow valuation"]:::proved
  delbaenRepresentation["Delbaen's representation of coherent risk measures"]:::proved
  discreteOptionalDecomposition["Optional decomposition in discrete time on any probability space"]:::proved
  discreteSuperhedgingDuality["Superhedging duality in discrete time on any probability space"]:::proved
  dmwFtap["Dalang–Morton–Willinger FTAP on a market trading grid"]:::proved
  entropicGibbsGap["Relative entropy gap in the Gibbs bound"]:::proved
  entropyProjection["Existence and uniqueness of the law of least entropy"]:::proved
  esscherEmmLevy["The Esscher measure of a jump-diffusion process"]:::proved
  esscherPremiumIsPrice["The Esscher premium is a price"]:::proved
  expectedUtilityRiskAversion["Arrow–Pratt risk aversion gives the Gaussian CARA risk premium"]:::proved
  finiteChainVisitConvergence["Convergence of finite-chain visit probabilities"]:::proved
  finiteLogOptimalWealth["A finite gains market admits a unique positive log-optimal wealth"]:::proved
  finiteQuotedFtap["Finite-state FTAP with static quotes"]:::proved
  finiteUtilityMarginalPricing["Optimal utility in a finite gains market is equivalent to marginal-utility pricing"]:::proved
  fourierCallPrice["Call price from the transform of the terminal price (Carr–Madan)"]:::proved
  gaussianPortfolioVar["Value-at-risk of a Gaussian portfolio"]:::proved
  gaussianVarSubadditive["When Gaussian value at risk is subadditive"]:::proved
  generalAttainableClaim["Attainability of a claim on a general state space"]:::proved
  generalSemimartingaleIntegral["The stochastic integral against a semimartingale with jumps"]:::proved
  glivenkoCantelli["Glivenko–Cantelli theorem"]:::proved
  gordonGrowthTransversality["Gordon–Shapiro valuation and transversality"]:::proved
  gpdMeanExcess["The mean excess of a generalized Pareto loss is linear"]:::proved
  gridReplication["Replication of terminal claims at the market price on a complete grid"]:::proved
  hestonPde["The explicit Heston transform solves the pricing equation"]:::proved
  hjbViscosityComparison["Comparison of viscosity solutions of a Hamilton–Jacobi–Bellman equation"]:::proved
  holdingGainsJumps["Gains of predictable holdings when prices jump"]:::proved
  immunizationMarketPrice["Immunization for market prices"]:::proved
  impliedVolLargeStrike["Gulisashvili's formula: implied volatility at large strikes and the tail index"]:::proved
  impliedVolNewton["Bracketed iteration with a Newton proposal: enclosure and bisection rate"]:::proved
  interestRateParity["Covered interest-rate parity"]:::proved
  jumpCompensator["The compensator of a jump integral"]:::proved
  jumpDiffusionIncompleteness["Incompleteness of jump-diffusion markets"]:::proved
  jumpDiffusionPrice["Jump-diffusion prices under the Esscher pricing measure"]:::proved
  keyRateGridInterpolation["Interpolation between key-rate tenors"]:::proved
  kyleEquilibrium["Kyle single-period equilibrium"]:::proved
  lambdaVarConstantLevel["Lambda value at risk with a constant level is value at risk"]:::proved
  lawIteratedLogarithm["Law of the iterated logarithm"]:::proved
  levyCharacterizationFamily["Lévy's characterization for a family"]:::proved
  lmmForwardMartingale["LIBOR market model forward martingale"]:::proved
  localMartingaleIffZeroDrift["A drift plus a local martingale is a local martingale iff the drift vanishes"]:::proved
  logUtilityAcceptance["Acceptance sets from expected utility"]:::proved
  lpPositionPrice["An AMM liquidity position is a contract"]:::proved
  marginalUtilityIsSdf["Marginal utility is the stochastic discount factor of a complete market"]:::proved
  margrabe["Margrabe's exchange option formula"]:::proved
  marketCallPriceNormalized["A pricing measure gives a normalised call price function"]:::proved
  marketCallSurface["Breeden–Litzenberger for a market's call prices"]:::proved
  marketCarrMadan["Carr–Madan replication in a market"]:::proved
  marketFtap["Grid FTAP for a finite reference measure"]:::proved
  marketHansenJagannathan["The Hansen–Jagannathan bound for a market with a pricing measure"]:::proved
  marketPriceProcess["A common continuous version of the deflated contract price"]:::proved
  marketSdfCapm["The security market line for a market with a pricing measure"]:::proved
  marketStaticCalibration["Simultaneous calibration of cashflow prices"]:::proved
  martingaleTransportDuality["Duality of martingale optimal transport"]:::proved
  mertonStructuralDefault["Merton's structural model of default"]:::proved
  modelFreeVariance["Model-free implied variance as a $1/K^2$ strip of options"]:::proved
  monteCarloPricing["Monte Carlo pricing of a measurable European payoff"]:::proved
  numeraireInvariance["Numéraire invariance of the pricing measure"]:::proved
  oneFactorCopulaDefault["One-factor Gaussian copula default"]:::proved
  panjerMean["The mean of Panjer's law is Wald's mean"]:::proved
  poissonProcessFromWaitingTimes["Independent exponential waiting times give a Poisson process"]:::proved
  productRuleJumps["The product rule for processes with jumps"]:::proved
  quadraticCovariation["Quadratic covariation as the limit of products of increments"]:::proved
  quadraticVariation["Quadratic variation of Brownian motion"]:::proved
  rawFiltrationMimickingMartingale["Kellerer's theorem on ℝᵈ for the raw filtration"]:::proved
  revealedMarket["The pricing measures of the revealed market"]:::proved
  riskMeasureFamilies["Entropic, distortion and expectile risk measures"]:::proved
  robustDynamicProgrammingStep["One step of a dynamic programme over an analytic set of laws"]:::proved
  ruinBoundEntropic["Ruin bound at nonpositive entropic risk"]:::proved
  ruinGeometricSum["The largest loss is a geometric sum (Pollaczek–Khinchine)"]:::proved
  secondFtap["Second fundamental theorem on a finite space"]:::proved
  secondFtapConverse["The second fundamental theorem on a general probability space"]:::proved
  semistaticNoArbitrage["Calibration and the absence of semistatic arbitrage"]:::proved
  sklar["Sklar's theorem"]:::proved
  sklarGeneral["Sklar's theorem for arbitrary margins"]:::proved
  staticReplication["Static replication of a piecewise-linear payoff"]:::proved
  strongMarkov["Strong Markov property of Brownian motion"]:::proved
  sviDurrlemanCallConvexity["Durrleman's condition is the convexity of the call in strike"]:::proved
  sviPolynomialSignCertificate["Polynomial-sign certificate for butterfly-free raw SVI"]:::proved
  tangentPortfolioEfficient["Tangent portfolio"]:::proved
  varDualBound["The dual bound for value at risk under dependence uncertainty"]:::proved
  varNotSubadditive["Value-at-risk is not subadditive"]:::proved
  vasicekMarket["The Vasicek bond market"]:::proved
  vasicekPriceSolvesPde["The Vasicek market price solves the Vasicek PDE"]:::proved
  vasicekShortRateLaw["The Vasicek short rate is Gaussian"]:::proved
  vonNeumannMorgenstern["von Neumann–Morgenstern representation theorem"]:::proved
  zeroCouponBondPrice["The zero-coupon bond price is a price"]:::proved
  hjmModel["Heath–Jarrow–Morton model"]:::proved
  itoIntegralClm["Itô integral and Itô isometry"]:::proved
  netExDividendValue["Ex-dividend mark of a finite netting set"]:::proved
  spxVixPotentials["Joint SPX/VIX calibration and its Schrödinger potentials"]:::proved
  stochasticIntegralGeneral["The vector stochastic integral of integrands that are not locally bounded"]:::proved
  americanPutOptimalExercise["Optimal exercise of the American put"]:::proved
  americanPutPremium["American put early-exercise premium"]:::proved
  binomialAmericanHedge["The binomial exercise value is the least hedging capital"]:::proved
  boundedSemistaticSuperhedging["Calibrated valuation and Fatou coverage"]:::proved
  burkholderDavisGundy["The Burkholder–Davis–Gundy inequalities for continuous local martingales"]:::proved
  callTimeValueLocalTime["The time value of a call is half the mean local time at the strike"]:::proved
  cashflowDeflatedGains["Deflated gains of a dated claim"]:::proved
  cashflowExDividendNumeraire["Change of numéraire for an ex-dividend schedule"]:::proved
  cashflowPriceAtDecomposition["Conditional price of the whole cashflow claim"]:::proved
  coherentRiskContributions["Risk contributions are unique at almost every portfolio"]:::proved
  compensatedPoissonStochasticIntegral["The compensated-Poisson integral is the stochastic integral"]:::proved
  continuousGridCompleteness["When a finite grid in a continuous market is complete"]:::proved
  continuousPriceInterval["Open price interval for a nonreplicable bounded claim"]:::proved
  continuousSecondFtap["The second fundamental theorem on a chosen information set"]:::proved
  continuousSuperhedging["Least cost of a superhedge for a bounded claim"]:::proved
  dcfFundamentalLimit["The conditional cashflow sums converge to fundamental value"]:::proved
  dcfMarketPriceAt["DCF and the conditional market pricing functional"]:::proved
  dcfMilesEzzell["The Miles–Ezzell WACC adjustment"]:::proved
  discreteExponentialHedgeDuality["Exponential hedge duality at an attained discrete optimum"]:::proved
  dynamicSuperhedging["Dynamic superhedging on a finite state space"]:::proved
  embeddedRuinBound["Lundberg's inequality for the embedded walk"]:::proved
  emeryComplete["The integrators are complete in the semimartingale topology"]:::proved
  empiricalCdfStrongLaw["Strong law for the empirical distribution function"]:::proved
  entropicLeastPenalty["The least penalty of the entropic risk measure"]:::proved
  entropyMomentConstraints["Least entropy under countably many moment constraints"]:::proved
  esConvexOrder["Expected shortfall respects convex order"]:::proved
  eulerAllocation["Euler allocation of Gaussian value at risk"]:::proved
  expectedShortfallCoherent["Expected shortfall is a law-invariant coherent risk measure"]:::proved
  expectedShortfallDensities["The stress densities of expected shortfall are those bounded by $1/(1-\alpha)$"]:::proved
  expectedShortfallDual["Dual representation of expected shortfall"]:::proved
  expectedShortfallMeanEquality["Expected shortfall equals the mean only for a constant loss"]:::proved
  expectedShortfallNotElicitable["Expected shortfall is not elicitable"]:::proved
  expectileMeanShortfall["Upper expectiles lie between the mean and expected shortfall"]:::proved
  exponentialIndifferenceEquation["Cash equalizing exponential utility with and without a liability"]:::proved
  finiteDynamicLogOptimalFtap["Absence of arbitrage is equivalent to unique finite dynamic log-optimal wealth"]:::proved
  finiteOptionalDecomposition["Optional decomposition on a finite state space"]:::proved
  finiteSemistaticEntropyFtap["Finite-state semistatic FTAP with a quoted terminal law"]:::proved
  finiteUtilityAffineDuality["Statewise affine dual bounds attain the finite utility optimum"]:::proved
  firstPassageIncrement["First-passage increments of Brownian motion"]:::proved
  forwardMeasureMarket["The forward measure prices the market in bond units"]:::proved
  gaussianPortfolioVarGradient["The gradient of Gaussian portfolio value at risk"]:::proved
  gaussianTailIndependence["The Gaussian copula has no tail dependence"]:::proved
  glostenMilgromQuote["Glosten–Milgrom bid and ask quotes"]:::proved
  hedgedCoherentRiskDuality["Coherent risk after hedging is a supremum over pricing scenarios"]:::proved
  hedgedPositionRisk["Risk of a hedged position"]:::proved
  hoeffdingCovarianceCopula["The covariance as an integral of the copula"]:::proved
  hullWhiteBondOption["Hull–White bond options and caplets"]:::proved
  impermanentLoss["Impermanent loss"]:::proved
  integrableSuperhedging["Finite superhedging cost for claims bounded below"]:::proved
  itoFormulaJumps["Itô's formula for processes with jumps"]:::proved
  itoIntegralMartingale["General-integrand Itô process is a martingale"]:::proved
  jointCvaGrid["Default-loss valuation on exact default dates"]:::proved
  jumpDiffusionFourierPrice["The jump-diffusion series and the Fourier price agree"]:::proved
  keyRateMarketPrice["Key-rate durations for market prices"]:::proved
  kyleEquilibriumUnique["Uniqueness of the Kyle equilibrium"]:::proved
  kylePermanentImpactNoManipulation["Kyle's equilibrium slope, as a constant propagator, admits no price manipulation"]:::proved
  localMartingaleIntegral["The stochastic integral against a continuous local martingale"]:::proved
  logOptimalNumeraireOnePeriod["A stationary log portfolio is the numéraire portfolio, one period"]:::proved
  lowerBoundedPriceInterval["Price intervals for claims bounded below"]:::proved
  margrabeNumeraire["Margrabe's formula under the $S^2$-numéraire measure"]:::proved
  marketContinuousFtap["Pricing measures for a continuous market"]:::proved
  marketOfLaw["Integrable laws on the nonnegative reals with unbounded support are terminal laws"]:::proved
  marketUpperPriceCoherent["The upper market price is a coherent risk measure"]:::proved
  martingaleTransportStability["Stability of martingale optimal transport on the line"]:::proved
  noArbitrageJumps["A local pricing law excludes arbitrage when prices jump"]:::proved
  oneDateMarket["The one-date market and its pricing measures"]:::proved
  oneLawReplication["Testing exact admissible replication at a single price"]:::proved
  perronFrobeniusMarkov["Ergodicity of a finite irreducible Markov chain"]:::proved
  poissonRuin["Lundberg's inequality from Poisson arrivals"]:::proved
  potentialsOptimalExponentialHedge["Schrödinger potentials are the optimal portfolio for exponential utility"]:::proved
  quantileElicitability["Elicitability of the quantile"]:::proved
  robustSnellAggregation["Aggregation of Snell envelopes over a nondominated family"]:::proved
  rockafellarUryasev["Rockafellar–Uryasev formula"]:::proved
  schwartzCommodityFutures["Schwartz commodity futures price"]:::proved
  spectralStepCoherence["Coherence of finite mixtures of expected-shortfall spectra"]:::proved
  studentTExpectedShortfall["Expected shortfall of a Student-t loss"]:::proved
  studentTTailDependence["The Student-t copula has tail dependence"]:::proved
  superhedgingDuality["Superhedging duality, one period and finitely many states"]:::proved
  sviSigmaZeroCertificate["Convexity of the SVI call including the zero-scale slice"]:::proved
  unattainablePriceInterval["Open price interval of an unattainable claim"]:::proved
  valuationEquivalence["Termwise equivalence of subjective and risk-neutral valuation"]:::proved
  weakTransportDuality["Existence and duality for weak optimal transport"]:::proved
  worstCaseVarCompleteMixability["The worst-case value at risk of a sum with completely mixable tails"]:::proved
  localItoPathwiseSquareIntegrable["Predictable Brownian integral by energy localization"]:::proved
  spxVixCalibratingWeights["A test on the smiles of SPX and VIX"]:::proved
  adaptedWassersteinHedging["The adapted Wasserstein distance and the stability of hedging"]:::proved
  admissibleReplication["The value process of an integrable contract bounded below"]:::proved
  americanPutDominatesEuropean["The American put value dominates the Black–Scholes European price"]:::proved
  anselStricker["Admissible gains are supermartingales (Ansel–Stricker)"]:::proved
  bracketCompensator["Bracket of the Itô integral"]:::proved
  brownianUnhedgeableClaim["One bounded claim witnesses both failures"]:::proved
  calibrationIntegrablePotentials["Integrable potentials for three marginals and a conditional mean"]:::proved
  cashflowCutoffRecursion["Cutoff valuation of a dated claim"]:::proved
  comonotoneWorstCase["The comonotone coupling is the worst case for expected shortfall"]:::proved
  contractExposureScenarioVersion["Scenario exposure is invariant across conditional pricing versions"]:::proved
  dcfFundamentalContinuation["The residual is the limit of expected continuation"]:::proved
  dcfFundamentalRecursion["Fundamental value satisfies the deflated pricing recursion"]:::proved
  dcfScheduleExDividend["A DCF schedule with continuation as a market claim"]:::proved
  deltaHedgeJumps["The gain of a delta-hedged option when the price jumps"]:::proved
  dynamicMarketGridSuperhedging["Dynamic superhedging in the sampled market"]:::proved
  dynamicSuperhedgeAttainment["Attainment of the dynamic hedging cost"]:::proved
  esContinuityFromBelow["Expected shortfall is continuous along increasing losses"]:::proved
  expectedShortfallPerfectHedge["A perfect hedge uniquely minimizes expected shortfall"]:::proved
  exponentialHedgeAttained["Finitely many hedging instruments: the optimal exponential hedge exists"]:::proved
  extremeLawUniqueness["One extreme local martingale law implies uniqueness"]:::proved
  finiteCompleteSuperhedging["Superhedging at the unique price in a finite complete market"]:::proved
  finiteDynamicLogNumeraire["The dynamic log optimum is a numéraire under the physical law"]:::proved
  finiteSemistaticSuperhedging["Least finite semistatic hedge capital"]:::proved
  fisslerZiegel["A strictly consistent score for value at risk and expected shortfall"]:::proved
  fundedHedgeGrid["The funded hedge on a complete grid"]:::proved
  gaussianExpectedShortfall["Expected shortfall of a Gaussian loss"]:::proved
  girsanovBrownianCharacterisation["Girsanov's theorem"]:::proved
  girsanovContinuousEmm["Girsanov EMM from the Itô tower"]:::proved
  hedgedExpectedShortfall["Hedged expected shortfall is a good-deal price"]:::proved
  hjmAffineModels["HJM with exponential volatility gives the Hull–White bond"]:::proved
  hoLeeHjm["The Ho–Lee model in HJM form"]:::proved
  insuredMarket["The insured market and its Esscher pricing measure"]:::proved
  integralGainsNoArbitrage["No arbitrage for predictable integral gains"]:::proved
  itoFormulaContinuousSemimartingales["Itô's formula for continuous semimartingales"]:::proved
  itoFormulaFamilyRandomStart["Itô's formula from a random start on a Brownian family"]:::proved
  jamshidianSwaption["Jamshidian: a Hull--White swaption is a portfolio of bond puts"]:::proved
  jumpDiffusionMarket["The jump-diffusion market at one date"]:::proved
  kellyIsLogOptimal["The Kelly wealth is the numéraire portfolio of the betting market"]:::proved
  kellyPositionPricingProbability["The physical and pricing probabilities determine the Kelly position"]:::proved
  kyleSequential["Kyle's sequential auctions"]:::proved
  largePortfolioLimit["Vasicek's large-portfolio limit"]:::proved
  lundbergRuinBound["Lundberg ruin bound"]:::proved
  malliavinItoDuality["Duality of the Malliavin derivative and the Itô integral"]:::proved
  marketContinuousSecondFtap["Completeness and the pricing law at maturity"]:::proved
  marketGridSuperhedging["Superhedging duality on a one-period market grid"]:::proved
  nettedFirstToDefaultCloseout["First-to-default CVA and DVA from a cashflow book"]:::proved
  nettingExposure["Netting does not raise expected exposure"]:::proved
  physicalMeasurePricing["Black–Scholes pricing under the physical measure"]:::proved
  piterbargCounterexample["A law and a continuous scale for which formula (55) fails"]:::proved
  piterbargCriterion["Piterbarg's formula in Gulisashvili's class: exactly the scales with no sharp rises"]:::proved
  reflectedOuHalfNormal["Reflected Ornstein–Uhlenbeck law at a fixed time"]:::proved
  robustAmericanPrice["The American prices over a nondominated family"]:::proved
  semimartingaleIntegral["The stochastic integral against a continuous semimartingale"]:::proved
  semimartingaleSmoothImage["Smooth functions of semimartingales are semimartingales"]:::proved
  smileNoArbitrage["Roper's converse: every normalised call price function is a market's"]:::proved
  spxVixPotentialsCharacterisation["When joint SPX/VIX calibration has Schrödinger potentials"]:::proved
  stochasticExponentialEquation["The stochastic exponential solves dZ = Z₋ dX, and nothing else does"]:::proved
  stochasticFubini["Stochastic Fubini theorem for the Itô integral"]:::proved
  stochasticFubiniProcess["Stochastic Fubini for the integral process"]:::proved
  sviTailCondition["The tail condition for raw SVI and butterfly-free slices"]:::proved
  trinomialMomentMatching["Trinomial lattice step as a pricing measure"]:::proved
  vasicekIntegratedRate["The integral of the Gaussian short rate"]:::proved
  vectorIntegralClosed["The integrals against a vector of semimartingales are closed (Mémin, Jacod)"]:::proved
  weakTransportMonotonicity["Optimal plans of weak transport are monotone, and the converse"]:::proved
  wealthProcessesEmery["Wealth processes with a maximal limit converge in the semimartingale topology"]:::proved
  wrongWayGridCva["Wrong-way risk correction on a default grid"]:::proved
  itoDifferential["Itô process: $dX = a\,dt + \sum_j \sigma_j\,dB^j$"]:::proved
  sabrModel["The SABR model absorbed at zero"]:::proved
  sdePathwiseUniqueness["Pathwise uniqueness"]:::proved
  sdeWeakSolution["Weak solutions of a stochastic differential equation"]:::proved
  stochasticVolterraEquation["Stochastic Volterra equations"]:::proved
  zakaiEquationSingularControl["Solutions of the Zakai equation with a singular control"]:::proved
  adaptedWassersteinSemimartingale["The adapted Wasserstein distance between continuous semimartingales"]:::proved
  barrierImagePayoff["The image formula for a knocked-out payoff"]:::proved
  bichtelerDellacherie["Bichteler–Dellacherie: integrators are semimartingales"]:::proved
  blackScholesMarket["Black–Scholes is a market"]:::proved
  bracketQuadraticVariation["The bracket is the quadratic variation of an Itô integral"]:::proved
  bracketsIffItoIntegrals["Brackets $\int\sigma\sigma^\top ds$ and Itô integrals of $\sigma$"]:::proved
  brenierStrassen["The Brenier–Strassen theorem"]:::proved
  bsCall["The Black–Scholes price of a call in the Black–Scholes market"]:::proved
  cashflowStoppingCutoffRecursion["Dated cashflow valuation through a stopping time"]:::proved
  cdsSpreadExposureCorrection["One-period CDS spread and the dependence correction"]:::proved
  compensator["Existence of the predictable compensator"]:::proved
  counterpartyCollateralMonotone["Collateral raises the signed counterparty adjustment"]:::proved
  dcfAdjustedContinuation["Value as a price-dividend ratio plus the discounted continuation"]:::proved
  dcfFundamentalResidual["The residual of a deflated firm value is a nonnegative martingale"]:::proved
  dcfFundamentalTransversality["Transversality selects the fundamental value"]:::proved
  dcfHedgeAccount["The DCF value is what the hedge account holds"]:::proved
  delbaenSchachermayer["Delbaen–Schachermayer: no free lunch with vanishing risk"]:::proved
  doobRepresentation["Doob's representation of continuous local martingales"]:::proved
  equicorrelatedGaussianEsMinimum["Equal weights minimize expected shortfall under equicorrelation"]:::proved
  exponentialIndifferenceLowAversion["The common indifference price at vanishing risk aversion"]:::proved
  exponentialIndifferenceSuperhedgingLimit["The seller's high-risk-aversion limit is superhedging"]:::proved
  finiteExponentialWealth["Unique optimal terminal wealth for exponential utility"]:::proved
  finiteSemistaticExponentialDuality["Finite semistatic exponential hedge duality"]:::proved
  forwardStartCall["The forward-start call in the Black–Scholes market"]:::proved
  fundedHedgeCashflows["The funded hedge is the cashflow process"]:::proved
  integrabilityContinuousSemimartingale["Integrability against a continuous semimartingale"]:::proved
  irbValueAtRisk["The large-portfolio value at risk (Vasicek–Gordy)"]:::proved
  itoFormulaFamilyLocalEnergy["Itô's formula for continuous unbounded coefficients on a Brownian family"]:::proved
  itoIntegralIsSemimartingaleIntegral["The Itô integral is the integral against a semimartingale"]:::proved
  itoLevyFormula["Itô–Lévy formula for jumps of finite variation"]:::proved
  itoProcessByPartsFiniteVariation["Integration by parts for an Itô process and a path of finite variation"]:::proved
  jumpDiffusionMarketIncomplete["The jump-diffusion market has two pricing measures"]:::proved
  jumpDiffusionMixing["Merton's formula"]:::proved
  jumpDiffusionPriceEquation["The price of a jump-diffusion solves dS = S₋ dX"]:::proved
  jumpRuinProbability["The probability that no jump ruins a position"]:::proved
  kazamakiBmo["Exponentials of BMO martingales are martingales (Kazamaki)"]:::proved
  localTimeExists["Existence of the local time"]:::proved
  martingaleIntegralsClosed["Integrals which are martingales are closed in $L^1$"]:::proved
  quotesMarketRealisation["Arbitrage-free call quotes are the prices of a market"]:::proved
  runningMinimumDrift["Running minimum of a Brownian motion with drift"]:::proved
  schrodingerSpxVix["Schrödinger calibration of SPX/VIX: integrable potentials"]:::proved
  secondFtapIntegral["Completeness through integrals against the price"]:::proved
  spxVixNoPotentials["Smiles of SPX and VIX without Schrödinger potentials"]:::proved
  spxVixPotentialsNotIntegrable["SPX/VIX potentials where h is not integrable"]:::proved
  spxVixSmallSpread["Smiles of SPX and VIX with a small spread pass the test"]:::proved
  standardDeviationGaussianShortfall["On normal losses the standard-deviation principle is expected shortfall"]:::proved
  stochasticLogarithm["The stochastic logarithm"]:::proved
  stoppedLocalItoEnergy["Energy stops give true Brownian integral martingales"]:::proved
  sviMarketRealisation["A butterfly-free SVI slice is a market"]:::proved
  unitIntegrandBrownian["A unit integrand gives a Brownian motion"]:::proved
  varianceSwapJumpBias["The variance swap strip and the jump bias"]:::proved
  predictableBracket["The predictable bracket"]:::proved
  sdeUniquenessInLaw["Uniqueness in law"]:::proved
  selfFinancingPortfolio["Self-financing holdings in finitely many Itô prices"]:::proved
  asianOneFixing["One fixing gives the forward-start price"]:::proved
  blackCoxDefault["Black–Cox first-passage default"]:::proved
  cevCall["CEV European call"]:::proved
  continuousDownOutValue["Reflection and the continuously monitored cashflow"]:::proved
  covarianceRateDrivenByBrownian["Prices given by their covariance rates are driven by Brownian motions"]:::proved
  dcfMilesEzzellContinuation["The Miles–Ezzell correction on the discounted continuation"]:::proved
  finiteSemistaticIndifferencePrice["Finite calibrated exponential indifference price"]:::proved
  girsanovSemimartingale["The theorem of Girsanov and Meyer"]:::proved
  hestonBsMarketLimit["As vol-of-vol vanishes the Heston transform is a Black–Scholes price"]:::proved
  heynenKatIndependent["Heynen–Kat two-asset options with independent drivers"]:::proved
  hjmLogBondDynamics["HJM log-bond dynamics"]:::proved
  itoFormulaLocalContdiff["Itô's formula for spatially twice continuously differentiable functions"]:::proved
  itoProcessLocalMartingaleIffZeroDrift["An Itô process is a local martingale iff its drift vanishes"]:::proved
  itoProcessSemimartingale["An Itô process is a continuous semimartingale"]:::proved
  itoTanakaMeyer["The Itô–Tanaka–Meyer formula"]:::proved
  jumpSuperhedging["Superhedging duality for prices with jumps"]:::proved
  mertonCalibration["Unique Merton calibration from equity value and volatility"]:::proved
  mertonCreditSpread["Merton's credit spread"]:::proved
  minimalEntropyMartingaleMeasure["The local martingale law of least entropy"]:::proved
  optionalDecompositionContinuous["Optional decomposition in continuous time"]:::proved
  predictableDensity["The predictable density of a process of finite variation"]:::proved
  predictableProjection["The predictable projection"]:::proved
  specialSemimartingale["Special semimartingales and their canonical decomposition"]:::proved
  stateEquationComparison["Sub- and supersolutions bound the law of a diffusion in an open set"]:::proved
  timeDependentVolMarket["Black–Scholes with a deterministic volatility clock is a market"]:::proved
  yamadaWatanabeStrong["Pathwise uniqueness makes every solution a strong one"]:::proved
  zakaiDensityBound["Solutions of the Zakai equation have a density in L²"]:::proved
  zakaiUniquenessSingularControl["Zakai uniqueness under singular control"]:::proved
  continuousSelfFinancing["Self-financing trading in a market with a numéraire"]:::proved
  basketCallFromCovariance["A basket call priced from the covariance matrix"]:::proved
  continuousDownOutCall["The continuously monitored down-and-out Black–Scholes call"]:::proved
  delbaenSchachermayerSigma["Delbaen–Schachermayer for prices with unbounded jumps"]:::proved
  diffusionPriceInvariance["The price depends on the equation and not on the driver"]:::proved
  dividendDownOutCall["Barrier reflection with a continuous dividend yield"]:::proved
  exponentialEntropyDuality["Exponential hedging and the minimal entropy martingale measure"]:::proved
  girsanovCanonicalDecomposition["The canonical decomposition after a change of measure"]:::proved
  itoFormulaFamilyC12["Itô's formula for $C^{1,2}$ functions of a family state"]:::proved
  liquidationFirstPassage["Liquidation before maturity as first passage"]:::proved
  occupationTimes["The occupation times formula"]:::proved
  optionalDecompositionJumps["Optional decomposition for prices with jumps"]:::proved
  predictableBracketIsometry["Square-integrable integrals against a local martingale with jumps"]:::proved
  sabrRightTailCorrection["SABR right tail: the $k^{3/2}$ correction"]:::proved
  semimartingaleEquation["Stochastic differential equations driven by semimartingales"]:::proved
  superhedgingPolar["Superhedged claims and pricing densities are polar to each other"]:::proved
  yamadaWatanabe["Pathwise uniqueness implies uniqueness in law"]:::proved
  indifferencePriceSuperhedgingLimit["The indifference price for large risk aversion"]:::proved
  itoFormulaPredictableCoefficients["Itô's formula for predictable coefficients on an open set"]:::proved
  jumpRiskPremium["The premium for jump risk in a jump-diffusion"]:::proved
  kramkovSchachermayer["Kramkov–Schachermayer: utility maximisation in an incomplete market"]:::proved
  kunitaWatanabeDecomposition["The decomposition of Galtchouk, Kunita and Watanabe"]:::proved
  lmmConstruction["Existence of a LIBOR market model"]:::proved
  marketPriceOfRiskJumps["The market price of risk with jumps"]:::proved
  robustUtilityDuality["Robust utility maximisation by duality (Schied–Wu)"]:::proved
  sabrFarDigital["The price of a far digital call under absorbed SABR"]:::proved
  secondFtapJumps["The second fundamental theorem for prices with jumps"]:::proved
  semimartingaleEquationStability["Stability of equations driven by semimartingales"]:::proved
  unboundedJumpSuperhedging["Superhedging duality for prices with unbounded jumps"]:::proved
  americanPutBoundaryContinuous["The American put exercise boundary is continuous and strictly decreasing"]:::proved
  americanPutClassicalVerification["A classical solution of the free-boundary problem is the American put value"]:::proved
  americanPutPremiumIntegral["The early-exercise premium of the American put"]:::proved
  americanPutSmoothFit["Smooth fit for the American put"]:::proved
  dupireZeroRates["Dupire's formula at zero rates, from the conditional local variance"]:::proved
  dynkinFormulaBoundedItoProcess["Dynkin's formula for a bounded Itô process"]:::proved
  gyongyMimicking["Gyöngy mimicking, given uniqueness of the forward flow"]:::proved
  hjbVerification["Verification for the Hamilton–Jacobi–Bellman equation"]:::proved
  hjmBondDynamics["HJM bond-price dynamics"]:::proved
  itoFormulaC2["Itô's formula for Brownian motion"]:::proved
  itoProductRule["Itô's product rule"]:::proved
  perpetualAmerican["Perpetual American option"]:::proved
  sabrAbsorbedExistence["Existence of the absorbed SABR process"]:::proved
  sabrAbsorbedUniqueness["Pathwise uniqueness of the absorbed SABR process"]:::proved
  sellerPriceProcess["The seller's price process"]:::proved
  varianceOptimalHedgeJumps["The variance-optimal hedge when prices jump"]:::proved
  americanPutBoundaryConvex["Convexity of the American put exercise boundary"]:::proved
  americanPutBoundaryHypertranscendental["Hypertranscendence of the American put exercise boundary"]:::proved
  americanPutBoundaryIntegralEquation["The integral equation of the American put exercise boundary"]:::proved
  americanPutSmoothBoundary["The American put price solves the free-boundary problem with a smooth boundary"]:::proved
  discountedPricingEquation["A solution of the pricing equation discounts to a local martingale"]:::proved
  gbmSdeSolution["Geometric Brownian motion is the solution of its equation"]:::proved
  hjbVerificationInfiniteHorizon["Verification for a discounted problem on an infinite horizon"]:::proved
  hjmBondMarket["The HJM bond market has a pricing measure"]:::proved
  hjmDriftCondition["HJM drift condition"]:::proved
  itoIntegralMoments["Moments of Itô integrals and true martingales"]:::proved
  marketDupire["Dupire's formula for a market's call prices, at zero rates"]:::proved
  martingaleRepresentationVector["Martingale representation for several Brownian motions"]:::proved
  mertonAdaptedStrategies["Merton's portfolio problem over adapted strategies"]:::proved
  mertonExponentialConstraints["Merton's problem with exponential utility and trading constraints"]:::proved
  sdeLipschitzSolution["Existence and uniqueness for Lipschitz coefficients on a filtered space"]:::proved
  selfFinancingNumeraireInvariance["Self-financing does not depend on the numéraire"]:::proved
  stochasticVolterraLipschitz["Lipschitz stochastic Volterra equations with a singular kernel"]:::proved
  unitBallPathwiseUniqueness["Pathwise uniqueness for a diffusion in the unit ball"]:::proved
  brownianVarianceOptimalHedge["Variance-optimal hedging with Brownian price portfolios"]:::proved
  bsDiscountedStock["Discounted Black–Scholes stock"]:::proved
  bsdeLipschitz["Lipschitz backward stochastic differential equations: existence and uniqueness"]:::proved
  discountedPricingEquationMartingale["The Feynman–Kac formula along an Itô process"]:::proved
  discreteHedgeExpectedShortfall["Expected shortfall of a discretely rebalanced delta hedge"]:::proved
  hjbStationaryViscosity["The value of a discounted problem is the only bounded viscosity solution"]:::proved
  martingaleRepresentation["Martingale representation theorem"]:::proved
  martingaleRepresentationL1["Martingale representation without a second moment"]:::proved
  sdeFlowDerivative["The solution of an SDE is differentiable in its starting point"]:::proved
  sdeHolderSolution["Existence and uniqueness for a Hölder diffusion coefficient in dimension one"]:::proved
  sdeLipschitzUniqueLaw["One law of the solution for Lipschitz coefficients"]:::proved
  sdeSolutionMap["One solution map for all starts of a Lipschitz equation"]:::proved
  vectorBrownianMarketCompleteness["Completeness of a market driven by several Brownian motions"]:::proved
  vectorMartingaleLawUnique["Martingales that span the drivers have one law"]:::proved
  sdeTransitionKernel["The transition kernel of a Lipschitz equation"]:::proved
  bachelierPricingLaw["Uniqueness of the terminal pricing law in Bachelier"]:::proved
  bassMartingale["The Bass martingale: the greatest mean exposure between two given marginals"]:::proved
  brownianClaimDisagreement["Two prices for a given unspanned Brownian claim"]:::proved
  brownianPriceSensitivity["Minimum hedging error as a sharp bound on changes of price"]:::proved
  brownianSecondFtap["Second fundamental theorem for prices driven by one Brownian motion"]:::proved
  brownianStockPricingLaw["A Brownian stock determines the terminal law"]:::proved
  bsDeltaHedge["Black–Scholes delta hedging"]:::proved
  bsPricingMeasureUniqueGeneral["Black–Scholes uniqueness for every pricing measure"]:::proved
  bsdeComparison["Comparison of backward stochastic differential equations"]:::proved
  bsdeQuadratic["Backward equations with quadratic growth and bounded terminal value"]:::proved
  cirBondExpectation["The CIR bond formula is a discounted expectation"]:::proved
  hestonCf["Heston log-price characteristic function"]:::proved
  hestonLaw["The Heston equation has one law for each start"]:::proved
  marketCompleteness["Brownian market: the superreplication price is the market price"]:::proved
  vectorMarketPricingLaw["One pricing law in a market driven by several Brownian motions"]:::proved
  stochasticDifferentialUtility["Stochastic differential utility"]:::proved
  batesTerminalCf["Bates terminal log-price characteristic function"]:::proved
  binaryBarrierPrices["The Rubinstein–Reiner binary barrier formulas are prices"]:::proved
  blackScholesFundedCallStrip["The funded hedge of a strip of Black-Scholes calls"]:::proved
  brownianClaimReplication["Replication at a proposed price"]:::proved
  bsAmericanMarket["The Black–Scholes market's American put is the canonical American put"]:::proved
  bsArbitrageFreePrice["The Black–Scholes call price and its stock hedge"]:::proved
  bsCallWealth["The admissible wealth process for a Black–Scholes call"]:::proved
  cirIntensitySurvival["A CIR intensity survives with the CIR bond formula"]:::proved
  crrOneTouchLimit["The tree prices of a one-touch converge to its Black–Scholes price"]:::proved
  exponentialUtilityConstraints["Exponential utility with trading constraints (Hu-Imkeller-Müller)"]:::proved
  feynmanKacVariableCoefficient["Feynman–Kac: the expectation solves the equation"]:::proved
  partialBarrierCallPrice["The Heynen–Kat partial-time barrier formula is a price"]:::proved
  sdeMarkov["Solutions of a Lipschitz equation are Markov"]:::proved
  americanPutLateMaturityConvexity["Strict convexity of the American put boundary beyond an explicit maturity"]:::proved
  crrAmericanPutLimit["The binomial American put converges to the American put"]:::proved
  markovStatePrice["The price is a function of the state"]:::proved
  subgraph frontier_choiceDynamic["⏳ frontier · Choice · Dynamic choice"]
    advanceInformationFiltration["The filtration of progressive advance information"]:::frontier
    equilibriumControl["Equilibrium controls of a time-inconsistent problem"]:::frontier
    finiteHorizonConsumptionWithCosts["Finite-horizon consumption with proportional costs"]:::frontier
    forwardPerformance["Forward performance processes"]:::frontier
    irreversibleInvestmentProblem["Irreversible investment: capacity that can only be added"]:::frontier
    relaxedControlledDiffusion["Relaxed controlled diffusions"]:::frontier
    stoppingEquilibria["Mild, optimal and strong stopping equilibria"]:::frontier
    ambiguityOptimalEquilibriumStrong["Optimal stopping equilibria under ambiguity and the strong property"]:::frontier
    completeMarketOptimalWealth["The martingale method: optimal terminal wealth in a complete market"]:::frontier
    constrainedAuxiliaryMarket["Portfolio constraints through auxiliary markets (Cvitanić-Karatzas)"]:::frontier
    consumptionInvestmentDuality["Utility duality for consumption with a stochastic clock"]:::frontier
    davisNorman["Davis-Norman: the no-transaction wedge"]:::frontier
    discreteUtilityMaximisation["Utility maximisation in discrete time on any probability space"]:::frontier
    drawdownConstraint["Long-run growth under a drawdown constraint (Grossman-Zhou)"]:::frontier
    dynamicProgrammingMeasurableSelection["The dynamic programming principle by measurable selection"]:::frontier
    eigenMeasureRobustClass["The eigenfunction measure and the robust class"]:::frontier
    entropyVolatileArbitrageHorizon["Critical horizon in entropy-volatile markets"]:::frontier
    epsteinZinMerton["Merton's problem with Epstein–Zin utility"]:::frontier
    epsteinZinUtility["Existence and uniqueness of Epstein–Zin utility"]:::frontier
    extendedHjbVerification["Verification by the extended Hamilton–Jacobi–Bellman system"]:::frontier
    finiteHorizonArbitrageLimit["Long-horizon limit of the optimal arbitrage"]:::frontier
    growthOptimalMinimalTime["The numéraire portfolio reaches a level fastest in market time"]:::frontier
    habitFormationReduction["Additive habits reduce to a time-separable problem"]:::frontier
    hjbValueViscosity["The value function is the viscosity solution of its Hamilton–Jacobi–Bellman equation"]:::frontier
    holmstromMilgromLinearContract["The optimal contract is linear (Holmström–Milgrom)"]:::frontier
    insiderLogUtility["An insider with logarithmic utility gains the mutual information"]:::frontier
    irreversibleInvestmentBaseCapacity["Invest just enough to keep capacity above the running maximum of a base capacity"]:::frontier
    irreversibleInvestmentFirstOrder["First-order conditions for irreversible investment"]:::frontier
    kimOmberg["Portfolio choice with a mean-reverting price of risk (Kim-Omberg)"]:::frontier
    linearQuadraticMultiplicativeNoise["Linear-quadratic control with multiplicative noise"]:::frontier
    liquidationValueDecreasingVolatility["Volatility and the value of selling under drift uncertainty"]:::frontier
    logOptimalNumeraire["Log-optimal portfolio is the numéraire in continuous time"]:::frontier
    logUtilityPartialInformation["The log-optimal portfolio when the drift is not observed"]:::frontier
    longRunOutperformance["The best probability of beating a growth rate in the long run"]:::frontier
    longRunPowerUtility["Long-run power utility through the ergodic HJB equation"]:::frontier
    lqOpenLoopEquilibrium["Open-loop equilibria of time-inconsistent linear-quadratic control"]:::frontier
    meanVarianceCone["Mean-variance selection with holdings in a cone"]:::frontier
    meanVarianceContinuous["Continuous-time mean-variance selection (Zhou-Li)"]:::frontier
    meanVarianceEquilibrium["The equilibrium mean-variance strategy"]:::frontier
    meanVarianceNoBankruptcy["Mean-variance selection without bankruptcy"]:::frontier
    mertonConsumption["Merton's consumption and investment problem on an infinite horizon"]:::frontier
    mertonDualHeatEquation["In a complete market the inverse marginal value solves the heat equation"]:::frontier
    mertonJumpDiffusion["Merton's problem with jumps"]:::frontier
    mertonRiskConstraint["A risk constraint scales down the Merton proportion"]:::frontier
    monotoneMeanVariance["Monotone mean-variance preferences"]:::frontier
    multiperiodCrraConsumption["Consumption and investment over several periods with power utility"]:::frontier
    mutualFundNumeraire["A mutual fund theorem: one fund replicates what every investor wants"]:::frontier
    noTradeRegionLongRun["The no-trade region of long-run growth and its width at small costs"]:::frontier
    nonExponentialDiscountingMerton["Merton's problem with non-exponential discounting: the equilibrium strategy"]:::frontier
    numerairePortfolioExistence["The numéraire portfolio exists exactly under NUPBR"]:::frontier
    opportunityProcess["The opportunity process of power utility"]:::frontier
    optimalRelativeArbitrage["Optimal relative arbitrage against the market"]:::frontier
    optimalRelativeArbitrageEigenvalueBound["The eigenvalue ceiling in the relative arbitrage problem"]:::frontier
    optimalSwitching["Optimal switching is a system of reflected backward equations"]:::frontier
    portfolioTurnpike["The portfolio turnpike"]:::frontier
    powerUtilityConstraints["Power and log utility with trading constraints (Hu-Imkeller-Müller)"]:::frontier
    powerUtilityDistortion["Power utility with one stochastic factor: the distortion transformation"]:::frontier
    powerUtilityValueDerivative["The derivative of the power utility value in the market price of risk"]:::frontier
    progressiveInsiderViability["Viability of an insider with progressive advance information"]:::frontier
    prospectTheoryDiscreteWellPosedness["Well-posedness of behavioural portfolio choice in discrete time"]:::frontier
    prospectTheoryOptimalPortfolio["The optimal payoff of a prospect-theory investor in a complete market"]:::frontier
    prospectTheoryWellPosedness["When a prospect-theory portfolio problem has a finite value"]:::frontier
    relativePerformanceEquilibrium["Nash equilibrium of investors who care about relative wealth"]:::frontier
    robustAsymptoticGrowth["Robust growth-optimal investment through the principal eigenfunction"]:::frontier
    robustDiscreteUtilityMaximisation["An optimal strategy exists for robust utility in discrete time"]:::frontier
    robustMertonSaddlePoint["Merton's problem with uncertain drift and volatility"]:::frontier
    shadowPriceContinuous["Shadow prices for continuous price processes"]:::frontier
    singularControlOptimalStopping["The derivative of a convex singular control problem is an optimal stopping problem"]:::frontier
    singularTrackingBand["Keeping a Brownian deviation small with proportional costs: reflect in a band"]:::frontier
    singularVerification["Verification theorem for singular control"]:::frontier
    smallCostCaraItoPrice["Small proportional costs for an Itô price and exponential utility: the cube-root band"]:::frontier
    smallCostConsumptionExpansion["Small proportional costs: the value of the Merton consumption problem falls like the cost to the power two thirds"]:::frontier
    stochasticMaximumPrinciple["Peng's stochastic maximum principle"]:::frontier
    stochasticMaximumPrincipleSufficient["Sufficient stochastic maximum principle"]:::frontier
    timeInconsistentEquilibrium["Relaxed equilibria under time inconsistency"]:::frontier
    timeInconsistentStopping["Stopping with decreasing impatience has a best equilibrium"]:::frontier
    timeMonotoneForwardPerformance["Time-monotone forward performance built from a measure"]:::frontier
    transactionCostBoundaryComparativeStatics["Cost monotonicity of trading boundaries with consumption"]:::frontier
    transactionCostDuality["Utility duality under proportional transaction costs"]:::frontier
    utilityDualityBoundedEndowment["Utility duality with a bounded random endowment"]:::frontier
    utilityDualityWholeLine["Utility duality for utilities on the whole real line"]:::frontier
    utilityMaximisationStability["The optimal wealth depends continuously on preferences and beliefs"]:::frontier
    utilityShortfallConstraint["Optimal terminal wealth under a shortfall constraint"]:::frontier
    verificationControlledJumps["Verification for the control of intensities with finitely many states"]:::frontier
  end
  subgraph frontier_choiceEquilibrium["⏳ frontier · Choice · Equilibrium"]
    radnerEquilibrium["Radner equilibrium in a continuous-time market"]:::frontier
    riskSharingGame["The risk-sharing game"]:::frontier
    riskTakingContest["Rank-rewarded stopping contests"]:::frontier
    arrowDebreuEquilibrium["Existence and uniqueness of an Arrow–Debreu equilibrium with additive utilities"]:::frontier
    contestCutoffAboveRank["Number of prizes and target rank in drifted contests"]:::frontier
    lucasTree["Asset prices in an exchange economy"]:::frontier
    radnerUniquenessCara["Uniqueness of incomplete exponential-utility equilibrium"]:::frontier
    riskSharingGameUniqueness["Uniqueness of the risk-sharing equilibrium with three or more participants"]:::frontier
    thinMarketNashUnique["Uniqueness of the equilibrium of the thin risk-sharing market"]:::frontier
  end
  subgraph frontier_choicePortfolio["⏳ frontier · Choice · Portfolio choice"]
    arbitrageHorizonThreeAssets["Sharp horizon for relative arbitrage with three stocks"]:::frontier
    concaveGammaCovariation["The drift of a concave generating function as a covariation"]:::frontier
    functionallyGeneratedPortfolios["Fernholz master formula"]:::frontier
    plugInPortfolioLoss["What estimation error costs a mean-variance investor"]:::frontier
    relativeArbitrageVolatility["Enough volatility beats the market"]:::frontier
    shortHorizonRelativeArbitrage["One market weight with enough variation gives relative arbitrage over every horizon"]:::frontier
    universalArbitrageThreeStocks["A common arbitrage strategy for volatile three-stock markets"]:::frontier
    universalPortfolio["Universal portfolios"]:::frontier
  end
  subgraph frontier_choicePreferences["⏳ frontier · Choice · Preferences"]
    prospectTheoryValue["The value of a payoff under cumulative prospect theory"]:::frontier
    maxminNoTrade["A maxmin investor stays out exactly when a prior prices the asset fairly (Dow–Werlang)"]:::frontier
    nonConcaveUtilityConcavification["A non-concave utility and its concave envelope give the same optimal payoff"]:::frontier
    quantileFormulation["Optimal wealth through quantiles: cheapest payoffs and rank-dependent utility"]:::frontier
    schmeidlerRepresentation["Comonotonic additive functionals are Choquet integrals"]:::frontier
  end
  subgraph frontier_choiceTrading["⏳ frontier · Choice · Market microstructure"]
    glostenInsiderEquilibrium["Order-book equilibrium with informed traders"]:::frontier
    kyleDepthDual["The depth problem of Kyle with stochastic liquidity"]:::frontier
    liquidationGame["The n-trader liquidation game"]:::frontier
    nonlinearPropagatorCost["Cost in the nonlinear propagator model"]:::frontier
    transientImpactGame["The discrete-time market impact game"]:::frontier
    ammArbitrageWithFees["Arbitrage against a market maker with fees and discrete blocks"]:::frontier
    avellanedaStoikovSolution["Avellaneda-Stoikov market making solved by a linear system"]:::frontier
    backEquilibrium["Back's theorem: the continuous-time Kyle equilibrium"]:::frontier
    blockTradeLiquidationPremium["The risk premium of a block trade with no deadline"]:::frontier
    caraLiquidationDeterministic["The optimal liquidation of a CARA investor is deterministic"]:::frontier
    caraLiquidationGameUniqueness["Uniqueness of the exponential-utility liquidation equilibrium"]:::frontier
    convexDecayNoManipulation["Convex decay kernels admit no transaction-triggered manipulation"]:::frontier
    correlatedQueueUpProbability["The probability of an up move for correlated bid and ask queues"]:::frontier
    darkPoolLiquidation["Liquidation with a dark pool: offer the whole position there"]:::frontier
    delayedFeedbackPositivity["Positivity of delayed linear-feedback trading"]:::frontier
    executionGeneralBookShape["Optimal execution in a resilient order book of any shape"]:::frontier
    executionNonlinearImpact["Existence and uniqueness of the optimal trajectory under nonlinear temporary impact"]:::frontier
    executionTimeVaryingDepth["Block-shaped book with depth and resilience that vary from date to date"]:::frontier
    executionTimeVaryingResilience["Optimal execution when price impact and resilience vary in time"]:::frontier
    executionWithPriceDrift["Almgren-Chriss execution when the price has a drift or carries a signal"]:::frontier
    exogenousFlowNoManipulation["With other people's order flow, no manipulation means the price is a martingale"]:::frontier
    garleanuPedersen["Dynamic trading with predictable returns: aim in front of the target (Gârleanu-Pedersen)"]:::frontier
    glostenMilgromInsiderEquilibrium["The equilibrium with an insider in the continuous-time Glosten-Milgrom model"]:::frontier
    impactGameContinuousTime["In continuous time the impact game has an equilibrium only at one level of the transaction cost"]:::frontier
    impactGameCriticalCost["Critical transaction cost in the two-trader impact game"]:::frontier
    impactGameEquilibrium["Two traders under the same transient impact: the unique Nash equilibrium"]:::frontier
    infiniteHorizonImpactEquilibrium["Infinite-horizon impact equilibria and the critical cost"]:::frontier
    insiderCompetitionNecessary["Competition among insiders and existence of an order-book equilibrium"]:::frontier
    kyleContinuousLimit["Kyle's sequential auctions tend to the continuous equilibrium"]:::frontier
    kyleDynamicInformation["Kyle-Back equilibrium with a signal that arrives over time"]:::frontier
    kyleMultiassetDepthMartingale["Martingale property of the dual market depth"]:::frontier
    kyleRandomHorizon["The Kyle model with an announcement at a random time (Back-Baruch)"]:::frontier
    kyleSeveralInsiders["Kyle's auction with several informed traders"]:::frontier
    limitMarketOrderSplit["How much to send as a market order: the best split is a quantile"]:::frontier
    liquidationLimitOrders["Selling a block with limit orders: the value in closed form"]:::frontier
    liquidationSingularBsde["Optimal liquidation with random costs: the value is Y x², where Y explodes at the end"]:::frontier
    liquidationUnknownDrift["Selling an asset whose drift is unknown"]:::frontier
    marketMakingGeneralIntensity["The inventory-bounded market maker with general fill intensities"]:::frontier
    marketMakingStationaryQuotes["The stationary quotes of the Avellaneda-Stoikov market maker"]:::frontier
    multiplicativeImpactLiquidation["Liquidation with multiplicative transient impact: the free boundary in closed form"]:::frontier
    obizhaevaWang["Obizhaeva-Wang: the optimal schedule under exponential resilience"]:::frontier
    orderBookErgodicity["A limit order book with bounded inflow and draining long queues is ergodic"]:::frontier
    orderBookPriceThresholds["Price thresholds in a random limit order book"]:::frontier
    orderBookStationaryDepth["The stationary depth of a book with market orders and cancellations"]:::frontier
    orderBookUpMove["The probability that the next price move is up (Cont-de Larrard)"]:::frontier
    orderQueueFluidLimit["The fluid limit of the best queues and of the place of an order in its queue"]:::frontier
    ouOptimalEntryExit["When to buy and when to sell a mean-reverting spread"]:::frontier
    permanentImpactLinear["Without price manipulation permanent impact is linear (Huberman-Stanzl)"]:::frontier
    powerLawPropagatorManipulation["Price manipulation with power-law impact and decay"]:::frontier
    priceLimitMarkovRenewal["The price moved by a Markov chain of queue depletions tends to a Brownian motion"]:::frontier
    proportionalImpactLiquidation["When price impact is proportional to the price, a risk-neutral seller sells at one constant rate"]:::frontier
    queueDepletionTime["The time until a best quote is exhausted"]:::frontier
    smallPriceImpactTracking["Small quadratic costs: trade towards the frictionless position at a rate of order one over the square root of the cost"]:::frontier
    squareRootImpactLaw["Unit invariance and leverage neutrality force the square-root impact law"]:::frontier
    tradeCrowdingMeanField["A mean field game of liquidation: the equilibrium of a crowd of traders"]:::frontier
    transientImpactOptimal["Optimal schedules in continuous time: the Fredholm condition (Gatheral-Schied-Slynko)"]:::frontier
    vwapOptimalExecution["With temporary impact relative to market volume, trading in proportion to volume is optimal"]:::frontier
  end
  subgraph frontier_market["⏳ frontier · Positions and markets"]
    bidAskMarket["Bid-ask markets and solvency cones"]:::frontier
    conditionalFullSupport["Sticky processes and conditional full support"]:::frontier
    convexTradingCosts["Markets with convex trading costs"]:::frontier
    forkConvexWealthFamily["Fork-convex wealth families and their deflators"]:::frontier
    noArbitrageFirstKind["No arbitrage of the first kind and bounded profits"]:::frontier
    stiglerLuckockModel["The Stigler–Luckock order book"]:::frontier
    superlinearFrictionMarket["Markets with superlinear frictions"]:::frontier
    absolutelyContinuousChangeArbitrage["An absolutely continuous change of measure keeps NUPBR and can create arbitrage"]:::frontier
    asymptoticExponentialArbitrage["A large mean-variance trade-off gives asymptotic exponential arbitrage"]:::frontier
    bidAskFtap["No arbitrage with bid and ask prices: consistent price systems"]:::frontier
    bidAskLiquidationClosedness["Closedness of bid-ask liquidation values"]:::frontier
    bidAskSecondKind["No arbitrage of the second kind: every price in the spread extends"]:::frontier
    brownianSuperreplicationDuality["One superhedging duality for the Brownian market"]:::frontier
    cadlagStickyApproximation["Martingale approximation of càdlàg sticky processes"]:::frontier
    continuousCostFtap["Fundamental theorem under small proportional costs"]:::frontier
    convexCostFtap["No marginal arbitrage with convex trading costs"]:::frontier
    deflatorWithoutNumeraire["Supermartingale deflators without a numéraire"]:::frontier
    fbmFrictionArbitrage["Arbitrage of the first kind under superlinear frictions"]:::frontier
    follmerMeasure["The Föllmer measure of a nonnegative local martingale"]:::frontier
    honestTimeArbitrage["An insider who knows an honest time has arbitrage at it"]:::frontier
    integrableTradeDecomposition["Integrable decomposition of claims under transaction costs"]:::frontier
    largeMarketContiguity["Asymptotic arbitrage in large markets and contiguity (Kabanov–Kramkov)"]:::frontier
    largeMarketFtap["Fundamental theorem for infinitely many assets (Cuchiero–Klein–Teichmann)"]:::frontier
    longOnlyArbitrageExclusion["Excluding arbitrage without borrowing or short selling"]:::frontier
    noArbitrageBeforeRandomTimeDiscrete["No arbitrage before a random time in discrete time"]:::frontier
    noIncreasingProfit["No increasing profit: the drift lies in the range of the volatility"]:::frontier
    nontradableNumeraireCompleteness["Completeness from a non-tradable numéraire"]:::frontier
    nupbrBeforeRandomTime["NUPBR survives an insider who knows a random time"]:::frontier
    nupbrSigmaMartingaleDeflator["No arbitrage of the first kind is the existence of a deflator"]:::frontier
    pointwiseFtap["Model-free fundamental theorem: no one-point arbitrage"]:::frontier
    shortSaleFtap["Fundamental theorem and superhedging under a short-sale ban"]:::frontier
    shortSaleFtapDiscrete["No arbitrage without short sales, finite states"]:::frontier
    simpleStrategyArbitrage["No arbitrage with finitely many trades: two-way crossing and no obvious arbitrage"]:::frontier
    stickyConsistentPriceSystem["Sticky prices have consistent price systems"]:::frontier
    stiglerLuckockCriticalInvariantLaw["Invariant law of the Stigler–Luckock book on its competitive window"]:::frontier
    viabilityForcesSemimartingale["No arbitrage of the first kind with long-only simple trading forces semimartingale prices"]:::frontier
  end
  subgraph frontier_probabilityAnalysis["⏳ frontier · Probability · Analysis and convexity"]
    weakTransportCMonotone["Weak transport and C-monotonicity"]:::frontier
    widderBackwardHeat["Widder's representation of positive solutions of the backward heat equation"]:::frontier
  end
  subgraph frontier_probabilityBrownian["⏳ frontier · Probability · Brownian calculus"]
    adaptiveBrownianApproximation["Adaptive methods for strong approximation"]:::frontier
    brownianBridge["The Brownian bridge to a normal endpoint is a Brownian motion in its own filtration"]:::frontier
    brownianSignature["Signature of Brownian motion"]:::frontier
    fractionalBrownianMotion["Fractional Brownian motion"]:::frontier
    gaussianVolterraProcess["Gaussian Volterra processes"]:::frontier
    meanFieldSde["Mean-field stochastic differential equation"]:::frontier
    pathSignature["Signature of a path of bounded variation"]:::frontier
    rankBasedDiffusion["Rank-based and hybrid Atlas diffusions"]:::frontier
    adaptiveSobolevDriftLowerBound["Lower bounds for adaptive strong approximation of SDEs with fractional Sobolev drift"]:::frontier
    bsdeL1LogarithmicGrowth["Integrable solutions of BSDEs with logarithmically sublinear growth"]:::frontier
    clarkOcone["Clark–Ocone"]:::frontier
    continuousConvolutionMeager["Category of the functions with a continuous stochastic convolution"]:::frontier
    efficientCouplingGbm["Efficient couplings of geometric Brownian motions with positive relative drift"]:::frontier
    ellipticPlanarMartingaleHitsPoints["A uniformly elliptic planar martingale can hit a given point"]:::frontier
    expectedSignatureMomentProblem["Expected signature of stopped Brownian motion"]:::frontier
    freidlinWentzell["Freidlin–Wentzell large deviations for small noise"]:::frontier
    itoIntegralHorizonFree["The Itô integral of a continuous integrand on every horizon at once"]:::frontier
    meanFieldAdditiveNoise["Uniqueness for Brownian mean-field equations with drift E h(X_t) and unbounded h"]:::frontier
    novikovDensityMartingale["The Novikov density process is a martingale"]:::frontier
    pureHybridCurveConvexity["Convexity of the capital distribution curve in the pure hybrid market"]:::frontier
    rankDiffusionStrongAfterTripleCollision["Strong solutions after a triple collision"]:::frontier
    rankVolatilityStabilizedUniqueness["Uniqueness in law for rank volatility stabilized models"]:::frontier
    reflectedBsde["Reflected backward equations: existence, uniqueness and the link with optimal stopping"]:::frontier
    reflectedSdeSolution["Reflected SDEs: existence and uniqueness"]:::frontier
    sdeLpqWeakNonuniqueness["Weak uniqueness fails for SDEs with drift in L_{p,q}, d/p + 1/q = 1"]:::frontier
    signatureLengthConjecture["Signature asymptotics recover the length of a tree-reduced path"]:::frontier
    stochasticVolterraExistence["Nonnegative solutions of stochastic Volterra equations"]:::frontier
    superBrownianDensityPathwiseUniqueness["Pathwise uniqueness for the density SPDE of one-dimensional super-Brownian motion"]:::frontier
    varadhanShortTimeDensity["Varadhan's formula for the short-time density of a diffusion"]:::frontier
  end
  subgraph frontier_probabilityDependence["⏳ frontier · Probability · Dependence"]
    asymptoticIndependence["Asymptotic independence of maxima"]:::frontier
    homotheticDensity["Homothetic density"]:::frontier
    negativeAssociation["Negative association"]:::frontier
    truncationInvariantCopula["Copula invariant under lower-tail conditioning"]:::frontier
    exchangeableNaJointMix["Exchangeable negatively associated joint mixes"]:::frontier
    homotheticAsymptoticIndependence["Asymptotic independence of a shape set and its homothetic density"]:::frontier
    invariantCopulaSingular["Singular copulas invariant under lower-tail conditioning"]:::frontier
  end
  subgraph frontier_probabilityGaussian["⏳ frontier · Probability · Gaussian analysis"]
    gaussianMixtureProjectionTest["Projection test against a mixture of Gaussians"]:::frontier
    weakForwardFlowGaussian["A constant-coefficient weak forward flow is the initial law convolved with a Gaussian"]:::frontier
  end
  subgraph frontier_probabilityJumps["⏳ frontier · Probability · Jumps"]
    branchingDensitySpde["Density equation of one-dimensional super-Brownian motion"]:::frontier
    controlledIntensity["Counting processes with a predictable controlled intensity"]:::frontier
    fellerRandomMeasure["Feller random measures"]:::frontier
    hawkesProcess["Hawkes processes: existence, uniqueness and mean intensity"]:::frontier
    multivariateHawkesProcess["Multivariate Hawkes processes and their stationary version"]:::frontier
    scaleFunction["The scale functions of a Lévy process without positive jumps"]:::frontier
    fellerMeasureDensity["Feller random measures with a density have square-integrable kernels"]:::frontier
    hawkesCovariance["The covariance of a stationary Hawkes process and the Wiener-Hopf equation"]:::frontier
    hawkesLimitTheorems["Law of large numbers and central limit theorem for Hawkes counts"]:::frontier
    hawkesNearlyUnstable["Nearly unstable Hawkes processes tend to a CIR process (Jaisson-Rosenbaum)"]:::frontier
    iteratedIntegralsStochasticExponential["Iterated integrals of a semimartingale sum to its stochastic exponential"]:::frontier
    stableBranchingSpdeThreshold["Sharp range of pathwise uniqueness for the stochastic heat equation with stable branching"]:::frontier
    stochasticFubiniLevy["Stochastic Fubini for Itô–Lévy integrals"]:::frontier
  end
  subgraph frontier_probabilityLaws["⏳ frontier · Probability · Laws"]
    largeDeviationPrinciple["Large deviation principle"]:::frontier
    quasiOuProcess["Quasi Ornstein–Uhlenbeck process"]:::frontier
    stableLaw["Stable law"]:::frontier
    superCauchy["Super-Cauchy law"]:::frontier
    usualStochasticOrder["Usual stochastic order"]:::frontier
    gartnerEllis["The Gärtner–Ellis theorem on the line"]:::frontier
    goldieImplicitRenewal["The power tail of a perpetuity (Kesten-Goldie)"]:::frontier
    positiveStableSuperCauchy["Which positive stable laws are super-Cauchy"]:::frontier
    quasiOuLogMomentExistence["Stationary solutions of the Langevin equation when the noise has only finite log-moments"]:::frontier
    subexponentialRandomSum["The tail of a random sum of subexponential variables"]:::frontier
  end
  subgraph frontier_probabilityMartingales["⏳ frontier · Probability · Continuous martingales"]
    convolutionContinuityFiniteVariation["Continuity of all stochastic convolutions and finite variation of the integrator"]:::frontier
    jacodInitialEnlargement["Initial enlargement of a Brownian filtration under Jacod's condition"]:::frontier
    jeulinProgressiveEnlargement["Semimartingales in a progressively enlarged filtration (Jeulin)"]:::frontier
    matrixReverseHolderFails["No reverse Hölder inequality for matrix stochastic exponentials with BMO coefficients"]:::frontier
  end
  subgraph frontier_riskAggregation["⏳ frontier · Risk · Aggregation and diversification"]
    aggregationSet["Aggregation set"]:::frontier
    jointMix["Joint mix"]:::frontier
    lawDeterminedNorm["Law-determined norm"]:::frontier
    absoluteOneStableDiversification["Diversification order for absolute skewed one-stable risks"]:::frontier
    asymptoticMixability["Every law with finite mean is asymptotically mixable"]:::frontier
    convexOrderMinimalSum["Convex-order minimal sums"]:::frontier
    expectedShortfallContributions["The gradient of expected shortfall is the tail mean"]:::frontier
    normInequalitiesCompleteMixability["Norm inequalities and complete mixability"]:::frontier
    paretoVarSuperadditivity["Value-at-Risk of independent infinite-mean Pareto losses"]:::frontier
    paretoWeightedSumRiskmetrics["Pareto allocations and weighted-sum optima"]:::frontier
    quantileMixtureAggregation["Quantile mixtures and aggregation sets"]:::frontier
    scenarioPoolingEquivalence["Pooling of the whole asset pool and of its senior tranches"]:::frontier
    stPetersburgDominance["Which St. Petersburg portfolios dominate one lottery"]:::frontier
    systemicRiskAggregation["A systemic risk measure that respects states factors through an aggregation function"]:::frontier
    systemicRiskDuality["Dual representation of the risk of an aggregated system"]:::frontier
    tascheAllocationSuitability["Only the gradient allocation gives the right performance signals (Tasche)"]:::frontier
    uniformConvexCompleteMixability["Complete mixability of uniform laws on convex bodies"]:::frontier
    varHeavyTailSum["Value at risk of a heavy-tailed sum at high levels"]:::frontier
  end
  subgraph frontier_riskCredit["⏳ frontier · Risk · Credit portfolio risk"]
    bailoutParticleSystem["Contagion particle system with bailout"]:::frontier
    creditNetwork["Credit network"]:::frontier
    randomForestConnectivity["Random-forest connectivity"]:::frontier
    bailoutNegligibleWithContagion["A bounded bailout budget in an interconnected economy"]:::frontier
    creditNetworkLiquidity["Liquidity of credit networks through random forests"]:::frontier
    defaultClusteringLimit["Law of large numbers for defaults with contagion (Giesecke-Spiliopoulos-Sowers)"]:::frontier
    eisenbergNoeClearing["Clearing payments in a network of liabilities (Eisenberg-Noe, Rogers-Veraart)"]:::frontier
    granularPortfolio["Capital is portfolio-invariant for a fine-grained one-factor portfolio (Gordy)"]:::frontier
  end
  subgraph frontier_riskExposure["⏳ frontier · Risk · Exposure"]
    xvaBsde["Valuation with default, collateral and funding spreads is a backward equation"]:::frontier
  end
  subgraph frontier_riskInsurance["⏳ frontier · Risk · Collective risk theory"]
    dualDividendProblem["The dividend problem in the dual risk model"]:::frontier
    bayesianDividendThreshold["Optimality of belief-dependent dividend thresholds"]:::frontier
    bowleyReinsurance["The Bowley solution of the reinsurance game"]:::frontier
    comonotoneImprovement["Every split of a risk is improved by a comonotone one"]:::frontier
    conditionalMeanSharing["Conditional mean risk sharing of log-concave losses is comonotone"]:::frontier
    deVylderGoovaerts["Equalised claims and the finite-time ruin probability"]:::frontier
    deductibleOptimal["Arrow's theorem: a deductible is the best contract for its price"]:::frontier
    dividendBarrierBrownian["De Finetti's problem for a Brownian surplus: a barrier is optimal"]:::frontier
    dividendBarrierLevy["When a barrier is optimal for a surplus with claims"]:::frontier
    dividendCapitalInjection["When it pays to save the company: dividends with capital injections"]:::frontier
    dividendFiniteHorizon["Dividends over a finite horizon: the barrier moves and the derivative of the value is a stopping value"]:::frontier
    dividendRatcheting["Dividends that may never be cut"]:::frontier
    dividendValueViscosity["The value of the dividend problem as the smallest supersolution"]:::frontier
    dualDividendBarrierOptimality["Barrier strategies with a surplus-dependent cost in the dual model"]:::frontier
    entropicRiskSharing["Entropic agents share risk in proportion to their tolerance"]:::frontier
    exactRuinProbability["The exact ruin probability, and when ruin is certain"]:::frontier
    excessOfLossOptimal["Excess of loss is the optimal dynamic reinsurance for exponential utility"]:::frontier
    leastRuinDiffusion["The least ruin probability of a controlled diffusion"]:::frontier
    leastRuinInvestment["The least ruin probability of an insurer who invests"]:::frontier
    lifetimeRuinInvestment["The least probability of lifetime ruin (Young)"]:::frontier
    mertonLifeInsurance["Optimal consumption, investment and life insurance (Richard, Pliska–Ye)"]:::frontier
    multidimensionalDividendBoundary["Optimal dividends of several insurers on the free boundary"]:::frontier
    paretoRiskSharing["Borch's theorem: efficient risk sharing"]:::frontier
    reinsuranceLayers["Optimal reinsurance under distortion risk measures, layer by layer"]:::frontier
    ruinDiffusionApproximation["The diffusion approximation of the ruin probability, with a rate"]:::frontier
    ruinInterestReinsurance["Ruin with interest and reinsurance"]:::frontier
    ruinRiskyInvestment["Ruin when the reserve is in a risky asset"]:::frontier
    scaleFunctionExit["Exit from an interval and ruin through the scale function"]:::frontier
    subexponentialRuin["Ruin with subexponential claims"]:::frontier
    timeOfRuinTransform["The Laplace transform and the mean of the time of ruin"]:::frontier
  end
  subgraph frontier_riskLawInvariant["⏳ frontier · Risk · Value at risk and expected shortfall"]
    distortionRiskmetric["Distortion riskmetrics (signed Choquet integrals)"]:::frontier
    pelve["Probability equivalent level of VaR and ES"]:::frontier
    coherentElicitableExpectile["The only coherent elicitable law-invariant risk measures are expectiles"]:::frontier
    conditionalElicitabilityComponent["Conditional elicitability and joint elicitability"]:::frontier
    convexLevelSetsShortfall["Law-invariant convex risk measures with convex level sets are shortfall risk measures"]:::frontier
    expectileDualRepresentation["The scenario densities of an expectile"]:::frontier
    foldingScoreLawInvariant["Long and short capital and the absolute value"]:::frontier
    osbandPrinciple["Osband's principle for consistent scores"]:::frontier
    pelveDeterminesTail["The PELVE curve and the tail"]:::frontier
    plugInRateQRegular["The optimal rate of the plug-in estimator"]:::frontier
    quantileRiskSharing["Risk sharing with range value at risk"]:::frontier
    worstCaseSpectralRisk["The worst spectral risk given mean and variance"]:::frontier
  end
  subgraph frontier_riskMeasures["⏳ frontier · Risk · Risk measures"]
    capitalRequirement["Capital requirements with eligible assets"]:::frontier
    riskMeasureForProcesses["Convex risk measures for bounded càdlàg processes"]:::frontier
    setValuedRiskMeasure["Set-valued risk measures"]:::frontier
    utilityShortfallRisk["Utility-based shortfall risk"]:::frontier
    acceptabilityIndexRepresentation["Coherent acceptability indices are increasing families of coherent risk measures"]:::frontier
    attainmentLebesgueProperty["A risk measure whose dual supremum is always attained has the Lebesgue property"]:::frontier
    capitalRequirementDuality["Capital requirements with several eligible assets: the dual representation"]:::frontier
    capitalRequirementFiniteness["When a capital requirement with a risky eligible asset is finite"]:::frontier
    cashSubadditiveRepresentation["Cash-subadditive convex risk measures carry discounting uncertainty"]:::frontier
    comonotoneAdditiveCoherentRisk["Comonotone additive law-invariant coherent risk measures are mixtures of expected shortfall"]:::frontier
    conditionalExpectationOrderApproximation["Finite partitions approximate in order"]:::frontier
    conditionalRiskRepresentation["Robust representation of conditional convex risk measures"]:::frontier
    dynamicRiskConsistency["Time consistency of dynamic convex risk measures"]:::frontier
    entropyBallWorstCase["The worst expected loss over a relative-entropy ball"]:::frontier
    fatouDualOrlicz["When the Fatou property gives a dual representation on Orlicz spaces"]:::frontier
    gExpectationRiskMeasure["Backward equations give time-consistent convex risk measures"]:::frontier
    increasingConvexRepresentation["Increasing convex functionals continuous from above are suprema of integrals"]:::frontier
    infConvolutionPenalty["The inf-convolution of convex risk measures adds the penalties"]:::frontier
    kusuoka["Kusuoka representation"]:::frontier
    lawInvariantFatou["Law-invariant convex risk measures have the Fatou property"]:::frontier
    lawInvariantFatouDual["Fatou property and weak lower semicontinuity under law invariance"]:::frontier
    lawInvariantLpContinuity["Law-invariant convex risk measures on L^p are continuous in the Wasserstein sense"]:::frontier
    lebesgueProperty["The Lebesgue property and uniformly integrable penalty levels"]:::frontier
    mStableTimeConsistency["A coherent risk measure is time consistent exactly when its densities are m-stable"]:::frontier
    markovRiskDynamicProgramming["Dynamic programming for nested Markov risk measures"]:::frontier
    monotoneConvexContinuity["Monotone convex functionals on Banach lattices are continuous and subdifferentiable"]:::frontier
    multiportfolioTimeConsistency["Multi-portfolio time consistency of set-valued risk measures"]:::frontier
    optimizedCertaintyEquivalent["The optimized certainty equivalent and its divergence penalty"]:::frontier
    processRiskSingleProcess["Continuity in probability and a single discounting process"]:::frontier
    quasiconvexRiskRepresentation["Dual representation of quasiconvex risk measures"]:::frontier
    riskDeviationCorrespondence["Averse risk measures and deviation measures are in bijection"]:::frontier
    setValuedRiskDuality["Dual representation of set-valued convex risk measures"]:::frontier
    shortfallRiskPenalty["The least penalty of shortfall risk"]:::frontier
  end
  subgraph frontier_statistics["⏳ frontier · Statistics"]
    regularVariation["Regular variation"]:::frontier
    zakaiEquation["The Zakai equation"]:::frontier
    fisherTippettGnedenko["Limit laws of maxima and their domains of attraction"]:::frontier
    garchStationarity["When GARCH(1,1) is stationary, and how heavy its tails are"]:::frontier
    grangerRepresentation["The Granger representation theorem of cointegration"]:::frontier
    grsTest["The Gibbons-Ross-Shanken test"]:::frontier
    hillEstimator["Consistency of Hill's estimator"]:::frontier
    innovationBrownianMotion["The innovation of a noisy observation is a Brownian motion"]:::frontier
    kalmanBucyDriftFilter["The Kalman–Bucy filter of a Gaussian drift"]:::frontier
    marchenkoPasturLimit["The Marchenko-Pastur theorem"]:::frontier
    pickandsBalkemaDeHaan["Excesses over high thresholds are generalized Pareto"]:::frontier
    realisedVarianceClt["The central limit theorem of realised variance"]:::frontier
    realisedVarianceTwoScales["Two time scales under microstructure noise"]:::frontier
    wonhamFilter["Wonham's filter of a finite-state Markov drift"]:::frontier
  end
  subgraph frontier_valuationAmerican["⏳ frontier · Valuation · American options and optimal stopping"]
    americanFloatingAsianValue["American floating-strike Asian call"]:::frontier
    gameOptionShortfall["Shortfall risk of a game option"]:::frontier
    refractedSwingValue["Swing put with a refraction period"]:::frontier
    representableAmericanPayoff["Representable American payoff"]:::frontier
    shoutPutValue["The shout put value"]:::frontier
    twoAssetAmericanValue["Two-asset American value"]:::frontier
    americanAsianBoundaryOrdering["Ordering of American Asian exercise boundaries"]:::frontier
    americanBidAskPrice["Ask price of an American option under a bid-ask spread"]:::frontier
    americanBoundaryPicardConvergence["Picard iteration for the American put boundary"]:::frontier
    americanCallStrictLocalMartingale["The American call when the price is a strict local martingale"]:::frontier
    americanObstacleViscosity["The American value is the viscosity solution of the obstacle problem"]:::frontier
    americanPremiumDiffusion["The early-exercise premium of an American put on a diffusion"]:::frontier
    americanPutBoundaryAtExpiry["Where the exercise boundary of the American put starts, with dividends and jumps"]:::frontier
    americanPutCallSymmetry["American put-call symmetry"]:::frontier
    americanPutPenalisation["Exercise at the jumps of a clock: the penalised American put with its error"]:::frontier
    americanPutQuoteConditions["What European puts say about American puts"]:::frontier
    americanPutRepresentable["Representability of the American put"]:::frontier
    americanPutSuperhedgingPrice["The American put value is the superhedging price"]:::frontier
    americanRainbowCorrelationMonotone["Correlation monotonicity of American rainbow options"]:::frontier
    americanSemistaticSuperhedging["Superhedging an American claim with static options"]:::frontier
    americanSuperhedgingDuality["Superhedging an American claim (Kramkov)"]:::frontier
    binomialAmericanPutRate["The error of the binomial American put (Lamberton)"]:::frontier
    binomialGameOption["The price of a game option in the binomial market"]:::frontier
    convexStoppingValueVolatility["Convex stopping values increase with volatility"]:::frontier
    diffusionStoppingConcaveMajorant["Discounted stopping of a diffusion: the smallest concave majorant"]:::frontier
    dynkinGameValue["The Dynkin stopping game has a value and a saddle point"]:::frontier
    gExpectationStopping["Optimal stopping under a nonlinear expectation is a reflected backward equation"]:::frontier
    gameOptionShortfallHedge["Existence of shortfall-minimising hedges of game options"]:::frontier
    levyPerpetualStopping["Perpetual call under a Lévy process: exercise level from the running maximum"]:::frontier
    longstaffSchwartz["Longstaff–Schwartz regression for American options"]:::frontier
    lowerSnellEnvelope["Stopping under ambiguity: the lower Snell envelope"]:::frontier
    multipleStoppingDual["Martingale dual for several exercise rights"]:::frontier
    multipleStoppingSnell["Several exercise rights: iterated Snell envelopes"]:::frontier
    perpetualGameCall["The perpetual cancellable call"]:::frontier
    robustAmericanIrregularDuality["Robust American hedging with irregular payoffs"]:::frontier
    sheppStoppingRule["Shepp's square-root stopping rule"]:::frontier
    shoutFloorValue["The shout floor is the at-the-money put when r ≤ q"]:::frontier
    shoutPutBoundaryMonotone["Monotonicity of the shouting boundary of the shout put"]:::frontier
    snellEnvelopeContinuous["The Snell envelope in continuous time and its martingale dual"]:::frontier
    swingBangBang["Swing options with integer volume limits are exercised all or nothing"]:::frontier
    swingPutBoundaryMonotone["Monotonicity of swing-put exercise boundaries"]:::frontier
    swingSingleMartingaleDual["One martingale prices the volume limit of a swing option"]:::frontier
  end
  subgraph frontier_valuationDefault["⏳ frontier · Valuation · Credit"]
    commonNoiseStefanSolution["Physical solutions with common noise"]:::frontier
    driftControlledStefanSolution["Drift-controlled supercooled Stefan solutions"]:::frontier
    supercooledStefanSolution["Physical solutions of the supercooled Stefan problem"]:::frontier
    commonNoiseStefanUniqueness["Uniqueness with common noise"]:::frontier
    controlledStefanMinimalStability["Stability of minimal solutions under drift control"]:::frontier
    defaultDensity["The conditional density approach: before and after default"]:::frontier
    hazardProcessPricing["Pricing with a general default time: the hazard process"]:::frontier
    immersionHypothesis["Immersion: the three forms of the (H)-hypothesis"]:::frontier
    incompleteInformationIntensity["Incomplete information gives a default intensity (Duffie-Lando)"]:::frontier
    stefanMinimalShiftStability["Minimal Stefan solutions under shifts of the initial law"]:::frontier
    stefanUniqueness["Stefan uniqueness with accumulating jumps"]:::frontier
  end
  subgraph frontier_valuationDiffusions["⏳ frontier · Valuation · Black–Scholes and Bachelier"]
    asianConditioningBound["Conditional variance of the average-strike payoff difference"]:::frontier
    asianShortMaturity["Short-maturity Asian options in local volatility"]:::frontier
    barrierLookbackClosedForms["The floating-strike lookback call in closed form"]:::frontier
    bismutElworthyLi["Greeks as weighted expectations (Bismut-Elworthy-Li)"]:::frontier
    discreteHedgingErrorRate["The exact rate of the discrete hedging error: calls and digitals"]:::frontier
    eulerMaruyamaRates["Strong and weak rates of the Euler-Maruyama scheme"]:::frontier
    finiteDifferenceScheme["Finite-difference schemes for the Black–Scholes equation"]:::frontier
    twoAssetOptionFormulas["Heynen–Kat two-asset barrier option at any correlation"]:::frontier
  end
  subgraph frontier_valuationForwards["⏳ frontier · Valuation · Forwards, FX and commodities"]
    futuresForwardConvexity["Futures–forward convexity adjustment for a term rate"]:::frontier
    futuresPriceExpectation["The futures price is the pricing-measure expectation, and differs from the forward price by a covariance (Cox-Ingersoll-Ross)"]:::frontier
    siegelParadox["Siegel's paradox"]:::frontier
  end
  subgraph frontier_valuationGeneral["⏳ frontier · Valuation · Arbitrage pricing"]
    convexCostSuperhedging["Superhedging with convex trading costs"]:::frontier
    differentialRatesPricing["Pricing when the borrowing rate exceeds the lending rate"]:::frontier
    faceliftSuperreplication["Superreplication with bounds on the hedge ratio: the facelift"]:::frontier
    fixedCostBuyAndHold["With fixed transaction costs the cheapest superhedge is buy-and-hold"]:::frontier
    follmerSchweizerDecomposition["The Föllmer–Schweizer decomposition and local risk minimisation"]:::frontier
    goodDealBounds["Good-deal bounds with a nontraded factor"]:::frontier
    indifferencePriceNontradedAsset["The exponential indifference price of a claim on a nontraded factor"]:::frontier
    itoMarketFundamentalTheorems["No arbitrage and completeness of an Itô market"]:::frontier
    largePositionIndifferencePrice["Large positions when the market becomes complete"]:::frontier
    longTermFactorisation["Permanent and transitory parts of a discount factor"]:::frontier
    quantileEfficientHedging["Quantile hedging and efficient hedging in a complete market"]:::frontier
    riskIndifferencePriceBounds["Risk indifference prices lie between the hedging prices"]:::frontier
    semistaticFtap["Semistatic FTAP with entropy"]:::frontier
    superhedgingWithoutEmm["Replication at the deflated price without a martingale measure"]:::frontier
    superreplicationProportionalCosts["Superreplication under proportional transaction costs"]:::frontier
  end
  subgraph frontier_valuationInsurance["⏳ frontier · Valuation · Life contingencies"]
    annuityPurchaseProblem["The annuity purchase timing problem"]:::frontier
    comonotonicAnnuityBounds["Comonotonic bounds of a lognormal annuity"]:::frontier
    haezendonckGoovaertsPremium["Haezendonck–Goovaerts premium on an Orlicz space"]:::frontier
    mixedCohortTontine["Mixed-cohort tontines and equitable prices"]:::frontier
    additivePremiumPrinciples["Monotone premium principles additive for independent risks are mixtures of entropic ones"]:::frontier
    annuityBoundsSingleCrossing["Crossing of the comonotonic annuity bounds"]:::frontier
    annuityStoppingRegionShape["Shape of the annuity-purchase stopping region before the sign change"]:::frontier
    chainLadderPoissonLikelihood["Chain ladder is maximum likelihood in the Poisson model"]:::frontier
    delbaenHaezendonck["The equivalent measures that keep a compound Poisson process (Delbaen–Haezendonck)"]:::frontier
    exactCredibility["Exact credibility for exponential families (Jewell)"]:::frontier
    forwardMortalityDrift["The drift condition of forward mortality"]:::frontier
    glwbBangBang["Bang-bang withdrawals in a lifelong withdrawal guarantee (Azimzadeh–Forsyth)"]:::frontier
    haezendonckGoovaertsDistributionLsc["Haezendonck–Goovaerts premia under convergence in distribution"]:::frontier
    ibnrMarkedPoisson["Incurred but not reported claims in a marked Poisson model"]:::frontier
    indifferencePriceIndependentRisk["Indifference price of a liability with independent insurance risk (Becherer)"]:::frontier
    lifeTableFractionalAges["Life tables at fractional ages"]:::frontier
    mackReserveError["The error of the chain-ladder reserve"]:::frontier
    naturalTontineEquitableUnique["Uniqueness of the equitable prices of the natural mixed-cohort tontine"]:::frontier
    optimalTontine["The optimal annuity is level and the optimal tontine is not (Milevsky–Salisbury)"]:::frontier
    riskMinimisingPaymentProcesses["Risk-minimising hedging of insurance payment processes (Møller)"]:::frontier
  end
  subgraph frontier_valuationJumps["⏳ frontier · Valuation · Jump models"]
    exponentialLevyFtap["No arbitrage in an exponential Lévy market"]:::frontier
    kouJumpDiffusion["Kou double-exponential jump-diffusion"]:::frontier
    mertonPide["Merton PIDE"]:::frontier
    realizedVarianceOrderAsymmetric["Realized variance order under asymmetric jumps"]:::frontier
    shortMaturityLevyJumps["Short-maturity out-of-the-money prices with jumps"]:::frontier
    varianceGammaCall["Variance-gamma European call"]:::frontier
  end
  subgraph frontier_valuationModelFree["⏳ frontier · Valuation · Static replication and model-free bounds"]
    bassFunctional["The Bass functional of two marginals"]:::frontier
    consistentQuotesWithSpread["ε-consistent call quotes"]:::frontier
    martingaleSchrodingerBridge["Martingale Schrödinger bridge"]:::frontier
    nondominatedModel["Nondominated models"]:::frontier
    twoDateAmericanTransportValue["Robust value of a two-date American option"]:::frontier
    americanExerciseMeasureUniqueness["Uniqueness of the worst-case exercise measure"]:::frontier
    asianTwoDateOptimiserDominates["The two-date Asian optimiser and earlier averaging dates"]:::frontier
    azemaYorLookbackBound["The sharp bound on the maximum given the law at maturity (Azéma-Yor, Hobson)"]:::frontier
    bassFlowExponentialRate["Exponential rate of the Bass gradient flow"]:::frontier
    bidAskSurfaceConsistency["Consistency of call quotes under bid-ask spreads"]:::frontier
    cMonotoneImpliesOptimalUsc["C-monotonicity for upper semicontinuous weak costs"]:::frontier
    lookbackAdjusterSuperhedging["Model-free price of an American claim on the running maximum"]:::frontier
    martingaleSchrodingerPotentials["Integrable potentials of the martingale Schrödinger bridge"]:::frontier
    multiassetBreedenLitzenberger["The joint law of several assets from multi-asset option prices"]:::frontier
    pathwiseSuperhedgingDuality["Pathwise superhedging duality for continuous price paths"]:::frontier
    pointwiseSuperhedgingDuality["Superhedging duality without a reference measure"]:::frontier
    replicatingMarketMakers["Every concave homogeneous payoff is a market maker"]:::frontier
    robustFtapNondominated["Fundamental theorem and superhedging under a set of priors (Bouchard-Nutz)"]:::frontier
    rootRostVarianceBound["Root's barrier and the lower bound on variance options (Rost)"]:::frontier
    skorokhodEmbeddingDuality["Duality for the optimal Skorokhod embedding"]:::frontier
  end
  subgraph frontier_valuationSmile["⏳ frontier · Valuation · The smile"]
    gaussianVolatilityWing["Wing slope when the volatility is the modulus of a Gaussian process"]:::frontier
    impliedVolPriceAsymptotics["Implied volatility from the decay of the option price"]:::frontier
    longMaturitySmile["The limit of the smile at large maturity"]:::frontier
    shortMaturityHarmonicMean["Short-maturity implied volatility in local volatility (Berestycki-Busca-Florent)"]:::frontier
    smileTailLimit["Lee's formula is a limit for regularly varying tails (Benaim-Friz)"]:::frontier
    smileWingsAndCalendar["The left wing and calendar spreads of an arbitrage-free smile"]:::frontier
    sviFukasawaStrict["The Fukasawa threshold is strictly above the positivity boundary"]:::frontier
    wingExpansionDensityTail["The wing of the smile from the tail of the density"]:::frontier
  end
  subgraph frontier_valuationTerm["⏳ frontier · Valuation · Interest rates"]
    continuouslyAffineTransition["Continuously affine transition functions"]:::frontier
    genericShortRateModel["Generic short rate models and their Lie algebra"]:::frontier
    affineDiffusionCanonical["Affine diffusions on the canonical state space (Duffie-Filipović-Schachermayer)"]:::frontier
    affineTermStructure["Affine term structure: bond prices as expectations"]:::frontier
    affineTermStructureNecessary["An affine term structure forces an affine short rate (Duffie-Kan)"]:::frontier
    continuouslyAffineFiniteVariation["Finite variation of continuously affine transform coefficients"]:::frontier
    discountedSquareRootPathwiseUniqueness["Pathwise uniqueness for Filipović's discounted square-root model"]:::frontier
    genericShortRateDimensionTwo["A random generic short rate model has dimension two"]:::frontier
    hjmMusiela["HJM Musiela parametrization"]:::frontier
    hjmShortRate["HJM induces a short-rate model"]:::frontier
    hjmmExistence["Existence of forward-rate models with state-dependent volatility (HJMM equation)"]:::frontier
    jarrowYildirimIndexSde["Jarrow–Yildirim level-index and forward-index dynamics on a common filtration"]:::frontier
    longRatesNeverFall["Long zero-coupon rates never fall (Dybvig-Ingersoll-Ross)"]:::frontier
    multiCurveDriftCondition["Drift and consistency conditions with several curves (multiplicative spreads)"]:::frontier
    nelsonSiegelInconsistent["No arbitrage-free model keeps the curve in the Nelson-Siegel family (Filipović)"]:::frontier
    positiveRatesPotential["Non-negative interest rates are potentials (Rogers, Flesaker-Hughston)"]:::frontier
  end
  subgraph frontier_valuationVolatility["⏳ frontier · Valuation · Volatility models"]
    calibratedLsvSolution["Weak solutions of the calibrated local-stochastic volatility equation"]:::frontier
    fourFactorPdv["The four-factor path-dependent volatility model"]:::frontier
    jacobiVolatility["The Jacobi stochastic volatility variance process"]:::frontier
    roughBergomiModel["The rough Bergomi model"]:::frontier
    roughLognormalSv["Rough log-normal volatility with quadratic drift"]:::frontier
    affineSvMomentExplosion["Martingale property and moment explosion in affine stochastic volatility models (Keller-Ressel)"]:::frontier
    batesCf["Bates European call pricing"]:::frontier
    bnsCharacteristicFunction["The Barndorff-Nielsen-Shephard model: characteristic function and martingale condition"]:::frontier
    discreteVarianceSwapStrike["The strike of a discretely sampled variance swap"]:::frontier
    dupireLocalVol["Dupire local volatility"]:::frontier
    fastMeanReversionPrice["Option prices under fast mean-reverting volatility"]:::frontier
    fouVolatilityMartingale["Martingality and moments under exponential Volterra volatility"]:::frontier
    fourFactorPdvMartingale["The stopped four-factor path-dependent volatility price is a martingale"]:::frontier
    gaussianVolatilityExponentialMoments["Exponential moments of the log price under superlinear Gaussian volatility"]:::frontier
    hawkesRoughHestonLimit["Nearly unstable heavy-tailed Hawkes order flow tends to rough Heston"]:::frontier
    hestonMarket["Heston is a market"]:::frontier
    hestonMomentExplosion["Moment explosion in the Heston model"]:::frontier
    jacobiNegativeMoments["Negative moments in the Jacobi model"]:::frontier
    lognormalMixtureDynamics["A local volatility whose marginals are lognormal mixtures (Brigo-Mercurio)"]:::frontier
    lsvCalibratedUniqueness["Uniqueness of the calibrated LSV model"]:::frontier
    movingAverageRoughnessAndMemory["A Gaussian moving average can be rough at short lags and long memory at long lags"]:::frontier
    optionPriceDecomposition["Decomposition of a stochastic volatility price (Alòs)"]:::frontier
    pricingEquationUniqueness["The pricing equation has one solution exactly when the price is a true martingale"]:::frontier
    roughBergomiMoments["Moments of the rough Bergomi price under positive correlation"]:::frontier
    roughHestonCf["The characteristic function of rough Heston"]:::frontier
    roughHestonPathwiseUniqueness["Rough-Heston pathwise uniqueness"]:::frontier
    roughLognormalPositivity["Strict positivity of rough log-normal volatility"]:::frontier
    roughLognormalStrictLocal["Positive correlation beyond the damping gives a strict local martingale"]:::frontier
    roughVolatilityShortTimeLdp["Short-time large deviations for Volterra volatility"]:::frontier
    sabrHagan["SABR at-the-money implied volatility at small maturity"]:::frontier
    sabrMassAtZero["The mass at zero of uncorrelated SABR"]:::frontier
    shortMaturityAtmSkew["Short-maturity skew of order t^(H−1/2)"]:::frontier
    shortMaturityStochasticVol["Short-maturity implied volatility in a stochastic volatility model is a distance"]:::frontier
    stochasticVolMartingality["When the price of a stochastic volatility model is a martingale (Sin)"]:::frontier
    stochasticVolatilityMixing["Conditioning on the volatility driver: an average of Black-Scholes prices"]:::frontier
    twoRegimeLsvUniqueness["Uniqueness of the two-regime calibrated model"]:::frontier
    uncertainVolatilityConvexSuperhedging["Superhedging a convex payoff when only bounds on the volatility are known"]:::frontier
    uncertainVolatilitySuperhedging["Superhedging under a volatility band: the Black–Scholes–Barenblatt equation"]:::frontier
    vixFutureBounds["VIX futures lie between forward volatility and forward variance"]:::frontier
    wishartLaplaceTransform["Laplace transform of a Wishart process and its integral"]:::frontier
  end

  conditionalLaws --> allMartingaleLaws
  contract --> americanPrice
  contractValue --> americanPrice
  market --> americanPrice
  stoppingRule --> americanPrice
  stoppingRule --> americanPutValue
  brownianMotion --> brownianFamily
  contract --> bsCallPrice
  contractValue --> bsCallPrice
  emm --> calibratedMartingaleMeasures
  convexRiskMeasure --> coherentRiskMeasure
  localMartingale --> compensator
  localMartingale --> covarianceRate
  market --> covarianceRate
  localMartingale --> densityProcess
  integralOperator --> emeryTopology
  brownianMotion --> filteredBrownianMotion
  emm --> finiteGainPricing
  hestonAffineIntercept --> hestonTransform
  integralOperator --> localTime
  localMartingale --> matrixBracket
  standardNormalCdf --> mertonDefaultProbability
  compoundPoissonMgf --> noncentralChiSquared
  contractValue --> pricingFunctional
  market --> pricingFunctional
  market --> pricingMeasure
  localMartingale --> proportionalCostMarket
  market --> proportionalCostMarket
  integralOperator --> quadraticCovariation
  standardNormalCdf --> realErf
  market --> revealed
  integralOperator --> sigmaMartingale
  localMartingale --> sigmaMartingale
  rawSvi --> sviDurrlemanFunction
  quantile --> valueAtRisk
  brownianMotion --> wienerIntegral
  utilityConjugate --> abstractUtilityDuality
  bipolarL0 --> abstractUtilityDuality
  americanPutFreeBoundaryProblem --> americanPutNearExpiry
  universallyMeasurableSection --> analyticSelection
  contract --> bermudanCallableSnell
  snellEnvelope --> bermudanCallableSnell
  stoppingRule --> bermudanCallableSnell
  coinFlipMeasure --> binomialBarrierReflection
  reflectedWalk --> binomialBarrierReflection
  binomialDensity --> binomialGirsanov
  coinFlipMeasure --> binomialGirsanov
  coinFlipMeasure --> binomialLawInRobustModel
  robustBinomialModel --> binomialLawInRobustModel
  coinFlipMeasure --> binomialRepresentation
  productPathConditioning --> binomialRepresentation
  kktSufficiency --> blackLittermanScalarMixedEstimation
  blackScholesLaw --> blackSwaption
  contract --> blackSwaption
  contractValue --> blackSwaption
  standardNormalCdf --> blackSwaption
  changeOfNumeraire --> blackSwaption
  bondDuration --> bondImmunization
  constantRateFactor --> bondImmunization
  contract --> bondImmunization
  contractValue --> bondImmunization
  carrMadan --> breedenLitzenberger
  brownianMotion --> brownianCharacterisation
  brownianMotion --> brownianNowhereDifferentiable
  brownianMotion --> brownianSimpleMarkov
  standardNormalCdf --> bsPde
  latentMixture --> buhlmannCredibility
  marketBeta --> buhlmannCredibility
  portfolioVariance --> buhlmannCredibility
  singleIndexCovariance --> buhlmannCredibility
  marketBeta --> capmEquilibrium
  portfolioVariance --> capmEquilibrium
  kktSufficiency --> capmEquilibrium
  marketBeta --> capmFromSharpeStationarity
  portfolioVariance --> capmFromSharpeStationarity
  contract --> cdsParSpread
  contractValue --> cdsParSpread
  affineBondPde --> cirBondPde
  cirBondLoadings --> cirBondPde
  claytonCopula --> claytonIsCopula
  copula --> claytonIsCopula
  sharpeRatio --> cmlRiskFreeMix
  coinFlipMeasure --> coinFlipMarkov
  markovPathMeasure --> coinFlipMarkov
  jumpDiffusionLogReturn --> compensatedClaimsMartingale
  compoundPoissonWald --> compensatedClaimsMartingale
  poissonRandomMeasure --> compensatedPoissonIntegral
  isometryExtension --> compensatedPoissonIntegral
  emm --> completeMarketScheduledExerciseHedge
  snellEnvelope --> completeMarketScheduledExerciseHedge
  martingaleTransform --> completeMarketScheduledExerciseHedge
  completeMixability --> completeMixConvexOrderMinimum
  convexOrder --> completeMixConvexOrderMinimum
  essSupLoss --> continuityFromAboveFails
  fatouProperty --> continuityFromAboveFails
  emm --> continuousFtap
  noArbitrage --> continuousFtap
  martingaleTransform --> continuousFtap
  convexRiskMeasure --> convexRiskRepresentation
  fatouProperty --> convexRiskRepresentation
  coxDefaultTime --> coxDefaultConstruction
  compoundPoissonWald --> cramerLundbergClaims
  bivariateNormal --> creditmetricsJointDefault
  quantile --> creditmetricsJointDefault
  ratingBuckets --> creditmetricsJointDefault
  blackScholesLaw --> crrBsCallRate
  coinFlipMeasure --> crrBsCallRate
  contract --> crrBsCallRate
  contractValue --> crrBsCallRate
  crrRiskNeutralProbability --> crrBsCallRate
  standardNormalCdf --> crrBsCallRate
  statePricePricing --> crrBsCallRate
  productPathConditioning --> crrBsCallRate
  blackScholesLaw --> crrBsConvergence
  coinFlipMeasure --> crrBsConvergence
  contract --> crrBsConvergence
  contractValue --> crrBsConvergence
  crrRiskNeutralProbability --> crrBsConvergence
  standardNormalCdf --> crrBsConvergence
  statePricePricing --> crrBsConvergence
  productPathConditioning --> crrBsConvergence
  entropyProjection --> csiszarInequality
  riskNeutralTransversality --> dcfConstantCostCounterexample
  productPathConditioning --> dcfConstantCostCounterexample
  dcfDiscountDenominator --> dcfExitTransversality
  riskNeutralTransversality --> dcfExitTransversality
  dcfDiscountDenominator --> dcfFiniteContinuation
  dcfDiscountDenominator --> dcfGainsEmm
  emm --> dcfGainsEmm
  dcfTrinomialFactors --> dcfRecombiningCashFlow
  productPathConditioning --> dcfRecombiningCashFlow
  contractValue --> defaultableClaimValue
  coxDefaultTime --> defaultableClaimValue
  optimalDividendProblem --> dividendBoundaryWaiting
  optimalDividendProblem --> dividendValuePoisson
  poissonProcess --> dividendValuePoisson
  emm --> dmwMultiAsset
  noArbitrage --> dmwMultiAsset
  martingaleTransform --> dmwMultiAsset
  brownianMotion --> donskerInvariance
  lindebergClt --> donskerInvariance
  snellEnvelope --> dynkinGameSaddle
  expectedUtility --> entropicRiskCertaintyEquivalent
  equicorrelationMatrix --> equicorrelationPsd
  expMomentIndex --> expMomentAgree
  expectedUtility --> expectedUtilityAxioms
  expectedUtility --> expectedUtilityIntegral
  localMartingale --> extremeLocalMartingale
  localMartingale --> finiteVariationLocalMartingale
  emm --> firstFtap
  noArbitrage --> firstFtap
  martingaleTransform --> firstFtap
  stiemke --> firstFtap
  hazardSurvival --> firstToDefaultSpread
  changeOfNumeraire --> forwardMeasure
  copula --> frechetHoeffding
  fxForward --> futuresBasisConvergence
  quantile --> gaussianQuantile
  generalizedPareto --> gpdDomainOfAttraction
  gev --> gpdDomainOfAttraction
  sharpeRatio --> hansenJagannathanBound
  standardNormalCdf --> impliedVolExistence
  hazardSurvival --> intensityDefaultModel
  alexandrov --> ishiiLemma
  jumpDiffusionLogReturn --> jumpDiffusionLaw
  compoundPoissonMgf --> jumpDiffusionLaw
  integralOperator --> jumpIntegralLocalMartingale
  localMartingale --> jumpIntegralLocalMartingale
  statePricePricing --> kellyEvenMoneySigmoidPricing
  kellyCriterion --> kellyEvenMoneySigmoidPricing
  utilityStatePriceDensity --> kellyEvenMoneySigmoidPricing
  kellyCriterion --> kellyFixedFractionHorizon
  contract --> keyRateDuration
  contractValue --> keyRateDuration
  emm --> krepsYan
  lambdaValueAtRisk --> lambdaVarInfConvolution
  quantile --> largePoolLoss
  standardNormalCdf --> largePoolLoss
  lawInvariant --> lawInvariantGaussianPortfolio
  portfolioVariance --> lawInvariantGaussianPortfolio
  lawInvariant --> lawInvariantHedgeRatio
  marketBeta --> lawInvariantHedgeRatio
  constantRateFactor --> lendingRateContinuousBound
  contract --> lendingRateContinuousBound
  contractValue --> lendingRateContinuousBound
  lendingExchangeRate --> lendingRateContinuousBound
  constantRateFactor --> levelAnnuityValue
  contract --> levelAnnuityValue
  contractValue --> levelAnnuityValue
  levelAnnuity --> levelAnnuityValue
  brownianMotion --> levyCharacterization
  localMartingale --> levyCharacterization
  constantRateFactor --> lifeInsuranceEpv
  contract --> lifeInsuranceEpv
  contractValue --> lifeInsuranceEpv
  survivalFunction --> lifeInsuranceEpv
  localMartingale --> localMartingaleIntegrator
  snellEnvelope --> longstaffSchwartzPopulation
  stoppingRule --> longstaffSchwartzPopulation
  chainLadderPrediction --> mackChainLadder
  emm --> mackChainLadder
  equicorrelationMatrix --> marchenkoPasturMean
  marchenkoPasturLaw --> marchenkoPasturMean
  markovPathMeasure --> markovPathLaw
  portfolioVariance --> markowitzKktNecessity
  portfolioVariance --> markowitzLagrangian
  kktSufficiency --> markowitzLagrangian
  hazardSurvival --> marshallOlkin
  survivalFunction --> marshallOlkin
  doobMaximalInequality --> martingaleConvergence
  portfolioVariance --> meanDeviationKktOptimality
  brownianMotion --> mertonPortfolioFraction
  jumpDiffusionLogReturn --> mertonRiskNeutralDrift
  compoundPoissonMgf --> mertonRiskNeutralDrift
  exponentialMartingaleIndependentIncrements --> mertonRiskNeutralDrift
  mertonSpot --> mertonSeries
  standardNormalCdf --> mertonSeries
  emm --> onePeriodMarginalUtilityPricing
  onePeriodOptimalPortfolio --> onePeriodMarginalUtilityPricing
  onePeriodOptimalPortfolio --> onePeriodUtilityMaximisation
  compoundMass --> panjerRecursion
  pathCovariation --> pathwiseItoFormula
  contract --> payerSwapValue
  contractValue --> payerSwapValue
  payerSwap --> payerSwapValue
  simpleForwardRate --> payerSwapValue
  poissonProcess --> poissonInterarrivalIid
  poissonProcess --> poissonProcessWald
  compoundPoissonWald --> poissonProcessWald
  poissonProcess --> poissonRandomMeasureCounts
  poissonRandomMeasure --> poissonRandomMeasureCounts
  poissonRandomMeasure --> poissonRandomMeasureExists
  compoundPoissonMgf --> poissonRandomMeasureExists
  contract --> premiumIsPrice
  contractValue --> premiumIsPrice
  hazardSurvival --> premiumIsPrice
  survivalFunction --> premiumIsPrice
  brownianMotion --> purgedCvIndependence
  contract --> putCallParity
  contractValue --> putCallParity
  quantile --> quantileConvergenceInDistribution
  quantile --> quantileTransform
  blackScholesLaw --> quantoCall
  quantoForward --> quantoCall
  standardNormalCdf --> quantoCall
  esscherTilt --> quantoCall
  brownianMotion --> reflectionPrinciple
  riskContribution --> riskParityFoc
  riskContribution --> riskParityNAsset
  robustBinomialModel --> robustBinomialDuality
  nondominatedLinftyDuality --> robustBinomialDuality
  universallyMeasurableSection --> robustBinomialDuality
  robustSnellEnvelope --> robustSnellOneLawDiscrete
  snellEnvelope --> robustSnellOneLawDiscrete
  stoppingRule --> robustSnellOneLawDiscrete
  sabrBackbone --> sabrAtmPrice
  sabrImpliedVol --> sabrAtmPrice
  standardNormalCdf --> sabrAtmPrice
  portfolioVariance --> saccrEffectiveNotionalVariance
  saccrEffectiveNotional --> saccrEffectiveNotionalVariance
  marketBeta --> sdfCapmHansenJagannathan
  bondConvexity --> secondOrderImmunization
  bondDuration --> secondOrderImmunization
  constantRateFactor --> secondOrderImmunization
  contract --> secondOrderImmunization
  contractValue --> secondOrderImmunization
  localMartingale --> shadowPriceFinite
  optimalPlanBidAsk --> shadowPriceFinite
  signedGraphBalance --> signedGraphConditioningBalance
  signedGraphBalance --> singleIndexNetworkBalanced
  singleIndexCovariance --> singleIndexNetworkBalanced
  marketBeta --> singleIndexVarianceByBeta
  portfolioVariance --> singleIndexVarianceByBeta
  singleIndexCovariance --> singleIndexVarianceByBeta
  snellEnvelope --> snellDoobDecomposition
  doobDecomposition --> snellDoobDecomposition
  snellEnvelope --> snellEnvelope
  stoppingRule --> snellEnvelope
  latentMixture --> splitLossCorrelation
  splitLoss --> splitLossCorrelation
  rawSvi --> ssviSliceIsRawSvi
  constantMeanInvariant --> stableswapInvariant
  stableswapInvariant --> stableswapInvariant
  contract --> staticParity
  contractValue --> staticParity
  integralOperator --> stochasticFubiniIntegrator
  convexOrder --> strassenMartingaleKernel
  superReplication --> superhedgingPriceLowerBound
  hazardSurvival --> survivalModel
  survivalFunction --> survivalModel
  survivalProbability --> survivalModel
  rawSvi --> sviPositiveVariance
  quantile --> systemicVarEsLevelSets
  systemicRiskSet --> systemicVarEsLevelSets
  hazardSurvival --> thieleReserve
  contract --> trancheLegPrice
  contractValue --> trancheLegPrice
  sharpeRatio --> treynorSharpe
  treynorRatio --> treynorSharpe
  riskContribution --> twoAssetRiskParity
  portfolioVariance --> twoFund
  kktSufficiency --> twoFund
  randomSign --> uncorrelatedNotIndependent
  standardNormalCdf --> uncorrelatedNotIndependent
  portfolioVariance --> uncorrelatedPortfolioDiversification
  contractValue --> unilateralCva
  hazardSurvival --> unilateralCva
  standardNormalCdf --> unilateralCva
  v3PositionValue --> uniswapV3CoveredCall
  emm --> varianceOptimalHedging
  riskContribution --> varianceVarRiskParity
  vasicekBondCoefficient --> vasicekBondPde
  affineBondPde --> vasicekBondPde
  brownianMotion --> willowTreeBrownianCovariance
  dcfFiniteContinuation --> dcfFundamentalDeflatedValue
  contractValue --> exDividendPrice
  market --> exDividendPrice
  pricingFunctional --> exDividendPrice
  valueAtRisk --> expectedShortfall
  brownianMotion --> fullHorizonItoIntegral
  filteredBrownianMotion --> fullHorizonItoIntegral
  copula --> gaussianFactorCopula
  copulaOfVector --> gaussianFactorCopula
  quantile --> gaussianFactorCopula
  standardNormalCdf --> gaussianFactorCopula
  quantileTransform --> gaussianFactorCopula
  entropicRiskCertaintyEquivalent --> hedgedEntropicRisk
  brownianMotion --> jumpDiffusionDrivers
  filteredBrownianMotion --> jumpDiffusionDrivers
  jumpDiffusionLogReturn --> jumpDiffusionDrivers
  poissonProcess --> jumpDiffusionDrivers
  market --> marketUpperPrice
  pricingFunctional --> marketUpperPrice
  pricingMeasure --> marketUpperPrice
  filteredBrownianMotion --> simpleItoIntegral
  integralOperator --> stochasticExponential
  quadraticCovariation --> stochasticExponential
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
  brownianMotion --> almgrenChrissContinuous
  wienerIntegral --> almgrenChrissContinuous
  isometryExtension --> almgrenChrissContinuous
  contract --> aptPricing
  contractValue --> aptPricing
  market --> aptPricing
  pricingFunctional --> aptPricing
  pricingMeasure --> aptPricing
  brownianMotion --> asianPriceBounds
  brownianNaturalFiltration --> asianPriceBounds
  contract --> asianPriceBounds
  contractValue --> asianPriceBounds
  filteredBrownianMotion --> asianPriceBounds
  gbm --> asianPriceBounds
  market --> asianPriceBounds
  pricingFunctional --> asianPriceBounds
  pricingMeasure --> asianPriceBounds
  standardNormalCdf --> asianPriceBounds
  exponentialMartingaleIndependentIncrements --> asianPriceBounds
  emm --> attainableClaim
  finiteGainPricing --> attainableClaim
  noArbitrage --> attainableClaim
  martingaleTransform --> attainableClaim
  stiemke --> attainableClaim
  brownianMotion --> bachelierCall
  brownianNaturalFiltration --> bachelierCall
  contract --> bachelierCall
  contractValue --> bachelierCall
  market --> bachelierCall
  pricingFunctional --> bachelierCall
  standardNormalCdf --> bachelierCall
  constantMeanInvariant --> balancerInvariant
  contract --> balancerInvariant
  contractValue --> balancerInvariant
  market --> balancerInvariant
  pricingFunctional --> balancerInvariant
  americanPutValue --> bermudanApproximation
  stoppingRule --> bermudanApproximation
  americanPrice --> binomialAmericanMarket
  coinFlipMeasure --> binomialAmericanMarket
  contract --> binomialAmericanMarket
  contractValue --> binomialAmericanMarket
  crrRiskNeutralProbability --> binomialAmericanMarket
  market --> binomialAmericanMarket
  snellEnvelope --> binomialAmericanMarket
  statePricePricing --> binomialAmericanMarket
  stoppingRule --> binomialAmericanMarket
  productPathConditioning --> binomialAmericanMarket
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
  calibratedMartingaleMeasures --> boundedSemistaticFtap
  emm --> boundedSemistaticFtap
  firstFtap --> boundedSemistaticFtap
  krepsYan --> boundedSemistaticFtap
  brownianMotion --> brownianDoobMaximal
  filteredBrownianMotion --> brownianDoobMaximal
  doobMaximalInequality --> brownianDoobMaximal
  blackScholesLaw --> bsGreeks
  bsCallPrice --> bsGreeks
  contract --> bsGreeks
  contractValue --> bsGreeks
  standardNormalCdf --> bsGreeks
  integralOperator --> burkholderStochasticIntegral
  localMartingaleIntegrator --> burkholderStochasticIntegral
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
  localMartingale --> continuousMartingaleBracket
  doobMaximalInequality --> continuousMartingaleBracket
  finiteVariationLocalMartingale --> continuousMartingaleBracket
  localMartingale --> continuousNflvr
  nflvr --> continuousNflvr
  krepsYan --> continuousNflvr
  contract --> convertibleBondGame
  contractValue --> convertibleBondGame
  crrRiskNeutralProbability --> convertibleBondGame
  market --> convertibleBondGame
  statePricePricing --> convertibleBondGame
  dynkinGameSaddle --> convertibleBondGame
  productPathConditioning --> convertibleBondGame
  arrivalCount --> cramerRuinAsymptotics
  lundbergAdjustmentCoefficient --> cramerRuinAsymptotics
  poissonProcess --> cramerRuinAsymptotics
  keyRenewalDensity --> cramerRuinAsymptotics
  poissonInterarrivalIid --> cramerRuinAsymptotics
  mertonDefaultProbability --> creditPortfolioIsMerton
  quantile --> creditPortfolioIsMerton
  standardNormalCdf --> creditPortfolioIsMerton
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
  brownianMotion --> crrPathLimit
  coinFlipMeasure --> crrPathLimit
  crrRiskNeutralProbability --> crrPathLimit
  donskerInvariance --> crrPathLimit
  lindebergClt --> crrPathLimit
  contractValue --> cvaIsPrice
  market --> cvaIsPrice
  pricingFunctional --> cvaIsPrice
  dcfDiscountDenominator --> dcfDeflatedTransversality
  riskNeutralTransversality --> dcfDeflatedTransversality
  dcfFiniteContinuation --> dcfDeflatedTransversality
  dcfDiscountDenominator --> dcfFtap
  emm --> dcfFtap
  noArbitrage --> dcfFtap
  dcfGainsEmm --> dcfFtap
  dmwMultiAsset --> dcfFtap
  dcfDiscountDenominator --> dcfFtapContinuation
  emm --> dcfFtapContinuation
  dcfFiniteContinuation --> dcfFtapContinuation
  dcfGainsEmm --> dcfFtapContinuation
  dcfDiscountDenominator --> dcfFtapIntegrable
  emm --> dcfFtapIntegrable
  noArbitrage --> dcfFtapIntegrable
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
  fatouProperty --> delbaenRepresentation
  riskRepresentingDensities --> delbaenRepresentation
  convexRiskRepresentation --> delbaenRepresentation
  emm --> discreteOptionalDecomposition
  noArbitrage --> discreteOptionalDecomposition
  dmwMultiAsset --> discreteOptionalDecomposition
  martingaleTransform --> discreteOptionalDecomposition
  emm --> discreteSuperhedgingDuality
  noArbitrage --> discreteSuperhedgingDuality
  dmwMultiAsset --> discreteSuperhedgingDuality
  martingaleTransform --> discreteSuperhedgingDuality
  emm --> dmwFtap
  market --> dmwFtap
  noArbitrage --> dmwFtap
  pricingMeasure --> dmwFtap
  dmwMultiAsset --> dmwFtap
  martingaleTransform --> dmwFtap
  entropicRiskCertaintyEquivalent --> entropicGibbsGap
  entropyProjection --> entropyProjection
  csiszarInequality --> entropyProjection
  jumpDiffusionLogReturn --> esscherEmmLevy
  market --> esscherEmmLevy
  pricingMeasure --> esscherEmmLevy
  compoundPoissonMgf --> esscherEmmLevy
  contract --> esscherPremiumIsPrice
  contractValue --> esscherPremiumIsPrice
  market --> esscherPremiumIsPrice
  pricingFunctional --> esscherPremiumIsPrice
  expectedUtility --> expectedUtilityRiskAversion
  entropicRiskCertaintyEquivalent --> expectedUtilityRiskAversion
  finiteStationaryDistribution --> finiteChainVisitConvergence
  markovPathMeasure --> finiteChainVisitConvergence
  markovPathLaw --> finiteChainVisitConvergence
  attainableWealth --> finiteLogOptimalWealth
  expectedUtility --> finiteLogOptimalWealth
  finiteGainPricing --> finiteLogOptimalWealth
  emm --> finiteQuotedFtap
  finiteGainPricing --> finiteQuotedFtap
  firstFtap --> finiteQuotedFtap
  martingaleTransform --> finiteQuotedFtap
  stiemke --> finiteQuotedFtap
  attainableWealth --> finiteUtilityMarginalPricing
  expectedUtility --> finiteUtilityMarginalPricing
  finiteGainPricing --> finiteUtilityMarginalPricing
  contract --> fourierCallPrice
  contractValue --> fourierCallPrice
  market --> fourierCallPrice
  pricingFunctional --> fourierCallPrice
  lawInvariant --> gaussianPortfolioVar
  quantile --> gaussianPortfolioVar
  valueAtRisk --> gaussianPortfolioVar
  lawInvariantGaussianPortfolio --> gaussianPortfolioVar
  gaussianValueAtRisk --> gaussianVarSubadditive
  quantile --> gaussianVarSubadditive
  standardNormalCdf --> gaussianVarSubadditive
  valueAtRisk --> gaussianVarSubadditive
  gaussianQuantile --> gaussianVarSubadditive
  emm --> generalAttainableClaim
  noArbitrage --> generalAttainableClaim
  dmwMultiAsset --> generalAttainableClaim
  integralOperator --> generalSemimartingaleIntegral
  localMartingale --> generalSemimartingaleIntegral
  localMartingaleIntegrator --> generalSemimartingaleIntegral
  quantile --> glivenkoCantelli
  monteCarloConsistency --> glivenkoCantelli
  quantileTransform --> glivenkoCantelli
  dcfDiscountDenominator --> gordonGrowthTransversality
  dcfFiniteContinuation --> gordonGrowthTransversality
  generalizedPareto --> gpdMeanExcess
  quantile --> gpdMeanExcess
  quantileTransform --> gpdMeanExcess
  emm --> gridReplication
  market --> gridReplication
  pricingFunctional --> gridReplication
  pricingMeasure --> gridReplication
  martingaleTransform --> gridReplication
  hestonAffineIntercept --> hestonPde
  hestonTransform --> hestonPde
  viscositySolution --> hjbViscosityComparison
  ishiiLemma --> hjbViscosityComparison
  integralOperator --> holdingGainsJumps
  localMartingale --> holdingGainsJumps
  market --> holdingGainsJumps
  localMartingaleIntegrator --> holdingGainsJumps
  bondDuration --> immunizationMarketPrice
  contract --> immunizationMarketPrice
  contractValue --> immunizationMarketPrice
  market --> immunizationMarketPrice
  pricingFunctional --> immunizationMarketPrice
  bondImmunization --> immunizationMarketPrice
  blackScholesLaw --> impliedVolLargeStrike
  callTransform --> impliedVolLargeStrike
  contract --> impliedVolLargeStrike
  contractValue --> impliedVolLargeStrike
  market --> impliedVolLargeStrike
  pricingFunctional --> impliedVolLargeStrike
  pricingMeasure --> impliedVolLargeStrike
  standardNormalCdf --> impliedVolLargeStrike
  standardNormalCdf --> impliedVolNewton
  impliedVolExistence --> impliedVolNewton
  contract --> interestRateParity
  contractValue --> interestRateParity
  fxForward --> interestRateParity
  market --> interestRateParity
  pricingFunctional --> interestRateParity
  compensator --> jumpCompensator
  localMartingale --> jumpCompensator
  poissonRandomMeasure --> jumpCompensator
  callTransform --> jumpDiffusionIncompleteness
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
  emm --> kyleEquilibrium
  market --> kyleEquilibrium
  pricingMeasure --> kyleEquilibrium
  lambdaValueAtRisk --> lambdaVarConstantLevel
  quantile --> lambdaVarConstantLevel
  valueAtRisk --> lambdaVarConstantLevel
  brownianMotion --> lawIteratedLogarithm
  standardNormalCdf --> lawIteratedLogarithm
  reflectionPrinciple --> lawIteratedLogarithm
  brownianFamily --> levyCharacterizationFamily
  brownianMotion --> levyCharacterizationFamily
  filteredBrownianMotion --> levyCharacterizationFamily
  localMartingale --> levyCharacterizationFamily
  levyCharacterization --> levyCharacterizationFamily
  simpleForwardRate --> lmmForwardMartingale
  forwardMeasure --> lmmForwardMartingale
  localMartingale --> localMartingaleIffZeroDrift
  finiteVariationLocalMartingale --> localMartingaleIffZeroDrift
  coherentRiskMeasure --> logUtilityAcceptance
  expectedUtility --> logUtilityAcceptance
  contract --> lpPositionPrice
  contractValue --> lpPositionPrice
  market --> lpPositionPrice
  pricingFunctional --> lpPositionPrice
  v3PositionValue --> lpPositionPrice
  contract --> marginalUtilityIsSdf
  contractValue --> marginalUtilityIsSdf
  market --> marginalUtilityIsSdf
  pricingFunctional --> marginalUtilityIsSdf
  pricingMeasure --> marginalUtilityIsSdf
  utilityStatePriceDensity --> marginalUtilityIsSdf
  bivariateNormal --> margrabe
  blackScholesLaw --> margrabe
  bsCallPrice --> margrabe
  contract --> margrabe
  contractValue --> margrabe
  standardNormalCdf --> margrabe
  esscherTilt --> margrabe
  callTransform --> marketCallPriceNormalized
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
  emm --> marketFtap
  market --> marketFtap
  noArbitrage --> marketFtap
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
  marketBeta --> marketSdfCapm
  pricingFunctional --> marketSdfCapm
  pricingMeasure --> marketSdfCapm
  sdfCapmHansenJagannathan --> marketSdfCapm
  localMartingale --> marketStaticCalibration
  market --> marketStaticCalibration
  pricingFunctional --> marketStaticCalibration
  pricingMeasure --> marketStaticCalibration
  krepsYan --> marketStaticCalibration
  callTransform --> martingaleTransportDuality
  convexOrder --> martingaleTransportDuality
  strassenMartingaleKernel --> martingaleTransportDuality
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
  market --> numeraireInvariance
  pricingMeasure --> numeraireInvariance
  changeOfNumeraire --> numeraireInvariance
  quantile --> oneFactorCopulaDefault
  standardNormalCdf --> oneFactorCopulaDefault
  bernoulliMixture --> oneFactorCopulaDefault
  quantileTransform --> oneFactorCopulaDefault
  compoundPoissonWald --> panjerMean
  panjerRecursion --> panjerMean
  arrivalCount --> poissonProcessFromWaitingTimes
  poissonProcess --> poissonProcessFromWaitingTimes
  poissonInterarrivalIid --> poissonProcessFromWaitingTimes
  integralOperator --> productRuleJumps
  quadraticCovariation --> productRuleJumps
  integralOperator --> quadraticCovariation
  quadraticCovariation --> quadraticCovariation
  brownianMotion --> quadraticVariation
  filteredBrownianMotion --> quadraticVariation
  convexOrder --> rawFiltrationMimickingMartingale
  markovMartingale --> rawFiltrationMimickingMartingale
  strassenMartingaleKernel --> rawFiltrationMimickingMartingale
  market --> revealedMarket
  pricingMeasure --> revealedMarket
  revealed --> revealedMarket
  coherentRiskMeasure --> riskMeasureFamilies
  convexRiskMeasure --> riskMeasureFamilies
  quantile --> riskMeasureFamilies
  standardNormalCdf --> riskMeasureFamilies
  entropicRiskCertaintyEquivalent --> riskMeasureFamilies
  upperSemianalytic --> robustDynamicProgrammingStep
  analyticSelection --> robustDynamicProgrammingStep
  entropicRiskCertaintyEquivalent --> ruinBoundEntropic
  exponentialRuinBound --> ruinBoundEntropic
  arrivalCount --> ruinGeometricSum
  poissonProcess --> ruinGeometricSum
  poissonInterarrivalIid --> ruinGeometricSum
  emm --> secondFtap
  noArbitrage --> secondFtap
  firstFtap --> secondFtap
  martingaleTransform --> secondFtap
  emm --> secondFtapConverse
  noArbitrage --> secondFtapConverse
  dmwMultiAsset --> secondFtapConverse
  martingaleTransform --> secondFtapConverse
  calibratedMartingaleMeasures --> semistaticNoArbitrage
  emm --> semistaticNoArbitrage
  semistaticStrategy --> semistaticNoArbitrage
  martingaleTransform --> semistaticNoArbitrage
  copulaOfVector --> sklar
  quantile --> sklar
  quantileTransform --> sklar
  copula --> sklarGeneral
  quantile --> sklarGeneral
  quantileTransform --> sklarGeneral
  contract --> staticReplication
  contractValue --> staticReplication
  market --> staticReplication
  pricingFunctional --> staticReplication
  brownianMotion --> strongMarkov
  filteredBrownianMotion --> strongMarkov
  rawSvi --> sviDurrlemanCallConvexity
  standardNormalCdf --> sviDurrlemanCallConvexity
  sviDurrlemanFunction --> sviDurrlemanCallConvexity
  rawSvi --> sviPolynomialSignCertificate
  sviDurrlemanFunction --> sviPolynomialSignCertificate
  sviPositiveVariance --> sviPolynomialSignCertificate
  markowitzLagrangian --> tangentPortfolioEfficient
  quantile --> varDualBound
  valueAtRisk --> varDualBound
  quantile --> varNotSubadditive
  valueAtRisk --> varNotSubadditive
  brownianMotion --> vasicekMarket
  brownianNaturalFiltration --> vasicekMarket
  market --> vasicekMarket
  pricingMeasure --> vasicekMarket
  vasicekBondCoefficient --> vasicekMarket
  wienerIntegral --> vasicekMarket
  brownianMotion --> vasicekPriceSolvesPde
  brownianNaturalFiltration --> vasicekPriceSolvesPde
  contract --> vasicekPriceSolvesPde
  contractValue --> vasicekPriceSolvesPde
  market --> vasicekPriceSolvesPde
  pricingFunctional --> vasicekPriceSolvesPde
  vasicekBondCoefficient --> vasicekPriceSolvesPde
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
  brownianMotion --> hjmModel
  brownianNaturalFiltration --> hjmModel
  filteredBrownianMotion --> hjmModel
  fullHorizonItoIntegral --> hjmModel
  filteredBrownianMotion --> itoIntegralClm
  fullHorizonItoIntegral --> itoIntegralClm
  exDividendPrice --> netExDividendValue
  market --> netExDividendValue
  calibratedMartingaleMeasures --> spxVixPotentials
  entropyProjection --> spxVixPotentials
  modelFreeVariance --> spxVixPotentials
  emeryTopology --> stochasticIntegralGeneral
  integralOperator --> stochasticIntegralGeneral
  generalSemimartingaleIntegral --> stochasticIntegralGeneral
  americanPrice --> americanPutOptimalExercise
  americanPutValue --> americanPutOptimalExercise
  brownianMotion --> americanPutOptimalExercise
  contract --> americanPutOptimalExercise
  contractValue --> americanPutOptimalExercise
  filteredBrownianMotion --> americanPutOptimalExercise
  market --> americanPutOptimalExercise
  pricingMeasure --> americanPutOptimalExercise
  snellEnvelope --> americanPutOptimalExercise
  stoppingRule --> americanPutOptimalExercise
  bermudanApproximation --> americanPutOptimalExercise
  exponentialMartingaleIndependentIncrements --> americanPutOptimalExercise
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
  coinFlipMeasure --> binomialAmericanHedge
  crrRiskNeutralProbability --> binomialAmericanHedge
  emm --> binomialAmericanHedge
  snellEnvelope --> binomialAmericanHedge
  statePricePricing --> binomialAmericanHedge
  binomialAmericanMarket --> binomialAmericanHedge
  binomialRepresentation --> binomialAmericanHedge
  completeMarketScheduledExerciseHedge --> binomialAmericanHedge
  martingaleTransform --> binomialAmericanHedge
  productPathConditioning --> binomialAmericanHedge
  calibratedMartingaleMeasures --> boundedSemistaticSuperhedging
  emm --> boundedSemistaticSuperhedging
  boundedSemistaticFtap --> boundedSemistaticSuperhedging
  localMartingale --> burkholderDavisGundy
  continuousMartingaleBracket --> burkholderDavisGundy
  doobMaximalInequality --> burkholderDavisGundy
  contract --> callTimeValueLocalTime
  contractValue --> callTimeValueLocalTime
  integralOperator --> callTimeValueLocalTime
  localMartingale --> callTimeValueLocalTime
  localTime --> callTimeValueLocalTime
  market --> callTimeValueLocalTime
  pricingFunctional --> callTimeValueLocalTime
  pricingMeasure --> callTimeValueLocalTime
  jumpIntegralLocalMartingale --> callTimeValueLocalTime
  localMartingaleIntegrator --> callTimeValueLocalTime
  marketCallSurface --> callTimeValueLocalTime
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
  coherentRiskMeasure --> coherentRiskContributions
  convexRiskMeasure --> coherentRiskContributions
  alexandrov --> coherentRiskContributions
  coherentRiskRepresentation --> coherentRiskContributions
  integralOperator --> compensatedPoissonStochasticIntegral
  poissonRandomMeasure --> compensatedPoissonStochasticIntegral
  compensatedPoissonIntegral --> compensatedPoissonStochasticIntegral
  generalSemimartingaleIntegral --> compensatedPoissonStochasticIntegral
  emm --> continuousGridCompleteness
  localMartingale --> continuousGridCompleteness
  market --> continuousGridCompleteness
  nflvr --> continuousGridCompleteness
  noArbitrage --> continuousGridCompleteness
  pricingMeasure --> continuousGridCompleteness
  continuousNflvr --> continuousGridCompleteness
  dmwMultiAsset --> continuousGridCompleteness
  martingaleTransform --> continuousGridCompleteness
  secondFtapConverse --> continuousGridCompleteness
  admissibleGain --> continuousPriceInterval
  boundedReplication --> continuousPriceInterval
  localMartingale --> continuousPriceInterval
  nflvr --> continuousPriceInterval
  continuousNflvr --> continuousPriceInterval
  krepsYan --> continuousPriceInterval
  admissibleGain --> continuousSecondFtap
  boundedReplication --> continuousSecondFtap
  localMartingale --> continuousSecondFtap
  nflvr --> continuousSecondFtap
  continuousNflvr --> continuousSecondFtap
  krepsYan --> continuousSecondFtap
  localMartingale --> continuousSuperhedging
  nflvr --> continuousSuperhedging
  continuousNflvr --> continuousSuperhedging
  krepsYan --> continuousSuperhedging
  dcfDiscountDenominator --> dcfFundamentalLimit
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
  emm --> discreteExponentialHedgeDuality
  hedgedEntropicRisk --> discreteExponentialHedgeDuality
  entropicGibbsGap --> discreteExponentialHedgeDuality
  martingaleTransform --> discreteExponentialHedgeDuality
  emm --> dynamicSuperhedging
  noArbitrage --> dynamicSuperhedging
  discreteSuperhedgingDuality --> dynamicSuperhedging
  martingaleTransform --> dynamicSuperhedging
  lundbergAdjustmentCoefficient --> embeddedRuinBound
  ruinBoundEntropic --> embeddedRuinBound
  emeryTopology --> emeryComplete
  generalSemimartingaleIntegral --> emeryComplete
  glivenkoCantelli --> empiricalCdfStrongLaw
  convexRiskRepresentation --> entropicLeastPenalty
  entropicGibbsGap --> entropicLeastPenalty
  entropyProjection --> entropyMomentConstraints
  csiszarInequality --> entropyMomentConstraints
  entropyProjection --> entropyMomentConstraints
  callTransform --> esConvexOrder
  convexOrder --> esConvexOrder
  expectedShortfall --> esConvexOrder
  quantile --> esConvexOrder
  valueAtRisk --> esConvexOrder
  quantileTransform --> esConvexOrder
  quantile --> eulerAllocation
  riskContribution --> eulerAllocation
  valueAtRisk --> eulerAllocation
  gaussianPortfolioVar --> eulerAllocation
  callTransform --> expectedShortfallCoherent
  coherentRiskMeasure --> expectedShortfallCoherent
  convexRiskMeasure --> expectedShortfallCoherent
  expectedShortfall --> expectedShortfallCoherent
  lawInvariant --> expectedShortfallCoherent
  quantile --> expectedShortfallCoherent
  valueAtRisk --> expectedShortfallCoherent
  quantileTransform --> expectedShortfallCoherent
  callTransform --> expectedShortfallDensities
  expectedShortfall --> expectedShortfallDensities
  quantile --> expectedShortfallDensities
  riskRepresentingDensities --> expectedShortfallDensities
  valueAtRisk --> expectedShortfallDensities
  quantileTransform --> expectedShortfallDensities
  callTransform --> expectedShortfallDual
  expectedShortfall --> expectedShortfallDual
  quantile --> expectedShortfallDual
  valueAtRisk --> expectedShortfallDual
  quantileTransform --> expectedShortfallDual
  callTransform --> expectedShortfallMeanEquality
  expectedShortfall --> expectedShortfallMeanEquality
  quantile --> expectedShortfallMeanEquality
  valueAtRisk --> expectedShortfallMeanEquality
  quantileTransform --> expectedShortfallMeanEquality
  callTransform --> expectedShortfallNotElicitable
  expectedShortfall --> expectedShortfallNotElicitable
  quantile --> expectedShortfallNotElicitable
  valueAtRisk --> expectedShortfallNotElicitable
  quantileTransform --> expectedShortfallNotElicitable
  callTransform --> expectileMeanShortfall
  expectedShortfall --> expectileMeanShortfall
  quantile --> expectileMeanShortfall
  valueAtRisk --> expectileMeanShortfall
  quantileTransform --> expectileMeanShortfall
  expectedUtility --> exponentialIndifferenceEquation
  hedgedEntropicRisk --> exponentialIndifferenceEquation
  attainableWealth --> finiteDynamicLogOptimalFtap
  emm --> finiteDynamicLogOptimalFtap
  expectedUtility --> finiteDynamicLogOptimalFtap
  finiteGainPricing --> finiteDynamicLogOptimalFtap
  noArbitrage --> finiteDynamicLogOptimalFtap
  dmwFtap --> finiteDynamicLogOptimalFtap
  expectedUtilityIntegral --> finiteDynamicLogOptimalFtap
  finiteLogOptimalWealth --> finiteDynamicLogOptimalFtap
  finiteUtilityMarginalPricing --> finiteDynamicLogOptimalFtap
  martingaleTransform --> finiteDynamicLogOptimalFtap
  stiemke --> finiteDynamicLogOptimalFtap
  emm --> finiteOptionalDecomposition
  noArbitrage --> finiteOptionalDecomposition
  discreteOptionalDecomposition --> finiteOptionalDecomposition
  martingaleTransform --> finiteOptionalDecomposition
  calibratedMartingaleMeasures --> finiteSemistaticEntropyFtap
  emm --> finiteSemistaticEntropyFtap
  semistaticStrategy --> finiteSemistaticEntropyFtap
  finiteQuotedFtap --> finiteSemistaticEntropyFtap
  semistaticNoArbitrage --> finiteSemistaticEntropyFtap
  attainableWealth --> finiteUtilityAffineDuality
  expectedUtility --> finiteUtilityAffineDuality
  finiteGainPricing --> finiteUtilityAffineDuality
  finiteUtilityMarginalPricing --> finiteUtilityAffineDuality
  brownianMotion --> firstPassageIncrement
  filteredBrownianMotion --> firstPassageIncrement
  standardNormalCdf --> firstPassageIncrement
  reflectionPrinciple --> firstPassageIncrement
  strongMarkov --> firstPassageIncrement
  market --> forwardMeasureMarket
  pricingMeasure --> forwardMeasureMarket
  forwardMeasure --> forwardMeasureMarket
  numeraireInvariance --> forwardMeasureMarket
  quantile --> gaussianPortfolioVarGradient
  valueAtRisk --> gaussianPortfolioVarGradient
  gaussianPortfolioVar --> gaussianPortfolioVarGradient
  bivariateNormal --> gaussianTailIndependence
  copula --> gaussianTailIndependence
  copulaOfVector --> gaussianTailIndependence
  gaussianFactorCopula --> gaussianTailIndependence
  quantile --> gaussianTailIndependence
  standardNormalCdf --> gaussianTailIndependence
  tailDependence --> gaussianTailIndependence
  glostenMilgromPosterior --> glostenMilgromQuote
  market --> glostenMilgromQuote
  pricingMeasure --> glostenMilgromQuote
  conditionalExpectationPricingMeasure --> glostenMilgromQuote
  coherentRiskMeasure --> hedgedCoherentRiskDuality
  convexRiskMeasure --> hedgedCoherentRiskDuality
  finiteGainPricing --> hedgedCoherentRiskDuality
  coherentRiskRepresentation --> hedgedCoherentRiskDuality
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
  copula --> hoeffdingCovarianceCopula
  copulaOfVector --> hoeffdingCovarianceCopula
  quantile --> hoeffdingCovarianceCopula
  hoeffdingCovariance --> hoeffdingCovarianceCopula
  quantileTransform --> hoeffdingCovarianceCopula
  sklar --> hoeffdingCovarianceCopula
  blackScholesLaw --> hullWhiteBondOption
  brownianMotion --> hullWhiteBondOption
  contract --> hullWhiteBondOption
  contractValue --> hullWhiteBondOption
  standardNormalCdf --> hullWhiteBondOption
  vasicekBondCoefficient --> hullWhiteBondOption
  wienerIntegral --> hullWhiteBondOption
  forwardMeasure --> hullWhiteBondOption
  vasicekShortRateLaw --> hullWhiteBondOption
  contract --> impermanentLoss
  contractValue --> impermanentLoss
  market --> impermanentLoss
  pricingFunctional --> impermanentLoss
  v3PositionValue --> impermanentLoss
  lpPositionPrice --> impermanentLoss
  admissibleGain --> integrableSuperhedging
  localMartingale --> integrableSuperhedging
  nflvr --> integrableSuperhedging
  continuousNflvr --> integrableSuperhedging
  krepsYan --> integrableSuperhedging
  integralOperator --> itoFormulaJumps
  pathCovariation --> itoFormulaJumps
  quadraticCovariation --> itoFormulaJumps
  pathwiseItoFormula --> itoFormulaJumps
  quadraticCovariation --> itoFormulaJumps
  filteredBrownianMotion --> itoIntegralMartingale
  fullHorizonItoIntegral --> itoIntegralMartingale
  contractValue --> jointCvaGrid
  cvaIsPrice --> jointCvaGrid
  blackScholesLaw --> jumpDiffusionFourierPrice
  contract --> jumpDiffusionFourierPrice
  contractValue --> jumpDiffusionFourierPrice
  jumpDiffusionLogReturn --> jumpDiffusionFourierPrice
  market --> jumpDiffusionFourierPrice
  pricingFunctional --> jumpDiffusionFourierPrice
  standardNormalCdf --> jumpDiffusionFourierPrice
  compoundPoissonMgf --> jumpDiffusionFourierPrice
  fourierCallPrice --> jumpDiffusionFourierPrice
  jumpDiffusionLaw --> jumpDiffusionFourierPrice
  contract --> keyRateMarketPrice
  contractValue --> keyRateMarketPrice
  market --> keyRateMarketPrice
  pricingFunctional --> keyRateMarketPrice
  keyRateDuration --> keyRateMarketPrice
  zeroCouponBondPrice --> keyRateMarketPrice
  kyleEquilibrium --> kyleEquilibriumUnique
  kyleEquilibrium --> kylePermanentImpactNoManipulation
  propagatorNoArbitrage --> kylePermanentImpactNoManipulation
  localMartingale --> localMartingaleIntegral
  continuousMartingaleBracket --> localMartingaleIntegral
  doobMaximalInequality --> localMartingaleIntegral
  finiteVariationLocalMartingale --> localMartingaleIntegral
  isometryExtension --> localMartingaleIntegral
  market --> logOptimalNumeraireOnePeriod
  pricingMeasure --> logOptimalNumeraireOnePeriod
  marginalUtilityIsSdf --> logOptimalNumeraireOnePeriod
  admissibleGain --> lowerBoundedPriceInterval
  localMartingale --> lowerBoundedPriceInterval
  nflvr --> lowerBoundedPriceInterval
  continuousNflvr --> lowerBoundedPriceInterval
  krepsYan --> lowerBoundedPriceInterval
  bsCallPrice --> margrabeNumeraire
  changeOfNumeraire --> margrabeNumeraire
  margrabe --> margrabeNumeraire
  localMartingale --> marketContinuousFtap
  market --> marketContinuousFtap
  nflvr --> marketContinuousFtap
  pricingMeasure --> marketContinuousFtap
  continuousNflvr --> marketContinuousFtap
  callTransform --> marketOfLaw
  contract --> marketOfLaw
  contractValue --> marketOfLaw
  market --> marketOfLaw
  pricingFunctional --> marketOfLaw
  pricingMeasure --> marketOfLaw
  revealed --> marketOfLaw
  stockPriceModel --> marketOfLaw
  revealedMarket --> marketOfLaw
  coherentRiskMeasure --> marketUpperPriceCoherent
  contract --> marketUpperPriceCoherent
  convexRiskMeasure --> marketUpperPriceCoherent
  market --> marketUpperPriceCoherent
  marketUpperPrice --> marketUpperPriceCoherent
  pricingMeasure --> marketUpperPriceCoherent
  callTransform --> martingaleTransportStability
  convexOrder --> martingaleTransportStability
  upperSemianalytic --> martingaleTransportStability
  analyticSelection --> martingaleTransportStability
  martingaleTransportDuality --> martingaleTransportStability
  integralOperator --> noArbitrageJumps
  localMartingale --> noArbitrageJumps
  market --> noArbitrageJumps
  holdingGainsJumps --> noArbitrageJumps
  jumpIntegralLocalMartingale --> noArbitrageJumps
  market --> oneDateMarket
  pricingMeasure --> oneDateMarket
  revealed --> oneDateMarket
  revealedMarket --> oneDateMarket
  admissibleGain --> oneLawReplication
  localMartingale --> oneLawReplication
  nflvr --> oneLawReplication
  continuousNflvr --> oneLawReplication
  krepsYan --> oneLawReplication
  finiteStationaryDistribution --> perronFrobeniusMarkov
  markovPathMeasure --> perronFrobeniusMarkov
  finiteChainVisitConvergence --> perronFrobeniusMarkov
  markovPathLaw --> perronFrobeniusMarkov
  brownianMotion --> poissonRuin
  filteredBrownianMotion --> poissonRuin
  jumpDiffusionDrivers --> poissonRuin
  jumpDiffusionLogReturn --> poissonRuin
  lundbergAdjustmentCoefficient --> poissonRuin
  poissonProcess --> poissonRuin
  compoundPoissonMgf --> poissonRuin
  exponentialMartingaleIndependentIncrements --> poissonRuin
  exponentialRuinBound --> poissonRuin
  jumpDiffusionLaw --> poissonRuin
  entropyProjection --> potentialsOptimalExponentialHedge
  hedgedEntropicRisk --> potentialsOptimalExponentialHedge
  entropicGibbsGap --> potentialsOptimalExponentialHedge
  callTransform --> quantileElicitability
  expectedShortfall --> quantileElicitability
  quantile --> quantileElicitability
  valueAtRisk --> quantileElicitability
  quantileTransform --> quantileElicitability
  conditionalLaws --> robustSnellAggregation
  robustSnellEnvelope --> robustSnellAggregation
  optionalSectionRawFiltration --> robustSnellAggregation
  robustDynamicProgrammingStep --> robustSnellAggregation
  callTransform --> rockafellarUryasev
  expectedShortfall --> rockafellarUryasev
  quantile --> rockafellarUryasev
  valueAtRisk --> rockafellarUryasev
  quantileTransform --> rockafellarUryasev
  brownianMotion --> schwartzCommodityFutures
  contract --> schwartzCommodityFutures
  contractValue --> schwartzCommodityFutures
  market --> schwartzCommodityFutures
  pricingFunctional --> schwartzCommodityFutures
  vasicekBondCoefficient --> schwartzCommodityFutures
  wienerIntegral --> schwartzCommodityFutures
  vasicekShortRateLaw --> schwartzCommodityFutures
  callTransform --> spectralStepCoherence
  coherentRiskMeasure --> spectralStepCoherence
  convexRiskMeasure --> spectralStepCoherence
  expectedShortfall --> spectralStepCoherence
  quantile --> spectralStepCoherence
  valueAtRisk --> spectralStepCoherence
  quantileTransform --> spectralStepCoherence
  callTransform --> studentTExpectedShortfall
  expectedShortfall --> studentTExpectedShortfall
  quantile --> studentTExpectedShortfall
  studentT --> studentTExpectedShortfall
  valueAtRisk --> studentTExpectedShortfall
  quantileTransform --> studentTExpectedShortfall
  copula --> studentTTailDependence
  copulaOfVector --> studentTTailDependence
  quantile --> studentTTailDependence
  studentT --> studentTTailDependence
  tailDependence --> studentTTailDependence
  quantileTransform --> studentTTailDependence
  sklar --> studentTTailDependence
  coherentRiskMeasure --> superhedgingDuality
  convexRiskMeasure --> superhedgingDuality
  finiteGainPricing --> superhedgingDuality
  superReplication --> superhedgingDuality
  coherentRiskRepresentation --> superhedgingDuality
  blackScholesLaw --> sviSigmaZeroCertificate
  bsCallPrice --> sviSigmaZeroCertificate
  contract --> sviSigmaZeroCertificate
  contractValue --> sviSigmaZeroCertificate
  rawSvi --> sviSigmaZeroCertificate
  standardNormalCdf --> sviSigmaZeroCertificate
  sviDurrlemanFunction --> sviSigmaZeroCertificate
  sviDurrlemanCallConvexity --> sviSigmaZeroCertificate
  sviPolynomialSignCertificate --> sviSigmaZeroCertificate
  emm --> unattainablePriceInterval
  generalAttainableClaim --> unattainablePriceInterval
  dcfDiscountDenominator --> valuationEquivalence
  gordonGrowthTransversality --> valuationEquivalence
  upperSemianalytic --> weakTransportDuality
  analyticSelection --> weakTransportDuality
  robustDynamicProgrammingStep --> weakTransportDuality
  callTransform --> worstCaseVarCompleteMixability
  coherentRiskMeasure --> worstCaseVarCompleteMixability
  completeMixability --> worstCaseVarCompleteMixability
  convexRiskMeasure --> worstCaseVarCompleteMixability
  expectedShortfall --> worstCaseVarCompleteMixability
  quantile --> worstCaseVarCompleteMixability
  valueAtRisk --> worstCaseVarCompleteMixability
  quantileTransform --> worstCaseVarCompleteMixability
  filteredBrownianMotion --> localItoPathwiseSquareIntegrable
  itoIntegralClm --> localItoPathwiseSquareIntegrable
  simpleItoIntegral --> localItoPathwiseSquareIntegrable
  spxVixPotentials --> spxVixCalibratingWeights
  weakTransportDuality --> adaptedWassersteinHedging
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
  krepsYan --> admissibleReplication
  americanPutValue --> americanPutDominatesEuropean
  brownianMotion --> americanPutDominatesEuropean
  brownianNaturalFiltration --> americanPutDominatesEuropean
  continuousDoleansExponential --> americanPutDominatesEuropean
  contract --> americanPutDominatesEuropean
  contractValue --> americanPutDominatesEuropean
  filteredBrownianMotion --> americanPutDominatesEuropean
  fullHorizonItoIntegral --> americanPutDominatesEuropean
  gbm --> americanPutDominatesEuropean
  itoIntegralClm --> americanPutDominatesEuropean
  market --> americanPutDominatesEuropean
  pricingFunctional --> americanPutDominatesEuropean
  stoppingRule --> americanPutDominatesEuropean
  emeryTopology --> anselStricker
  integralOperator --> anselStricker
  localMartingale --> anselStricker
  sigmaMartingale --> anselStricker
  stochasticIntegralGeneral --> anselStricker
  jumpIntegralLocalMartingale --> anselStricker
  localMartingaleIntegrator --> anselStricker
  brownianMotion --> bracketCompensator
  filteredBrownianMotion --> bracketCompensator
  fullHorizonItoIntegral --> bracketCompensator
  itoIntegralClm --> bracketCompensator
  simpleItoIntegral --> bracketCompensator
  isometryExtension --> bracketCompensator
  brownianFamily --> brownianUnhedgeableClaim
  brownianMotion --> brownianUnhedgeableClaim
  brownianNaturalFiltration --> brownianUnhedgeableClaim
  filteredBrownianMotion --> brownianUnhedgeableClaim
  fullHorizonItoIntegral --> brownianUnhedgeableClaim
  itoIntegralClm --> brownianUnhedgeableClaim
  simpleItoIntegral --> brownianUnhedgeableClaim
  isometryExtension --> brownianUnhedgeableClaim
  entropyProjection --> calibrationIntegrablePotentials
  csiszarInequality --> calibrationIntegrablePotentials
  entropyMomentConstraints --> calibrationIntegrablePotentials
  separatedPotentialsClosed --> calibrationIntegrablePotentials
  exDividendPrice --> cashflowCutoffRecursion
  market --> cashflowCutoffRecursion
  cashflowDeflatedGains --> cashflowCutoffRecursion
  callTransform --> comonotoneWorstCase
  copula --> comonotoneWorstCase
  expectedShortfall --> comonotoneWorstCase
  quantile --> comonotoneWorstCase
  standardNormalCdf --> comonotoneWorstCase
  valueAtRisk --> comonotoneWorstCase
  expectedShortfallCoherent --> comonotoneWorstCase
  quantileTransform --> comonotoneWorstCase
  exDividendPrice --> contractExposureScenarioVersion
  market --> contractExposureScenarioVersion
  netExDividendValue --> contractExposureScenarioVersion
  quantile --> contractExposureScenarioVersion
  valueAtRisk --> contractExposureScenarioVersion
  dcfDiscountDenominator --> dcfFundamentalContinuation
  dcfFundamentalDeflatedValue --> dcfFundamentalContinuation
  dcfFiniteContinuation --> dcfFundamentalContinuation
  dcfFundamentalLimit --> dcfFundamentalContinuation
  dcfDiscountDenominator --> dcfFundamentalRecursion
  dcfFundamentalDeflatedValue --> dcfFundamentalRecursion
  dcfFiniteContinuation --> dcfFundamentalRecursion
  dcfFundamentalLimit --> dcfFundamentalRecursion
  contract --> dcfScheduleExDividend
  dcfDiscountDenominator --> dcfScheduleExDividend
  emm --> dcfScheduleExDividend
  exDividendPrice --> dcfScheduleExDividend
  market --> dcfScheduleExDividend
  pricingMeasure --> dcfScheduleExDividend
  cashflowDeflatedGains --> dcfScheduleExDividend
  dcfMarketPriceAt --> dcfScheduleExDividend
  integralOperator --> deltaHedgeJumps
  localMartingale --> deltaHedgeJumps
  market --> deltaHedgeJumps
  pathCovariation --> deltaHedgeJumps
  quadraticCovariation --> deltaHedgeJumps
  holdingGainsJumps --> deltaHedgeJumps
  itoFormulaJumps --> deltaHedgeJumps
  quadraticCovariation --> deltaHedgeJumps
  emm --> dynamicMarketGridSuperhedging
  market --> dynamicMarketGridSuperhedging
  marketUpperPrice --> dynamicMarketGridSuperhedging
  noArbitrage --> dynamicMarketGridSuperhedging
  pricingFunctional --> dynamicMarketGridSuperhedging
  pricingMeasure --> dynamicMarketGridSuperhedging
  dmwFtap --> dynamicMarketGridSuperhedging
  dynamicSuperhedging --> dynamicMarketGridSuperhedging
  emm --> dynamicSuperhedgeAttainment
  noArbitrage --> dynamicSuperhedgeAttainment
  discreteSuperhedgingDuality --> dynamicSuperhedgeAttainment
  dynamicSuperhedging --> dynamicSuperhedgeAttainment
  martingaleTransform --> dynamicSuperhedgeAttainment
  callTransform --> esContinuityFromBelow
  coherentRiskMeasure --> esContinuityFromBelow
  convexRiskMeasure --> esContinuityFromBelow
  expectedShortfall --> esContinuityFromBelow
  fatouProperty --> esContinuityFromBelow
  quantile --> esContinuityFromBelow
  riskRepresentingDensities --> esContinuityFromBelow
  valueAtRisk --> esContinuityFromBelow
  delbaenRepresentation --> esContinuityFromBelow
  expectedShortfallDensities --> esContinuityFromBelow
  expectedShortfallDual --> esContinuityFromBelow
  quantileTransform --> esContinuityFromBelow
  callTransform --> expectedShortfallPerfectHedge
  expectedShortfall --> expectedShortfallPerfectHedge
  portfolioVariance --> expectedShortfallPerfectHedge
  quantile --> expectedShortfallPerfectHedge
  valueAtRisk --> expectedShortfallPerfectHedge
  expectedShortfallMeanEquality --> expectedShortfallPerfectHedge
  quantileTransform --> expectedShortfallPerfectHedge
  hedgedEntropicRisk --> exponentialHedgeAttained
  entropicGibbsGap --> exponentialHedgeAttained
  entropyMomentConstraints --> exponentialHedgeAttained
  boundedReplication --> extremeLawUniqueness
  localMartingale --> extremeLawUniqueness
  nflvr --> extremeLawUniqueness
  continuousNflvr --> extremeLawUniqueness
  continuousSecondFtap --> extremeLawUniqueness
  extremeLocalMartingale --> extremeLawUniqueness
  krepsYan --> extremeLawUniqueness
  contract --> finiteCompleteSuperhedging
  contractValue --> finiteCompleteSuperhedging
  market --> finiteCompleteSuperhedging
  pricingFunctional --> finiteCompleteSuperhedging
  pricingMeasure --> finiteCompleteSuperhedging
  statePricePricing --> finiteCompleteSuperhedging
  superReplication --> finiteCompleteSuperhedging
  superhedgingDuality --> finiteCompleteSuperhedging
  superhedgingPriceLowerBound --> finiteCompleteSuperhedging
  attainableWealth --> finiteDynamicLogNumeraire
  emm --> finiteDynamicLogNumeraire
  expectedUtility --> finiteDynamicLogNumeraire
  finiteGainPricing --> finiteDynamicLogNumeraire
  changeOfNumeraire --> finiteDynamicLogNumeraire
  expectedUtilityIntegral --> finiteDynamicLogNumeraire
  finiteDynamicLogOptimalFtap --> finiteDynamicLogNumeraire
  finiteUtilityMarginalPricing --> finiteDynamicLogNumeraire
  martingaleTransform --> finiteDynamicLogNumeraire
  attainableWealth --> finiteSemistaticSuperhedging
  calibratedMartingaleMeasures --> finiteSemistaticSuperhedging
  coherentRiskMeasure --> finiteSemistaticSuperhedging
  convexRiskMeasure --> finiteSemistaticSuperhedging
  emm --> finiteSemistaticSuperhedging
  finiteGainPricing --> finiteSemistaticSuperhedging
  semistaticStrategy --> finiteSemistaticSuperhedging
  coherentRiskRepresentation --> finiteSemistaticSuperhedging
  finiteSemistaticEntropyFtap --> finiteSemistaticSuperhedging
  martingaleTransform --> finiteSemistaticSuperhedging
  superhedgingDuality --> finiteSemistaticSuperhedging
  callTransform --> fisslerZiegel
  expectedShortfall --> fisslerZiegel
  quantile --> fisslerZiegel
  valueAtRisk --> fisslerZiegel
  quantileElicitability --> fisslerZiegel
  quantileTransform --> fisslerZiegel
  contract --> fundedHedgeGrid
  emm --> fundedHedgeGrid
  exDividendPrice --> fundedHedgeGrid
  market --> fundedHedgeGrid
  pricingFunctional --> fundedHedgeGrid
  pricingMeasure --> fundedHedgeGrid
  cashflowDeflatedGains --> fundedHedgeGrid
  martingaleTransform --> fundedHedgeGrid
  callTransform --> gaussianExpectedShortfall
  expectedShortfall --> gaussianExpectedShortfall
  gaussianExpectedShortfall --> gaussianExpectedShortfall
  gaussianValueAtRisk --> gaussianExpectedShortfall
  quantile --> gaussianExpectedShortfall
  standardNormalCdf --> gaussianExpectedShortfall
  valueAtRisk --> gaussianExpectedShortfall
  gaussianQuantile --> gaussianExpectedShortfall
  quantileTransform --> gaussianExpectedShortfall
  rockafellarUryasev --> gaussianExpectedShortfall
  brownianMotion --> girsanovBrownianCharacterisation
  continuousDoleansExponential --> girsanovBrownianCharacterisation
  filteredBrownianMotion --> girsanovBrownianCharacterisation
  fullHorizonItoIntegral --> girsanovBrownianCharacterisation
  itoIntegralClm --> girsanovBrownianCharacterisation
  brownianMotion --> girsanovContinuousEmm
  continuousDoleansExponential --> girsanovContinuousEmm
  emm --> girsanovContinuousEmm
  filteredBrownianMotion --> girsanovContinuousEmm
  fullHorizonItoIntegral --> girsanovContinuousEmm
  itoIntegralClm --> girsanovContinuousEmm
  callTransform --> hedgedExpectedShortfall
  coherentRiskMeasure --> hedgedExpectedShortfall
  convexRiskMeasure --> hedgedExpectedShortfall
  expectedShortfall --> hedgedExpectedShortfall
  finiteGainPricing --> hedgedExpectedShortfall
  quantile --> hedgedExpectedShortfall
  valueAtRisk --> hedgedExpectedShortfall
  expectedShortfallCoherent --> hedgedExpectedShortfall
  hedgedCoherentRiskDuality --> hedgedExpectedShortfall
  quantileTransform --> hedgedExpectedShortfall
  brownianMotion --> hjmAffineModels
  brownianNaturalFiltration --> hjmAffineModels
  filteredBrownianMotion --> hjmAffineModels
  fullHorizonItoIntegral --> hjmAffineModels
  hjmModel --> hjmAffineModels
  itoIntegralClm --> hjmAffineModels
  simpleItoIntegral --> hjmAffineModels
  vasicekBondCoefficient --> hjmAffineModels
  wienerIntegral --> hjmAffineModels
  isometryExtension --> hjmAffineModels
  zeroCouponBondPrice --> hjmAffineModels
  brownianMotion --> hoLeeHjm
  brownianNaturalFiltration --> hoLeeHjm
  filteredBrownianMotion --> hoLeeHjm
  fullHorizonItoIntegral --> hoLeeHjm
  hjmModel --> hoLeeHjm
  itoIntegralClm --> hoLeeHjm
  market --> insuredMarket
  pricingMeasure --> insuredMarket
  oneDateMarket --> insuredMarket
  localMartingale --> integralGainsNoArbitrage
  market --> integralGainsNoArbitrage
  continuousMartingaleBracket --> integralGainsNoArbitrage
  doobMaximalInequality --> integralGainsNoArbitrage
  finiteVariationLocalMartingale --> integralGainsNoArbitrage
  localMartingaleIntegral --> integralGainsNoArbitrage
  integralOperator --> itoFormulaContinuousSemimartingales
  localMartingale --> itoFormulaContinuousSemimartingales
  pathCovariation --> itoFormulaContinuousSemimartingales
  quadraticCovariation --> itoFormulaContinuousSemimartingales
  generalSemimartingaleIntegral --> itoFormulaContinuousSemimartingales
  itoFormulaJumps --> itoFormulaContinuousSemimartingales
  localMartingaleIntegrator --> itoFormulaContinuousSemimartingales
  quadraticCovariation --> itoFormulaContinuousSemimartingales
  brownianFamily --> itoFormulaFamilyRandomStart
  brownianMotion --> itoFormulaFamilyRandomStart
  filteredBrownianMotion --> itoFormulaFamilyRandomStart
  fullHorizonItoIntegral --> itoFormulaFamilyRandomStart
  itoIntegralClm --> itoFormulaFamilyRandomStart
  simpleItoIntegral --> itoFormulaFamilyRandomStart
  isometryExtension --> itoFormulaFamilyRandomStart
  brownianMotion --> jamshidianSwaption
  contract --> jamshidianSwaption
  contractValue --> jamshidianSwaption
  vasicekBondCoefficient --> jamshidianSwaption
  wienerIntegral --> jamshidianSwaption
  hullWhiteBondOption --> jamshidianSwaption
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
  kyleEquilibriumUnique --> kyleSequential
  quantile --> largePortfolioLimit
  standardNormalCdf --> largePortfolioLimit
  empiricalCdfStrongLaw --> largePortfolioLimit
  arrivalCount --> lundbergRuinBound
  lundbergAdjustmentCoefficient --> lundbergRuinBound
  embeddedRuinBound --> lundbergRuinBound
  brownianFamily --> malliavinItoDuality
  brownianMotion --> malliavinItoDuality
  brownianNaturalFiltration --> malliavinItoDuality
  filteredBrownianMotion --> malliavinItoDuality
  fullHorizonItoIntegral --> malliavinItoDuality
  itoIntegralClm --> malliavinItoDuality
  malliavinDerivative --> malliavinItoDuality
  simpleItoIntegral --> malliavinItoDuality
  isometryExtension --> malliavinItoDuality
  admissibleGain --> marketContinuousSecondFtap
  boundedReplication --> marketContinuousSecondFtap
  localMartingale --> marketContinuousSecondFtap
  market --> marketContinuousSecondFtap
  nflvr --> marketContinuousSecondFtap
  pricingMeasure --> marketContinuousSecondFtap
  continuousNflvr --> marketContinuousSecondFtap
  continuousSecondFtap --> marketContinuousSecondFtap
  krepsYan --> marketContinuousSecondFtap
  contract --> marketGridSuperhedging
  contractValue --> marketGridSuperhedging
  emm --> marketGridSuperhedging
  market --> marketGridSuperhedging
  marketUpperPrice --> marketGridSuperhedging
  noArbitrage --> marketGridSuperhedging
  pricingFunctional --> marketGridSuperhedging
  pricingMeasure --> marketGridSuperhedging
  superReplication --> marketGridSuperhedging
  dmwFtap --> marketGridSuperhedging
  superhedgingDuality --> marketGridSuperhedging
  superhedgingPriceLowerBound --> marketGridSuperhedging
  contractValue --> nettedFirstToDefaultCloseout
  exDividendPrice --> nettedFirstToDefaultCloseout
  market --> nettedFirstToDefaultCloseout
  netExDividendValue --> nettedFirstToDefaultCloseout
  jointCvaGrid --> nettedFirstToDefaultCloseout
  exDividendPrice --> nettingExposure
  market --> nettingExposure
  netExDividendValue --> nettingExposure
  brownianMotion --> physicalMeasurePricing
  continuousDoleansExponential --> physicalMeasurePricing
  contract --> physicalMeasurePricing
  contractValue --> physicalMeasurePricing
  filteredBrownianMotion --> physicalMeasurePricing
  gbm --> physicalMeasurePricing
  itoIntegralClm --> physicalMeasurePricing
  blackScholesLaw --> piterbargCounterexample
  callTransform --> piterbargCounterexample
  contract --> piterbargCounterexample
  contractValue --> piterbargCounterexample
  expMomentIndex --> piterbargCounterexample
  market --> piterbargCounterexample
  pricingFunctional --> piterbargCounterexample
  pricingMeasure --> piterbargCounterexample
  standardNormalCdf --> piterbargCounterexample
  stockPriceModel --> piterbargCounterexample
  expMomentAgree --> piterbargCounterexample
  impliedVolExistence --> piterbargCounterexample
  impliedVolLargeStrike --> piterbargCounterexample
  marketOfLaw --> piterbargCounterexample
  blackScholesLaw --> piterbargCriterion
  callTransform --> piterbargCriterion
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
  marketOfLaw --> piterbargCriterion
  brownianMotion --> reflectedOuHalfNormal
  brownianNaturalFiltration --> reflectedOuHalfNormal
  filteredBrownianMotion --> reflectedOuHalfNormal
  fullHorizonItoIntegral --> reflectedOuHalfNormal
  itoIntegralClm --> reflectedOuHalfNormal
  wienerIntegral --> reflectedOuHalfNormal
  isometryExtension --> reflectedOuHalfNormal
  reflectionPrinciple --> reflectedOuHalfNormal
  americanPrice --> robustAmericanPrice
  conditionalLaws --> robustAmericanPrice
  contract --> robustAmericanPrice
  contractValue --> robustAmericanPrice
  market --> robustAmericanPrice
  robustSnellEnvelope --> robustAmericanPrice
  stoppingRule --> robustAmericanPrice
  robustSnellAggregation --> robustAmericanPrice
  localMartingale --> semimartingaleIntegral
  continuousMartingaleBracket --> semimartingaleIntegral
  doobMaximalInequality --> semimartingaleIntegral
  finiteVariationLocalMartingale --> semimartingaleIntegral
  localMartingaleIntegral --> semimartingaleIntegral
  integralOperator --> semimartingaleSmoothImage
  localMartingale --> semimartingaleSmoothImage
  pathCovariation --> semimartingaleSmoothImage
  quadraticCovariation --> semimartingaleSmoothImage
  generalSemimartingaleIntegral --> semimartingaleSmoothImage
  itoFormulaJumps --> semimartingaleSmoothImage
  jumpIntegralLocalMartingale --> semimartingaleSmoothImage
  localMartingaleIntegrator --> semimartingaleSmoothImage
  quadraticCovariation --> semimartingaleSmoothImage
  callTransform --> smileNoArbitrage
  contract --> smileNoArbitrage
  contractValue --> smileNoArbitrage
  market --> smileNoArbitrage
  pricingFunctional --> smileNoArbitrage
  pricingMeasure --> smileNoArbitrage
  oneDateMarket --> smileNoArbitrage
  entropyProjection --> spxVixPotentialsCharacterisation
  spxVixPotentials --> spxVixPotentialsCharacterisation
  csiszarInequality --> spxVixPotentialsCharacterisation
  entropyMomentConstraints --> spxVixPotentialsCharacterisation
  entropyProjection --> spxVixPotentialsCharacterisation
  separatedPotentialsClosed --> spxVixPotentialsCharacterisation
  integralOperator --> stochasticExponentialEquation
  pathCovariation --> stochasticExponentialEquation
  quadraticCovariation --> stochasticExponentialEquation
  stochasticExponential --> stochasticExponentialEquation
  itoFormulaJumps --> stochasticExponentialEquation
  productRuleJumps --> stochasticExponentialEquation
  quadraticCovariation --> stochasticExponentialEquation
  brownianMotion --> stochasticFubini
  filteredBrownianMotion --> stochasticFubini
  fullHorizonItoIntegral --> stochasticFubini
  itoIntegralClm --> stochasticFubini
  isometryExtension --> stochasticFubini
  brownianMotion --> stochasticFubiniProcess
  filteredBrownianMotion --> stochasticFubiniProcess
  fullHorizonItoIntegral --> stochasticFubiniProcess
  itoIntegralClm --> stochasticFubiniProcess
  simpleItoIntegral --> stochasticFubiniProcess
  doobMaximalInequality --> stochasticFubiniProcess
  isometryExtension --> stochasticFubiniProcess
  blackScholesLaw --> sviTailCondition
  bsCallPrice --> sviTailCondition
  contract --> sviTailCondition
  contractValue --> sviTailCondition
  rawSvi --> sviTailCondition
  standardNormalCdf --> sviTailCondition
  sviSigmaZeroCertificate --> sviTailCondition
  market --> trinomialMomentMatching
  pricingMeasure --> trinomialMomentMatching
  oneDateMarket --> trinomialMomentMatching
  brownianMotion --> vasicekIntegratedRate
  brownianNaturalFiltration --> vasicekIntegratedRate
  filteredBrownianMotion --> vasicekIntegratedRate
  fullHorizonItoIntegral --> vasicekIntegratedRate
  itoIntegralClm --> vasicekIntegratedRate
  wienerIntegral --> vasicekIntegratedRate
  emeryTopology --> vectorIntegralClosed
  integralOperator --> vectorIntegralClosed
  stochasticIntegralGeneral --> vectorIntegralClosed
  emeryComplete --> vectorIntegralClosed
  upperSemianalytic --> weakTransportMonotonicity
  analyticSelection --> weakTransportMonotonicity
  weakTransportDuality --> weakTransportMonotonicity
  emeryTopology --> wealthProcessesEmery
  emeryComplete --> wealthProcessesEmery
  contractValue --> wrongWayGridCva
  jointCvaGrid --> wrongWayGridCva
  brownianFamily --> itoDifferential
  brownianMotion --> itoDifferential
  filteredBrownianMotion --> itoDifferential
  localItoPathwiseSquareIntegrable --> itoDifferential
  brownianFamily --> sabrModel
  brownianMotion --> sabrModel
  filteredBrownianMotion --> sabrModel
  localItoPathwiseSquareIntegrable --> sabrModel
  brownianFamily --> sdePathwiseUniqueness
  brownianMotion --> sdePathwiseUniqueness
  filteredBrownianMotion --> sdePathwiseUniqueness
  localItoPathwiseSquareIntegrable --> sdePathwiseUniqueness
  brownianFamily --> sdeWeakSolution
  brownianMotion --> sdeWeakSolution
  filteredBrownianMotion --> sdeWeakSolution
  localItoPathwiseSquareIntegrable --> sdeWeakSolution
  brownianFamily --> stochasticVolterraEquation
  brownianMotion --> stochasticVolterraEquation
  filteredBrownianMotion --> stochasticVolterraEquation
  localItoPathwiseSquareIntegrable --> stochasticVolterraEquation
  brownianFamily --> zakaiEquationSingularControl
  brownianMotion --> zakaiEquationSingularControl
  filteredBrownianMotion --> zakaiEquationSingularControl
  localItoPathwiseSquareIntegrable --> zakaiEquationSingularControl
  integralOperator --> adaptedWassersteinSemimartingale
  localMartingale --> adaptedWassersteinSemimartingale
  quadraticCovariation --> adaptedWassersteinSemimartingale
  adaptedWassersteinHedging --> adaptedWassersteinSemimartingale
  burkholderDavisGundy --> adaptedWassersteinSemimartingale
  continuousMartingaleBracket --> adaptedWassersteinSemimartingale
  doobMaximalInequality --> adaptedWassersteinSemimartingale
  finiteVariationLocalMartingale --> adaptedWassersteinSemimartingale
  isometryExtension --> adaptedWassersteinSemimartingale
  localMartingaleIntegral --> adaptedWassersteinSemimartingale
  localMartingaleIntegrator --> adaptedWassersteinSemimartingale
  quadraticCovariation --> adaptedWassersteinSemimartingale
  semimartingaleIntegral --> adaptedWassersteinSemimartingale
  brownianMotion --> barrierImagePayoff
  brownianNaturalFiltration --> barrierImagePayoff
  continuousDoleansExponential --> barrierImagePayoff
  filteredBrownianMotion --> barrierImagePayoff
  fullHorizonItoIntegral --> barrierImagePayoff
  itoIntegralClm --> barrierImagePayoff
  girsanovBrownianCharacterisation --> barrierImagePayoff
  densityProcess --> bichtelerDellacherie
  localMartingale --> bichtelerDellacherie
  localMartingaleIntegrator --> bichtelerDellacherie
  semimartingaleSmoothImage --> bichtelerDellacherie
  brownianMotion --> blackScholesMarket
  brownianNaturalFiltration --> blackScholesMarket
  continuousDoleansExponential --> blackScholesMarket
  filteredBrownianMotion --> blackScholesMarket
  fullHorizonItoIntegral --> blackScholesMarket
  gbm --> blackScholesMarket
  itoIntegralClm --> blackScholesMarket
  market --> blackScholesMarket
  pricingMeasure --> blackScholesMarket
  exponentialMartingaleIndependentIncrements --> blackScholesMarket
  girsanovBrownianCharacterisation --> blackScholesMarket
  brownianMotion --> bracketQuadraticVariation
  filteredBrownianMotion --> bracketQuadraticVariation
  fullHorizonItoIntegral --> bracketQuadraticVariation
  integralOperator --> bracketQuadraticVariation
  itoIntegralClm --> bracketQuadraticVariation
  localMartingale --> bracketQuadraticVariation
  quadraticCovariation --> bracketQuadraticVariation
  simpleItoIntegral --> bracketQuadraticVariation
  bracketCompensator --> bracketQuadraticVariation
  continuousMartingaleBracket --> bracketQuadraticVariation
  doobMaximalInequality --> bracketQuadraticVariation
  finiteVariationLocalMartingale --> bracketQuadraticVariation
  isometryExtension --> bracketQuadraticVariation
  itoIntegralMartingale --> bracketQuadraticVariation
  localMartingaleIntegral --> bracketQuadraticVariation
  localMartingaleIntegrator --> bracketQuadraticVariation
  quadraticCovariation --> bracketQuadraticVariation
  semimartingaleIntegral --> bracketQuadraticVariation
  brownianFamily --> bracketsIffItoIntegrals
  brownianMotion --> bracketsIffItoIntegrals
  filteredBrownianMotion --> bracketsIffItoIntegrals
  fullHorizonItoIntegral --> bracketsIffItoIntegrals
  itoIntegralClm --> bracketsIffItoIntegrals
  localItoPathwiseSquareIntegrable --> bracketsIffItoIntegrals
  localMartingale --> bracketsIffItoIntegrals
  matrixBracket --> bracketsIffItoIntegrals
  simpleItoIntegral --> bracketsIffItoIntegrals
  doobMaximalInequality --> bracketsIffItoIntegrals
  isometryExtension --> bracketsIffItoIntegrals
  levyCharacterizationFamily --> bracketsIffItoIntegrals
  convexOrder --> brenierStrassen
  upperSemianalytic --> brenierStrassen
  analyticSelection --> brenierStrassen
  strassenMartingaleKernel --> brenierStrassen
  weakTransportMonotonicity --> brenierStrassen
  blackScholesLaw --> bsCall
  brownianMotion --> bsCall
  brownianNaturalFiltration --> bsCall
  bsCallPrice --> bsCall
  continuousDoleansExponential --> bsCall
  contract --> bsCall
  contractValue --> bsCall
  filteredBrownianMotion --> bsCall
  fullHorizonItoIntegral --> bsCall
  gbm --> bsCall
  itoIntegralClm --> bsCall
  market --> bsCall
  pricingFunctional --> bsCall
  standardNormalCdf --> bsCall
  girsanovBrownianCharacterisation --> bsCall
  physicalMeasurePricing --> bsCall
  exDividendPrice --> cashflowStoppingCutoffRecursion
  market --> cashflowStoppingCutoffRecursion
  cashflowCutoffRecursion --> cashflowStoppingCutoffRecursion
  cashflowDeflatedGains --> cashflowStoppingCutoffRecursion
  contractValue --> cdsSpreadExposureCorrection
  wrongWayGridCva --> cdsSpreadExposureCorrection
  compensator --> compensator
  integralOperator --> compensator
  localMartingale --> compensator
  pathCovariation --> compensator
  quadraticCovariation --> compensator
  finiteVariationLocalMartingale --> compensator
  jumpIntegralLocalMartingale --> compensator
  localMartingaleIntegrator --> compensator
  quadraticCovariation --> compensator
  stochasticExponentialEquation --> compensator
  contractValue --> counterpartyCollateralMonotone
  market --> counterpartyCollateralMonotone
  netExDividendValue --> counterpartyCollateralMonotone
  nettedFirstToDefaultCloseout --> counterpartyCollateralMonotone
  dcfDiscountDenominator --> dcfAdjustedContinuation
  dcfFundamentalDeflatedValue --> dcfAdjustedContinuation
  dcfFundamentalContinuation --> dcfAdjustedContinuation
  dcfFundamentalLimit --> dcfAdjustedContinuation
  gordonGrowthTransversality --> dcfAdjustedContinuation
  dcfDiscountDenominator --> dcfFundamentalResidual
  dcfFundamentalDeflatedValue --> dcfFundamentalResidual
  dcfFiniteContinuation --> dcfFundamentalResidual
  dcfFundamentalLimit --> dcfFundamentalResidual
  dcfFundamentalRecursion --> dcfFundamentalResidual
  dcfFundamentalDeflatedValue --> dcfFundamentalTransversality
  riskNeutralTransversality --> dcfFundamentalTransversality
  dcfDeflatedTransversality --> dcfFundamentalTransversality
  dcfFundamentalContinuation --> dcfFundamentalTransversality
  contract --> dcfHedgeAccount
  dcfDiscountDenominator --> dcfHedgeAccount
  exDividendPrice --> dcfHedgeAccount
  market --> dcfHedgeAccount
  pricingFunctional --> dcfHedgeAccount
  pricingMeasure --> dcfHedgeAccount
  dcfScheduleExDividend --> dcfHedgeAccount
  fundedHedgeGrid --> dcfHedgeAccount
  emeryTopology --> delbaenSchachermayer
  integralOperator --> delbaenSchachermayer
  localMartingale --> delbaenSchachermayer
  sigmaMartingale --> delbaenSchachermayer
  stochasticIntegralGeneral --> delbaenSchachermayer
  anselStricker --> delbaenSchachermayer
  continuousNflvr --> delbaenSchachermayer
  jumpIntegralLocalMartingale --> delbaenSchachermayer
  krepsYan --> delbaenSchachermayer
  localMartingaleIntegrator --> delbaenSchachermayer
  noArbitrageJumps --> delbaenSchachermayer
  vectorIntegralClosed --> delbaenSchachermayer
  wealthProcessesEmery --> delbaenSchachermayer
  brownianFamily --> doobRepresentation
  brownianMotion --> doobRepresentation
  brownianNaturalFiltration --> doobRepresentation
  filteredBrownianMotion --> doobRepresentation
  fullHorizonItoIntegral --> doobRepresentation
  itoIntegralClm --> doobRepresentation
  localItoPathwiseSquareIntegrable --> doobRepresentation
  localMartingale --> doobRepresentation
  matrixBracket --> doobRepresentation
  simpleItoIntegral --> doobRepresentation
  doobMaximalInequality --> doobRepresentation
  isometryExtension --> doobRepresentation
  levyCharacterizationFamily --> doobRepresentation
  equicorrelationMatrix --> equicorrelatedGaussianEsMinimum
  expectedShortfall --> equicorrelatedGaussianEsMinimum
  gaussianExpectedShortfall --> equicorrelatedGaussianEsMinimum
  lawInvariant --> equicorrelatedGaussianEsMinimum
  quantile --> equicorrelatedGaussianEsMinimum
  valueAtRisk --> equicorrelatedGaussianEsMinimum
  gaussianExpectedShortfall --> equicorrelatedGaussianEsMinimum
  lawInvariantGaussianPortfolio --> equicorrelatedGaussianEsMinimum
  quantileTransform --> equicorrelatedGaussianEsMinimum
  attainableWealth --> exponentialIndifferenceLowAversion
  expectedUtility --> exponentialIndifferenceLowAversion
  finiteGainPricing --> exponentialIndifferenceLowAversion
  hedgedEntropicRisk --> exponentialIndifferenceLowAversion
  entropicGibbsGap --> exponentialIndifferenceLowAversion
  exponentialHedgeAttained --> exponentialIndifferenceLowAversion
  exponentialIndifferenceEquation --> exponentialIndifferenceLowAversion
  finiteUtilityMarginalPricing --> exponentialIndifferenceLowAversion
  attainableWealth --> exponentialIndifferenceSuperhedgingLimit
  coherentRiskMeasure --> exponentialIndifferenceSuperhedgingLimit
  convexRiskMeasure --> exponentialIndifferenceSuperhedgingLimit
  expectedUtility --> exponentialIndifferenceSuperhedgingLimit
  finiteGainPricing --> exponentialIndifferenceSuperhedgingLimit
  hedgedEntropicRisk --> exponentialIndifferenceSuperhedgingLimit
  coherentRiskRepresentation --> exponentialIndifferenceSuperhedgingLimit
  entropicGibbsGap --> exponentialIndifferenceSuperhedgingLimit
  exponentialHedgeAttained --> exponentialIndifferenceSuperhedgingLimit
  exponentialIndifferenceEquation --> exponentialIndifferenceSuperhedgingLimit
  finiteUtilityMarginalPricing --> exponentialIndifferenceSuperhedgingLimit
  superhedgingDuality --> exponentialIndifferenceSuperhedgingLimit
  attainableWealth --> finiteExponentialWealth
  expectedUtility --> finiteExponentialWealth
  finiteGainPricing --> finiteExponentialWealth
  exponentialHedgeAttained --> finiteExponentialWealth
  attainableWealth --> finiteSemistaticExponentialDuality
  calibratedMartingaleMeasures --> finiteSemistaticExponentialDuality
  emm --> finiteSemistaticExponentialDuality
  expectedUtility --> finiteSemistaticExponentialDuality
  finiteGainPricing --> finiteSemistaticExponentialDuality
  hedgedEntropicRisk --> finiteSemistaticExponentialDuality
  semistaticStrategy --> finiteSemistaticExponentialDuality
  discreteExponentialHedgeDuality --> finiteSemistaticExponentialDuality
  entropicGibbsGap --> finiteSemistaticExponentialDuality
  exponentialHedgeAttained --> finiteSemistaticExponentialDuality
  finiteSemistaticEntropyFtap --> finiteSemistaticExponentialDuality
  finiteUtilityMarginalPricing --> finiteSemistaticExponentialDuality
  martingaleTransform --> finiteSemistaticExponentialDuality
  blackScholesLaw --> forwardStartCall
  brownianMotion --> forwardStartCall
  brownianNaturalFiltration --> forwardStartCall
  continuousDoleansExponential --> forwardStartCall
  contract --> forwardStartCall
  contractValue --> forwardStartCall
  filteredBrownianMotion --> forwardStartCall
  fullHorizonItoIntegral --> forwardStartCall
  gbm --> forwardStartCall
  itoIntegralClm --> forwardStartCall
  market --> forwardStartCall
  pricingFunctional --> forwardStartCall
  standardNormalCdf --> forwardStartCall
  girsanovBrownianCharacterisation --> forwardStartCall
  physicalMeasurePricing --> forwardStartCall
  admissibleGain --> fundedHedgeCashflows
  contract --> fundedHedgeCashflows
  exDividendPrice --> fundedHedgeCashflows
  market --> fundedHedgeCashflows
  pricingFunctional --> fundedHedgeCashflows
  pricingMeasure --> fundedHedgeCashflows
  admissibleReplication --> fundedHedgeCashflows
  cashflowDeflatedGains --> fundedHedgeCashflows
  emeryTopology --> integrabilityContinuousSemimartingale
  integralOperator --> integrabilityContinuousSemimartingale
  localMartingale --> integrabilityContinuousSemimartingale
  pathCovariation --> integrabilityContinuousSemimartingale
  quadraticCovariation --> integrabilityContinuousSemimartingale
  stochasticIntegralGeneral --> integrabilityContinuousSemimartingale
  continuousMartingaleBracket --> integrabilityContinuousSemimartingale
  doobMaximalInequality --> integrabilityContinuousSemimartingale
  finiteVariationLocalMartingale --> integrabilityContinuousSemimartingale
  isometryExtension --> integrabilityContinuousSemimartingale
  jumpIntegralLocalMartingale --> integrabilityContinuousSemimartingale
  localMartingaleIntegral --> integrabilityContinuousSemimartingale
  localMartingaleIntegrator --> integrabilityContinuousSemimartingale
  quadraticCovariation --> integrabilityContinuousSemimartingale
  semimartingaleIntegral --> integrabilityContinuousSemimartingale
  quantile --> irbValueAtRisk
  standardNormalCdf --> irbValueAtRisk
  valueAtRisk --> irbValueAtRisk
  largePortfolioLimit --> irbValueAtRisk
  quantileConvergenceInDistribution --> irbValueAtRisk
  brownianFamily --> itoFormulaFamilyLocalEnergy
  brownianMotion --> itoFormulaFamilyLocalEnergy
  filteredBrownianMotion --> itoFormulaFamilyLocalEnergy
  fullHorizonItoIntegral --> itoFormulaFamilyLocalEnergy
  itoIntegralClm --> itoFormulaFamilyLocalEnergy
  localItoPathwiseSquareIntegrable --> itoFormulaFamilyLocalEnergy
  simpleItoIntegral --> itoFormulaFamilyLocalEnergy
  isometryExtension --> itoFormulaFamilyLocalEnergy
  itoFormulaFamilyRandomStart --> itoFormulaFamilyLocalEnergy
  brownianMotion --> itoIntegralIsSemimartingaleIntegral
  filteredBrownianMotion --> itoIntegralIsSemimartingaleIntegral
  fullHorizonItoIntegral --> itoIntegralIsSemimartingaleIntegral
  integralOperator --> itoIntegralIsSemimartingaleIntegral
  itoIntegralClm --> itoIntegralIsSemimartingaleIntegral
  localItoPathwiseSquareIntegrable --> itoIntegralIsSemimartingaleIntegral
  simpleItoIntegral --> itoIntegralIsSemimartingaleIntegral
  doobMaximalInequality --> itoIntegralIsSemimartingaleIntegral
  isometryExtension --> itoIntegralIsSemimartingaleIntegral
  brownianMotion --> itoLevyFormula
  filteredBrownianMotion --> itoLevyFormula
  integralOperator --> itoLevyFormula
  localMartingale --> itoLevyFormula
  markovMartingale --> itoLevyFormula
  pathCovariation --> itoLevyFormula
  quadraticCovariation --> itoLevyFormula
  continuousMartingaleBracket --> itoLevyFormula
  doobMaximalInequality --> itoLevyFormula
  finiteVariationLocalMartingale --> itoLevyFormula
  generalSemimartingaleIntegral --> itoLevyFormula
  isometryExtension --> itoLevyFormula
  itoFormulaJumps --> itoLevyFormula
  localMartingaleIntegral --> itoLevyFormula
  localMartingaleIntegrator --> itoLevyFormula
  quadraticCovariation --> itoLevyFormula
  semimartingaleIntegral --> itoLevyFormula
  brownianFamily --> itoProcessByPartsFiniteVariation
  brownianMotion --> itoProcessByPartsFiniteVariation
  filteredBrownianMotion --> itoProcessByPartsFiniteVariation
  fullHorizonItoIntegral --> itoProcessByPartsFiniteVariation
  itoIntegralClm --> itoProcessByPartsFiniteVariation
  localItoPathwiseSquareIntegrable --> itoProcessByPartsFiniteVariation
  simpleItoIntegral --> itoProcessByPartsFiniteVariation
  isometryExtension --> itoProcessByPartsFiniteVariation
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
  blackScholesLaw --> jumpDiffusionMixing
  contract --> jumpDiffusionMixing
  contractValue --> jumpDiffusionMixing
  jumpDiffusionLogReturn --> jumpDiffusionMixing
  market --> jumpDiffusionMixing
  pricingFunctional --> jumpDiffusionMixing
  standardNormalCdf --> jumpDiffusionMixing
  compoundPoissonMgf --> jumpDiffusionMixing
  jumpDiffusionMarket --> jumpDiffusionMixing
  brownianMotion --> jumpDiffusionPriceEquation
  filteredBrownianMotion --> jumpDiffusionPriceEquation
  integralOperator --> jumpDiffusionPriceEquation
  jumpDiffusionDrivers --> jumpDiffusionPriceEquation
  localMartingale --> jumpDiffusionPriceEquation
  markovMartingale --> jumpDiffusionPriceEquation
  pathCovariation --> jumpDiffusionPriceEquation
  poissonProcess --> jumpDiffusionPriceEquation
  quadraticCovariation --> jumpDiffusionPriceEquation
  stochasticExponential --> jumpDiffusionPriceEquation
  continuousMartingaleBracket --> jumpDiffusionPriceEquation
  doobMaximalInequality --> jumpDiffusionPriceEquation
  finiteVariationLocalMartingale --> jumpDiffusionPriceEquation
  isometryExtension --> jumpDiffusionPriceEquation
  localMartingaleIntegral --> jumpDiffusionPriceEquation
  localMartingaleIntegrator --> jumpDiffusionPriceEquation
  mertonRiskNeutralDrift --> jumpDiffusionPriceEquation
  quadraticCovariation --> jumpDiffusionPriceEquation
  semimartingaleIntegral --> jumpDiffusionPriceEquation
  stochasticExponentialEquation --> jumpDiffusionPriceEquation
  brownianMotion --> jumpRuinProbability
  filteredBrownianMotion --> jumpRuinProbability
  integralOperator --> jumpRuinProbability
  jumpDiffusionDrivers --> jumpRuinProbability
  localMartingale --> jumpRuinProbability
  poissonProcess --> jumpRuinProbability
  quadraticCovariation --> jumpRuinProbability
  stochasticExponential --> jumpRuinProbability
  continuousMartingaleBracket --> jumpRuinProbability
  doobMaximalInequality --> jumpRuinProbability
  finiteVariationLocalMartingale --> jumpRuinProbability
  isometryExtension --> jumpRuinProbability
  localMartingaleIntegral --> jumpRuinProbability
  quadraticCovariation --> jumpRuinProbability
  semimartingaleIntegral --> jumpRuinProbability
  integralOperator --> kazamakiBmo
  localMartingale --> kazamakiBmo
  pathCovariation --> kazamakiBmo
  quadraticCovariation --> kazamakiBmo
  stochasticExponential --> kazamakiBmo
  continuousMartingaleBracket --> kazamakiBmo
  doobMaximalInequality --> kazamakiBmo
  finiteVariationLocalMartingale --> kazamakiBmo
  isometryExtension --> kazamakiBmo
  jumpIntegralLocalMartingale --> kazamakiBmo
  localMartingaleIntegral --> kazamakiBmo
  localMartingaleIntegrator --> kazamakiBmo
  quadraticCovariation --> kazamakiBmo
  semimartingaleIntegral --> kazamakiBmo
  integralOperator --> localTimeExists
  localMartingale --> localTimeExists
  localTime --> localTimeExists
  pathCovariation --> localTimeExists
  quadraticCovariation --> localTimeExists
  itoFormulaContinuousSemimartingales --> localTimeExists
  localMartingaleIntegrator --> localTimeExists
  quadraticCovariation --> localTimeExists
  emeryTopology --> martingaleIntegralsClosed
  integralOperator --> martingaleIntegralsClosed
  stochasticIntegralGeneral --> martingaleIntegralsClosed
  vectorIntegralClosed --> martingaleIntegralsClosed
  contract --> quotesMarketRealisation
  interpolationKnots --> quotesMarketRealisation
  market --> quotesMarketRealisation
  pricingFunctional --> quotesMarketRealisation
  pricingMeasure --> quotesMarketRealisation
  smileNoArbitrage --> quotesMarketRealisation
  brownianMotion --> runningMinimumDrift
  continuousDoleansExponential --> runningMinimumDrift
  filteredBrownianMotion --> runningMinimumDrift
  fullHorizonItoIntegral --> runningMinimumDrift
  itoIntegralClm --> runningMinimumDrift
  standardNormalCdf --> runningMinimumDrift
  girsanovBrownianCharacterisation --> runningMinimumDrift
  reflectionPrinciple --> runningMinimumDrift
  entropyProjection --> schrodingerSpxVix
  spxVixCalibratingWeights --> schrodingerSpxVix
  spxVixPotentials --> schrodingerSpxVix
  calibrationIntegrablePotentials --> schrodingerSpxVix
  csiszarInequality --> schrodingerSpxVix
  entropyProjection --> schrodingerSpxVix
  separatedPotentialsClosed --> schrodingerSpxVix
  admissibleGain --> secondFtapIntegral
  boundedReplication --> secondFtapIntegral
  emeryTopology --> secondFtapIntegral
  integralOperator --> secondFtapIntegral
  localMartingale --> secondFtapIntegral
  market --> secondFtapIntegral
  nflvr --> secondFtapIntegral
  sigmaMartingale --> secondFtapIntegral
  stochasticIntegralGeneral --> secondFtapIntegral
  continuousNflvr --> secondFtapIntegral
  continuousSecondFtap --> secondFtapIntegral
  jumpIntegralLocalMartingale --> secondFtapIntegral
  krepsYan --> secondFtapIntegral
  localMartingaleIntegrator --> secondFtapIntegral
  semimartingaleIntegral --> secondFtapIntegral
  vectorIntegralClosed --> secondFtapIntegral
  callTransform --> spxVixNoPotentials
  entropyProjection --> spxVixNoPotentials
  spxVixPotentials --> spxVixNoPotentials
  entropyProjection --> spxVixNoPotentials
  spxVixPotentialsCharacterisation --> spxVixNoPotentials
  callTransform --> spxVixPotentialsNotIntegrable
  entropyProjection --> spxVixPotentialsNotIntegrable
  spxVixPotentials --> spxVixPotentialsNotIntegrable
  entropyProjection --> spxVixPotentialsNotIntegrable
  spxVixPotentialsCharacterisation --> spxVixPotentialsNotIntegrable
  spxVixCalibratingWeights --> spxVixSmallSpread
  expectedShortfall --> standardDeviationGaussianShortfall
  gaussianExpectedShortfall --> standardDeviationGaussianShortfall
  quantile --> standardDeviationGaussianShortfall
  standardDeviationPrinciple --> standardDeviationGaussianShortfall
  gaussianExpectedShortfall --> standardDeviationGaussianShortfall
  integralOperator --> stochasticLogarithm
  pathCovariation --> stochasticLogarithm
  quadraticCovariation --> stochasticLogarithm
  stochasticExponential --> stochasticLogarithm
  quadraticCovariation --> stochasticLogarithm
  stochasticExponentialEquation --> stochasticLogarithm
  brownianMotion --> stoppedLocalItoEnergy
  filteredBrownianMotion --> stoppedLocalItoEnergy
  fullHorizonItoIntegral --> stoppedLocalItoEnergy
  itoIntegralClm --> stoppedLocalItoEnergy
  localItoPathwiseSquareIntegrable --> stoppedLocalItoEnergy
  simpleItoIntegral --> stoppedLocalItoEnergy
  isometryExtension --> stoppedLocalItoEnergy
  itoIntegralMartingale --> stoppedLocalItoEnergy
  bsCallPrice --> sviMarketRealisation
  contract --> sviMarketRealisation
  market --> sviMarketRealisation
  pricingFunctional --> sviMarketRealisation
  pricingMeasure --> sviMarketRealisation
  rawSvi --> sviMarketRealisation
  smileNoArbitrage --> sviMarketRealisation
  sviTailCondition --> sviMarketRealisation
  brownianMotion --> unitIntegrandBrownian
  filteredBrownianMotion --> unitIntegrandBrownian
  fullHorizonItoIntegral --> unitIntegrandBrownian
  itoIntegralClm --> unitIntegrandBrownian
  localMartingale --> unitIntegrandBrownian
  simpleItoIntegral --> unitIntegrandBrownian
  bracketCompensator --> unitIntegrandBrownian
  isometryExtension --> unitIntegrandBrownian
  levyCharacterization --> unitIntegrandBrownian
  contract --> varianceSwapJumpBias
  contractValue --> varianceSwapJumpBias
  jumpDiffusionLogReturn --> varianceSwapJumpBias
  market --> varianceSwapJumpBias
  pricingFunctional --> varianceSwapJumpBias
  pricingMeasure --> varianceSwapJumpBias
  carrMadan --> varianceSwapJumpBias
  compoundPoissonMgf --> varianceSwapJumpBias
  jumpDiffusionMarket --> varianceSwapJumpBias
  modelFreeVariance --> varianceSwapJumpBias
  oneDateMarket --> varianceSwapJumpBias
  compensator --> predictableBracket
  compensator --> predictableBracket
  quadraticCovariation --> predictableBracket
  sdeWeakSolution --> sdeUniquenessInLaw
  brownianFamily --> selfFinancingPortfolio
  itoDifferential --> selfFinancingPortfolio
  localItoPathwiseSquareIntegrable --> selfFinancingPortfolio
  blackScholesLaw --> asianOneFixing
  brownianMotion --> asianOneFixing
  brownianNaturalFiltration --> asianOneFixing
  contract --> asianOneFixing
  contractValue --> asianOneFixing
  filteredBrownianMotion --> asianOneFixing
  gbm --> asianOneFixing
  market --> asianOneFixing
  pricingFunctional --> asianOneFixing
  standardNormalCdf --> asianOneFixing
  asianPriceBounds --> asianOneFixing
  forwardStartCall --> asianOneFixing
  brownianMotion --> blackCoxDefault
  gbm --> blackCoxDefault
  mertonDefaultProbability --> blackCoxDefault
  standardNormalCdf --> blackCoxDefault
  runningMinimumDrift --> blackCoxDefault
  brownianFamily --> cevCall
  brownianMotion --> cevCall
  contract --> cevCall
  contractValue --> cevCall
  filteredBrownianMotion --> cevCall
  fullHorizonItoIntegral --> cevCall
  itoIntegralClm --> cevCall
  localItoPathwiseSquareIntegrable --> cevCall
  market --> cevCall
  noncentralChiSquared --> cevCall
  pricingFunctional --> cevCall
  simpleItoIntegral --> cevCall
  isometryExtension --> cevCall
  itoFormulaFamilyLocalEnergy --> cevCall
  itoIntegralMartingale --> cevCall
  bivariateNormal --> continuousDownOutValue
  brownianMotion --> continuousDownOutValue
  brownianNaturalFiltration --> continuousDownOutValue
  continuousDoleansExponential --> continuousDownOutValue
  contractValue --> continuousDownOutValue
  filteredBrownianMotion --> continuousDownOutValue
  fullHorizonItoIntegral --> continuousDownOutValue
  gbm --> continuousDownOutValue
  itoIntegralClm --> continuousDownOutValue
  standardNormalCdf --> continuousDownOutValue
  barrierImagePayoff --> continuousDownOutValue
  girsanovBrownianCharacterisation --> continuousDownOutValue
  brownianFamily --> covarianceRateDrivenByBrownian
  brownianMotion --> covarianceRateDrivenByBrownian
  covarianceRate --> covarianceRateDrivenByBrownian
  filteredBrownianMotion --> covarianceRateDrivenByBrownian
  fullHorizonItoIntegral --> covarianceRateDrivenByBrownian
  itoIntegralClm --> covarianceRateDrivenByBrownian
  localItoPathwiseSquareIntegrable --> covarianceRateDrivenByBrownian
  localMartingale --> covarianceRateDrivenByBrownian
  market --> covarianceRateDrivenByBrownian
  matrixBracket --> covarianceRateDrivenByBrownian
  pricingMeasure --> covarianceRateDrivenByBrownian
  simpleItoIntegral --> covarianceRateDrivenByBrownian
  doobRepresentation --> covarianceRateDrivenByBrownian
  isometryExtension --> covarianceRateDrivenByBrownian
  costOfCapital --> dcfMilesEzzellContinuation
  dcfDiscountDenominator --> dcfMilesEzzellContinuation
  dcfFundamentalDeflatedValue --> dcfMilesEzzellContinuation
  dcfAdjustedContinuation --> dcfMilesEzzellContinuation
  dcfFundamentalRecursion --> dcfMilesEzzellContinuation
  dcfFundamentalResidual --> dcfMilesEzzellContinuation
  calibratedMartingaleMeasures --> finiteSemistaticIndifferencePrice
  hedgedEntropicRisk --> finiteSemistaticIndifferencePrice
  semistaticStrategy --> finiteSemistaticIndifferencePrice
  exponentialIndifferenceEquation --> finiteSemistaticIndifferencePrice
  finiteSemistaticExponentialDuality --> finiteSemistaticIndifferencePrice
  compensator --> girsanovSemimartingale
  densityProcess --> girsanovSemimartingale
  integralOperator --> girsanovSemimartingale
  localMartingale --> girsanovSemimartingale
  pathCovariation --> girsanovSemimartingale
  quadraticCovariation --> girsanovSemimartingale
  compensator --> girsanovSemimartingale
  jumpIntegralLocalMartingale --> girsanovSemimartingale
  localMartingaleIntegrator --> girsanovSemimartingale
  quadraticCovariation --> girsanovSemimartingale
  blackScholesLaw --> hestonBsMarketLimit
  brownianMotion --> hestonBsMarketLimit
  brownianNaturalFiltration --> hestonBsMarketLimit
  continuousDoleansExponential --> hestonBsMarketLimit
  contract --> hestonBsMarketLimit
  contractValue --> hestonBsMarketLimit
  filteredBrownianMotion --> hestonBsMarketLimit
  fullHorizonItoIntegral --> hestonBsMarketLimit
  gbm --> hestonBsMarketLimit
  hestonAffineIntercept --> hestonBsMarketLimit
  hestonTransform --> hestonBsMarketLimit
  itoIntegralClm --> hestonBsMarketLimit
  market --> hestonBsMarketLimit
  pricingFunctional --> hestonBsMarketLimit
  pricingMeasure --> hestonBsMarketLimit
  vasicekBondCoefficient --> hestonBsMarketLimit
  blackScholesMarket --> hestonBsMarketLimit
  girsanovBrownianCharacterisation --> hestonBsMarketLimit
  blackScholesLaw --> heynenKatIndependent
  brownianMotion --> heynenKatIndependent
  contract --> heynenKatIndependent
  contractValue --> heynenKatIndependent
  standardNormalCdf --> heynenKatIndependent
  runningMinimumDrift --> heynenKatIndependent
  brownianFamily --> hjmLogBondDynamics
  brownianMotion --> hjmLogBondDynamics
  brownianNaturalFiltration --> hjmLogBondDynamics
  filteredBrownianMotion --> hjmLogBondDynamics
  fullHorizonItoIntegral --> hjmLogBondDynamics
  hjmModel --> hjmLogBondDynamics
  itoDifferential --> hjmLogBondDynamics
  itoIntegralClm --> hjmLogBondDynamics
  localItoPathwiseSquareIntegrable --> hjmLogBondDynamics
  simpleItoIntegral --> hjmLogBondDynamics
  isometryExtension --> hjmLogBondDynamics
  stochasticFubiniProcess --> hjmLogBondDynamics
  brownianFamily --> itoFormulaLocalContdiff
  brownianMotion --> itoFormulaLocalContdiff
  filteredBrownianMotion --> itoFormulaLocalContdiff
  fullHorizonItoIntegral --> itoFormulaLocalContdiff
  itoIntegralClm --> itoFormulaLocalContdiff
  localItoPathwiseSquareIntegrable --> itoFormulaLocalContdiff
  simpleItoIntegral --> itoFormulaLocalContdiff
  isometryExtension --> itoFormulaLocalContdiff
  itoFormulaFamilyLocalEnergy --> itoFormulaLocalContdiff
  brownianFamily --> itoProcessLocalMartingaleIffZeroDrift
  brownianMotion --> itoProcessLocalMartingaleIffZeroDrift
  filteredBrownianMotion --> itoProcessLocalMartingaleIffZeroDrift
  fullHorizonItoIntegral --> itoProcessLocalMartingaleIffZeroDrift
  itoDifferential --> itoProcessLocalMartingaleIffZeroDrift
  itoIntegralClm --> itoProcessLocalMartingaleIffZeroDrift
  localItoPathwiseSquareIntegrable --> itoProcessLocalMartingaleIffZeroDrift
  localMartingale --> itoProcessLocalMartingaleIffZeroDrift
  simpleItoIntegral --> itoProcessLocalMartingaleIffZeroDrift
  finiteVariationLocalMartingale --> itoProcessLocalMartingaleIffZeroDrift
  isometryExtension --> itoProcessLocalMartingaleIffZeroDrift
  stoppedLocalItoEnergy --> itoProcessLocalMartingaleIffZeroDrift
  brownianFamily --> itoProcessSemimartingale
  brownianMotion --> itoProcessSemimartingale
  filteredBrownianMotion --> itoProcessSemimartingale
  fullHorizonItoIntegral --> itoProcessSemimartingale
  itoDifferential --> itoProcessSemimartingale
  itoIntegralClm --> itoProcessSemimartingale
  localItoPathwiseSquareIntegrable --> itoProcessSemimartingale
  localMartingale --> itoProcessSemimartingale
  simpleItoIntegral --> itoProcessSemimartingale
  isometryExtension --> itoProcessSemimartingale
  stoppedLocalItoEnergy --> itoProcessSemimartingale
  integralOperator --> itoTanakaMeyer
  localMartingale --> itoTanakaMeyer
  localTime --> itoTanakaMeyer
  localMartingaleIntegrator --> itoTanakaMeyer
  localTimeExists --> itoTanakaMeyer
  stochasticFubiniIntegrator --> itoTanakaMeyer
  emeryTopology --> jumpSuperhedging
  integralOperator --> jumpSuperhedging
  localMartingale --> jumpSuperhedging
  sigmaMartingale --> jumpSuperhedging
  stochasticIntegralGeneral --> jumpSuperhedging
  delbaenSchachermayer --> jumpSuperhedging
  integrableSuperhedging --> jumpSuperhedging
  jumpIntegralLocalMartingale --> jumpSuperhedging
  krepsYan --> jumpSuperhedging
  localMartingaleIntegrator --> jumpSuperhedging
  vectorIntegralClosed --> jumpSuperhedging
  wealthProcessesEmery --> jumpSuperhedging
  blackScholesLaw --> mertonCalibration
  brownianMotion --> mertonCalibration
  brownianNaturalFiltration --> mertonCalibration
  bsCallPrice --> mertonCalibration
  continuousDoleansExponential --> mertonCalibration
  contract --> mertonCalibration
  contractValue --> mertonCalibration
  filteredBrownianMotion --> mertonCalibration
  fullHorizonItoIntegral --> mertonCalibration
  gbm --> mertonCalibration
  itoIntegralClm --> mertonCalibration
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
  continuousDoleansExponential --> mertonCreditSpread
  contract --> mertonCreditSpread
  contractValue --> mertonCreditSpread
  filteredBrownianMotion --> mertonCreditSpread
  fullHorizonItoIntegral --> mertonCreditSpread
  gbm --> mertonCreditSpread
  itoIntegralClm --> mertonCreditSpread
  market --> mertonCreditSpread
  pricingFunctional --> mertonCreditSpread
  pricingMeasure --> mertonCreditSpread
  standardNormalCdf --> mertonCreditSpread
  blackScholesMarket --> mertonCreditSpread
  bsCall --> mertonCreditSpread
  emeryTopology --> minimalEntropyMartingaleMeasure
  entropyProjection --> minimalEntropyMartingaleMeasure
  integralOperator --> minimalEntropyMartingaleMeasure
  localMartingale --> minimalEntropyMartingaleMeasure
  sigmaMartingale --> minimalEntropyMartingaleMeasure
  stochasticIntegralGeneral --> minimalEntropyMartingaleMeasure
  anselStricker --> minimalEntropyMartingaleMeasure
  csiszarInequality --> minimalEntropyMartingaleMeasure
  delbaenSchachermayer --> minimalEntropyMartingaleMeasure
  jumpIntegralLocalMartingale --> minimalEntropyMartingaleMeasure
  localMartingaleIntegrator --> minimalEntropyMartingaleMeasure
  martingaleIntegralsClosed --> minimalEntropyMartingaleMeasure
  emeryTopology --> optionalDecompositionContinuous
  integralOperator --> optionalDecompositionContinuous
  localMartingale --> optionalDecompositionContinuous
  market --> optionalDecompositionContinuous
  sigmaMartingale --> optionalDecompositionContinuous
  stochasticIntegralGeneral --> optionalDecompositionContinuous
  bichtelerDellacherie --> optionalDecompositionContinuous
  jumpIntegralLocalMartingale --> optionalDecompositionContinuous
  krepsYan --> optionalDecompositionContinuous
  localMartingaleIntegrator --> optionalDecompositionContinuous
  vectorIntegralClosed --> optionalDecompositionContinuous
  wealthProcessesEmery --> optionalDecompositionContinuous
  compensator --> predictableDensity
  integralOperator --> predictableDensity
  localMartingale --> predictableDensity
  pathCovariation --> predictableDensity
  quadraticCovariation --> predictableDensity
  compensator --> predictableDensity
  jumpIntegralLocalMartingale --> predictableDensity
  localMartingaleIntegrator --> predictableDensity
  quadraticCovariation --> predictableDensity
  integralOperator --> predictableProjection
  localMartingale --> predictableProjection
  pathCovariation --> predictableProjection
  quadraticCovariation --> predictableProjection
  compensator --> predictableProjection
  jumpIntegralLocalMartingale --> predictableProjection
  localMartingaleIntegrator --> predictableProjection
  predictableSection --> predictableProjection
  quadraticCovariation --> predictableProjection
  compensator --> specialSemimartingale
  localMartingale --> specialSemimartingale
  compensator --> specialSemimartingale
  generalSemimartingaleIntegral --> specialSemimartingale
  brownianFamily --> stateEquationComparison
  brownianMotion --> stateEquationComparison
  filteredBrownianMotion --> stateEquationComparison
  fullHorizonItoIntegral --> stateEquationComparison
  itoIntegralClm --> stateEquationComparison
  localItoPathwiseSquareIntegrable --> stateEquationComparison
  simpleItoIntegral --> stateEquationComparison
  isometryExtension --> stateEquationComparison
  itoFormulaFamilyLocalEnergy --> stateEquationComparison
  itoIntegralMartingale --> stateEquationComparison
  brownianMotion --> timeDependentVolMarket
  brownianNaturalFiltration --> timeDependentVolMarket
  continuousDoleansExponential --> timeDependentVolMarket
  filteredBrownianMotion --> timeDependentVolMarket
  gbm --> timeDependentVolMarket
  itoIntegralClm --> timeDependentVolMarket
  market --> timeDependentVolMarket
  pricingMeasure --> timeDependentVolMarket
  blackScholesMarket --> timeDependentVolMarket
  brownianFamily --> yamadaWatanabeStrong
  brownianMotion --> yamadaWatanabeStrong
  filteredBrownianMotion --> yamadaWatanabeStrong
  fullHorizonItoIntegral --> yamadaWatanabeStrong
  itoIntegralClm --> yamadaWatanabeStrong
  localItoPathwiseSquareIntegrable --> yamadaWatanabeStrong
  sdePathwiseUniqueness --> yamadaWatanabeStrong
  simpleItoIntegral --> yamadaWatanabeStrong
  isometryExtension --> yamadaWatanabeStrong
  brownianFamily --> zakaiDensityBound
  brownianMotion --> zakaiDensityBound
  filteredBrownianMotion --> zakaiDensityBound
  fullHorizonItoIntegral --> zakaiDensityBound
  itoIntegralClm --> zakaiDensityBound
  localItoPathwiseSquareIntegrable --> zakaiDensityBound
  simpleItoIntegral --> zakaiDensityBound
  zakaiEquationSingularControl --> zakaiDensityBound
  boundedSmoothingHasDensity --> zakaiDensityBound
  isometryExtension --> zakaiDensityBound
  itoProcessByPartsFiniteVariation --> zakaiDensityBound
  movingFrameFiniteVariation --> zakaiDensityBound
  zakaiSmoothingEstimate --> zakaiDensityBound
  brownianFamily --> zakaiUniquenessSingularControl
  brownianMotion --> zakaiUniquenessSingularControl
  filteredBrownianMotion --> zakaiUniquenessSingularControl
  fullHorizonItoIntegral --> zakaiUniquenessSingularControl
  itoIntegralClm --> zakaiUniquenessSingularControl
  localItoPathwiseSquareIntegrable --> zakaiUniquenessSingularControl
  simpleItoIntegral --> zakaiUniquenessSingularControl
  zakaiEquationSingularControl --> zakaiUniquenessSingularControl
  isometryExtension --> zakaiUniquenessSingularControl
  itoProcessByPartsFiniteVariation --> zakaiUniquenessSingularControl
  movingFrameFiniteVariation --> zakaiUniquenessSingularControl
  zakaiSmoothingEstimate --> zakaiUniquenessSingularControl
  brownianFamily --> continuousSelfFinancing
  market --> continuousSelfFinancing
  selfFinancingPortfolio --> continuousSelfFinancing
  brownianFamily --> basketCallFromCovariance
  brownianMotion --> basketCallFromCovariance
  covarianceRate --> basketCallFromCovariance
  filteredBrownianMotion --> basketCallFromCovariance
  fullHorizonItoIntegral --> basketCallFromCovariance
  itoIntegralClm --> basketCallFromCovariance
  localItoPathwiseSquareIntegrable --> basketCallFromCovariance
  localMartingale --> basketCallFromCovariance
  market --> basketCallFromCovariance
  pricingFunctional --> basketCallFromCovariance
  pricingMeasure --> basketCallFromCovariance
  simpleItoIntegral --> basketCallFromCovariance
  standardNormalCdf --> basketCallFromCovariance
  covarianceRateDrivenByBrownian --> basketCallFromCovariance
  isometryExtension --> basketCallFromCovariance
  blackScholesLaw --> continuousDownOutCall
  brownianMotion --> continuousDownOutCall
  bsCallPrice --> continuousDownOutCall
  contract --> continuousDownOutCall
  contractValue --> continuousDownOutCall
  gbm --> continuousDownOutCall
  standardNormalCdf --> continuousDownOutCall
  continuousDownOutValue --> continuousDownOutCall
  compensator --> delbaenSchachermayerSigma
  densityProcess --> delbaenSchachermayerSigma
  emeryTopology --> delbaenSchachermayerSigma
  integralOperator --> delbaenSchachermayerSigma
  localMartingale --> delbaenSchachermayerSigma
  pathCovariation --> delbaenSchachermayerSigma
  quadraticCovariation --> delbaenSchachermayerSigma
  sigmaMartingale --> delbaenSchachermayerSigma
  stochasticExponential --> delbaenSchachermayerSigma
  stochasticIntegralGeneral --> delbaenSchachermayerSigma
  anselStricker --> delbaenSchachermayerSigma
  bichtelerDellacherie --> delbaenSchachermayerSigma
  compensator --> delbaenSchachermayerSigma
  delbaenSchachermayer --> delbaenSchachermayerSigma
  dmwMultiAsset --> delbaenSchachermayerSigma
  jumpIntegralLocalMartingale --> delbaenSchachermayerSigma
  krepsYan --> delbaenSchachermayerSigma
  localMartingaleIntegrator --> delbaenSchachermayerSigma
  quadraticCovariation --> delbaenSchachermayerSigma
  specialSemimartingale --> delbaenSchachermayerSigma
  stochasticExponentialEquation --> delbaenSchachermayerSigma
  vectorIntegralClosed --> delbaenSchachermayerSigma
  wealthProcessesEmery --> delbaenSchachermayerSigma
  brownianFamily --> diffusionPriceInvariance
  brownianMotion --> diffusionPriceInvariance
  contract --> diffusionPriceInvariance
  contractValue --> diffusionPriceInvariance
  filteredBrownianMotion --> diffusionPriceInvariance
  fullHorizonItoIntegral --> diffusionPriceInvariance
  itoIntegralClm --> diffusionPriceInvariance
  localItoPathwiseSquareIntegrable --> diffusionPriceInvariance
  market --> diffusionPriceInvariance
  pricingFunctional --> diffusionPriceInvariance
  sdeUniquenessInLaw --> diffusionPriceInvariance
  sdeWeakSolution --> diffusionPriceInvariance
  simpleItoIntegral --> diffusionPriceInvariance
  isometryExtension --> diffusionPriceInvariance
  bivariateNormal --> dividendDownOutCall
  blackScholesLaw --> dividendDownOutCall
  brownianMotion --> dividendDownOutCall
  brownianNaturalFiltration --> dividendDownOutCall
  bsCallPrice --> dividendDownOutCall
  continuousDoleansExponential --> dividendDownOutCall
  contract --> dividendDownOutCall
  contractValue --> dividendDownOutCall
  filteredBrownianMotion --> dividendDownOutCall
  fullHorizonItoIntegral --> dividendDownOutCall
  gbm --> dividendDownOutCall
  itoIntegralClm --> dividendDownOutCall
  standardNormalCdf --> dividendDownOutCall
  barrierImagePayoff --> dividendDownOutCall
  continuousDownOutValue --> dividendDownOutCall
  girsanovBrownianCharacterisation --> dividendDownOutCall
  emeryTopology --> exponentialEntropyDuality
  entropyProjection --> exponentialEntropyDuality
  hedgedEntropicRisk --> exponentialEntropyDuality
  integralOperator --> exponentialEntropyDuality
  localMartingale --> exponentialEntropyDuality
  market --> exponentialEntropyDuality
  sigmaMartingale --> exponentialEntropyDuality
  stochasticIntegralGeneral --> exponentialEntropyDuality
  anselStricker --> exponentialEntropyDuality
  entropicGibbsGap --> exponentialEntropyDuality
  entropyProjection --> exponentialEntropyDuality
  jumpIntegralLocalMartingale --> exponentialEntropyDuality
  localMartingaleIntegrator --> exponentialEntropyDuality
  minimalEntropyMartingaleMeasure --> exponentialEntropyDuality
  compensator --> girsanovCanonicalDecomposition
  densityProcess --> girsanovCanonicalDecomposition
  integralOperator --> girsanovCanonicalDecomposition
  localMartingale --> girsanovCanonicalDecomposition
  pathCovariation --> girsanovCanonicalDecomposition
  quadraticCovariation --> girsanovCanonicalDecomposition
  stochasticExponential --> girsanovCanonicalDecomposition
  compensator --> girsanovCanonicalDecomposition
  jumpIntegralLocalMartingale --> girsanovCanonicalDecomposition
  localMartingaleIntegrator --> girsanovCanonicalDecomposition
  quadraticCovariation --> girsanovCanonicalDecomposition
  specialSemimartingale --> girsanovCanonicalDecomposition
  stochasticExponentialEquation --> girsanovCanonicalDecomposition
  stochasticLogarithm --> girsanovCanonicalDecomposition
  brownianFamily --> itoFormulaFamilyC12
  brownianMotion --> itoFormulaFamilyC12
  filteredBrownianMotion --> itoFormulaFamilyC12
  fullHorizonItoIntegral --> itoFormulaFamilyC12
  itoIntegralClm --> itoFormulaFamilyC12
  localItoPathwiseSquareIntegrable --> itoFormulaFamilyC12
  pathCovariation --> itoFormulaFamilyC12
  simpleItoIntegral --> itoFormulaFamilyC12
  isometryExtension --> itoFormulaFamilyC12
  itoFormulaLocalContdiff --> itoFormulaFamilyC12
  pathwiseItoFormula --> itoFormulaFamilyC12
  brownianMotion --> liquidationFirstPassage
  continuousDoleansExponential --> liquidationFirstPassage
  filteredBrownianMotion --> liquidationFirstPassage
  fullHorizonItoIntegral --> liquidationFirstPassage
  gbm --> liquidationFirstPassage
  itoIntegralClm --> liquidationFirstPassage
  mertonDefaultProbability --> liquidationFirstPassage
  standardNormalCdf --> liquidationFirstPassage
  aaveLiquidationKmv --> liquidationFirstPassage
  blackCoxDefault --> liquidationFirstPassage
  girsanovBrownianCharacterisation --> liquidationFirstPassage
  integralOperator --> occupationTimes
  localMartingale --> occupationTimes
  localTime --> occupationTimes
  pathCovariation --> occupationTimes
  quadraticCovariation --> occupationTimes
  itoFormulaContinuousSemimartingales --> occupationTimes
  itoTanakaMeyer --> occupationTimes
  localMartingaleIntegrator --> occupationTimes
  localTimeExists --> occupationTimes
  quadraticCovariation --> occupationTimes
  stochasticFubiniIntegrator --> occupationTimes
  compensator --> optionalDecompositionJumps
  densityProcess --> optionalDecompositionJumps
  emeryTopology --> optionalDecompositionJumps
  integralOperator --> optionalDecompositionJumps
  localMartingale --> optionalDecompositionJumps
  pathCovariation --> optionalDecompositionJumps
  quadraticCovariation --> optionalDecompositionJumps
  sigmaMartingale --> optionalDecompositionJumps
  stochasticExponential --> optionalDecompositionJumps
  stochasticIntegralGeneral --> optionalDecompositionJumps
  bichtelerDellacherie --> optionalDecompositionJumps
  compensator --> optionalDecompositionJumps
  jumpIntegralLocalMartingale --> optionalDecompositionJumps
  krepsYan --> optionalDecompositionJumps
  localMartingaleIntegrator --> optionalDecompositionJumps
  quadraticCovariation --> optionalDecompositionJumps
  specialSemimartingale --> optionalDecompositionJumps
  stochasticExponentialEquation --> optionalDecompositionJumps
  vectorIntegralClosed --> optionalDecompositionJumps
  wealthProcessesEmery --> optionalDecompositionJumps
  compensator --> predictableBracketIsometry
  emeryTopology --> predictableBracketIsometry
  integralOperator --> predictableBracketIsometry
  localMartingale --> predictableBracketIsometry
  pathCovariation --> predictableBracketIsometry
  predictableBracket --> predictableBracketIsometry
  quadraticCovariation --> predictableBracketIsometry
  sigmaMartingale --> predictableBracketIsometry
  stochasticIntegralGeneral --> predictableBracketIsometry
  compensator --> predictableBracketIsometry
  doobMaximalInequality --> predictableBracketIsometry
  jumpIntegralLocalMartingale --> predictableBracketIsometry
  localMartingaleIntegrator --> predictableBracketIsometry
  quadraticCovariation --> predictableBracketIsometry
  brownianFamily --> sabrRightTailCorrection
  brownianMotion --> sabrRightTailCorrection
  filteredBrownianMotion --> sabrRightTailCorrection
  fullHorizonItoIntegral --> sabrRightTailCorrection
  itoIntegralClm --> sabrRightTailCorrection
  localItoPathwiseSquareIntegrable --> sabrRightTailCorrection
  sabrModel --> sabrRightTailCorrection
  simpleItoIntegral --> sabrRightTailCorrection
  isometryExtension --> sabrRightTailCorrection
  itoFormulaFamilyLocalEnergy --> sabrRightTailCorrection
  itoIntegralMartingale --> sabrRightTailCorrection
  stateEquationComparison --> sabrRightTailCorrection
  emeryTopology --> semimartingaleEquation
  integralOperator --> semimartingaleEquation
  localMartingale --> semimartingaleEquation
  pathCovariation --> semimartingaleEquation
  quadraticCovariation --> semimartingaleEquation
  stochasticIntegralGeneral --> semimartingaleEquation
  bichtelerDellacherie --> semimartingaleEquation
  doobMaximalInequality --> semimartingaleEquation
  generalSemimartingaleIntegral --> semimartingaleEquation
  jumpIntegralLocalMartingale --> semimartingaleEquation
  localMartingaleIntegrator --> semimartingaleEquation
  quadraticCovariation --> semimartingaleEquation
  specialSemimartingale --> semimartingaleEquation
  bipolarL0 --> superhedgingPolar
  discreteSuperhedgingDuality --> superhedgingPolar
  integrableSuperhedging --> superhedgingPolar
  jumpSuperhedging --> superhedgingPolar
  brownianFamily --> yamadaWatanabe
  brownianMotion --> yamadaWatanabe
  filteredBrownianMotion --> yamadaWatanabe
  fullHorizonItoIntegral --> yamadaWatanabe
  itoIntegralClm --> yamadaWatanabe
  localItoPathwiseSquareIntegrable --> yamadaWatanabe
  sdePathwiseUniqueness --> yamadaWatanabe
  sdeUniquenessInLaw --> yamadaWatanabe
  sdeWeakSolution --> yamadaWatanabe
  simpleItoIntegral --> yamadaWatanabe
  isometryExtension --> yamadaWatanabe
  emeryTopology --> indifferencePriceSuperhedgingLimit
  entropyProjection --> indifferencePriceSuperhedgingLimit
  hedgedEntropicRisk --> indifferencePriceSuperhedgingLimit
  integralOperator --> indifferencePriceSuperhedgingLimit
  localMartingale --> indifferencePriceSuperhedgingLimit
  sigmaMartingale --> indifferencePriceSuperhedgingLimit
  stochasticIntegralGeneral --> indifferencePriceSuperhedgingLimit
  anselStricker --> indifferencePriceSuperhedgingLimit
  csiszarInequality --> indifferencePriceSuperhedgingLimit
  entropicGibbsGap --> indifferencePriceSuperhedgingLimit
  entropyProjection --> indifferencePriceSuperhedgingLimit
  exponentialEntropyDuality --> indifferencePriceSuperhedgingLimit
  jumpIntegralLocalMartingale --> indifferencePriceSuperhedgingLimit
  jumpSuperhedging --> indifferencePriceSuperhedgingLimit
  localMartingaleIntegrator --> indifferencePriceSuperhedgingLimit
  minimalEntropyMartingaleMeasure --> indifferencePriceSuperhedgingLimit
  brownianFamily --> itoFormulaPredictableCoefficients
  brownianMotion --> itoFormulaPredictableCoefficients
  filteredBrownianMotion --> itoFormulaPredictableCoefficients
  fullHorizonItoIntegral --> itoFormulaPredictableCoefficients
  itoIntegralClm --> itoFormulaPredictableCoefficients
  localItoPathwiseSquareIntegrable --> itoFormulaPredictableCoefficients
  simpleItoIntegral --> itoFormulaPredictableCoefficients
  doobMaximalInequality --> itoFormulaPredictableCoefficients
  isometryExtension --> itoFormulaPredictableCoefficients
  itoFormulaFamilyC12 --> itoFormulaPredictableCoefficients
  brownianMotion --> jumpRiskPremium
  densityProcess --> jumpRiskPremium
  filteredBrownianMotion --> jumpRiskPremium
  integralOperator --> jumpRiskPremium
  jumpDiffusionDrivers --> jumpRiskPremium
  jumpDiffusionLogReturn --> jumpRiskPremium
  localMartingale --> jumpRiskPremium
  market --> jumpRiskPremium
  markovMartingale --> jumpRiskPremium
  pathCovariation --> jumpRiskPremium
  poissonProcess --> jumpRiskPremium
  pricingMeasure --> jumpRiskPremium
  quadraticCovariation --> jumpRiskPremium
  stochasticExponential --> jumpRiskPremium
  compoundPoissonMgf --> jumpRiskPremium
  compoundPoissonWald --> jumpRiskPremium
  continuousMartingaleBracket --> jumpRiskPremium
  doobMaximalInequality --> jumpRiskPremium
  finiteVariationLocalMartingale --> jumpRiskPremium
  girsanovCanonicalDecomposition --> jumpRiskPremium
  isometryExtension --> jumpRiskPremium
  jumpDiffusionPriceEquation --> jumpRiskPremium
  jumpIntegralLocalMartingale --> jumpRiskPremium
  localMartingaleIntegral --> jumpRiskPremium
  localMartingaleIntegrator --> jumpRiskPremium
  mertonRiskNeutralDrift --> jumpRiskPremium
  quadraticCovariation --> jumpRiskPremium
  semimartingaleIntegral --> jumpRiskPremium
  stochasticExponentialEquation --> jumpRiskPremium
  stochasticLogarithm --> jumpRiskPremium
  admissibleGain --> kramkovSchachermayer
  localMartingale --> kramkovSchachermayer
  nflvr --> kramkovSchachermayer
  utilityConjugate --> kramkovSchachermayer
  abstractUtilityDuality --> kramkovSchachermayer
  continuousNflvr --> kramkovSchachermayer
  integrableSuperhedging --> kramkovSchachermayer
  krepsYan --> kramkovSchachermayer
  superhedgingPolar --> kramkovSchachermayer
  emeryTopology --> kunitaWatanabeDecomposition
  integralOperator --> kunitaWatanabeDecomposition
  localMartingale --> kunitaWatanabeDecomposition
  predictableBracket --> kunitaWatanabeDecomposition
  quadraticCovariation --> kunitaWatanabeDecomposition
  sigmaMartingale --> kunitaWatanabeDecomposition
  stochasticIntegralGeneral --> kunitaWatanabeDecomposition
  doobMaximalInequality --> kunitaWatanabeDecomposition
  jumpIntegralLocalMartingale --> kunitaWatanabeDecomposition
  localMartingaleIntegrator --> kunitaWatanabeDecomposition
  martingaleConvergence --> kunitaWatanabeDecomposition
  predictableBracketIsometry --> kunitaWatanabeDecomposition
  quadraticCovariation --> kunitaWatanabeDecomposition
  vectorIntegralClosed --> kunitaWatanabeDecomposition
  blackScholesLaw --> lmmConstruction
  brownianFamily --> lmmConstruction
  brownianMotion --> lmmConstruction
  brownianNaturalFiltration --> lmmConstruction
  continuousDoleansExponential --> lmmConstruction
  contract --> lmmConstruction
  contractValue --> lmmConstruction
  filteredBrownianMotion --> lmmConstruction
  fullHorizonItoIntegral --> lmmConstruction
  itoIntegralClm --> lmmConstruction
  localItoPathwiseSquareIntegrable --> lmmConstruction
  simpleForwardRate --> lmmConstruction
  simpleItoIntegral --> lmmConstruction
  standardNormalCdf --> lmmConstruction
  wienerIntegral --> lmmConstruction
  black76Caplet --> lmmConstruction
  forwardMeasure --> lmmConstruction
  girsanovBrownianCharacterisation --> lmmConstruction
  isometryExtension --> lmmConstruction
  itoFormulaFamilyC12 --> lmmConstruction
  lmmForwardMartingale --> lmmConstruction
  compensator --> marketPriceOfRiskJumps
  densityProcess --> marketPriceOfRiskJumps
  integralOperator --> marketPriceOfRiskJumps
  localMartingale --> marketPriceOfRiskJumps
  pathCovariation --> marketPriceOfRiskJumps
  predictableBracket --> marketPriceOfRiskJumps
  quadraticCovariation --> marketPriceOfRiskJumps
  stochasticExponential --> marketPriceOfRiskJumps
  compensator --> marketPriceOfRiskJumps
  girsanovCanonicalDecomposition --> marketPriceOfRiskJumps
  jumpIntegralLocalMartingale --> marketPriceOfRiskJumps
  localMartingaleIntegrator --> marketPriceOfRiskJumps
  predictableDensity --> marketPriceOfRiskJumps
  quadraticCovariation --> marketPriceOfRiskJumps
  stochasticExponentialEquation --> marketPriceOfRiskJumps
  stochasticLogarithm --> marketPriceOfRiskJumps
  admissibleGain --> robustUtilityDuality
  localMartingale --> robustUtilityDuality
  nflvr --> robustUtilityDuality
  utilityConjugate --> robustUtilityDuality
  abstractUtilityDuality --> robustUtilityDuality
  bipolarL0 --> robustUtilityDuality
  continuousNflvr --> robustUtilityDuality
  integrableSuperhedging --> robustUtilityDuality
  krepsYan --> robustUtilityDuality
  superhedgingPolar --> robustUtilityDuality
  brownianFamily --> sabrFarDigital
  brownianMotion --> sabrFarDigital
  contract --> sabrFarDigital
  contractValue --> sabrFarDigital
  filteredBrownianMotion --> sabrFarDigital
  fullHorizonItoIntegral --> sabrFarDigital
  itoIntegralClm --> sabrFarDigital
  localItoPathwiseSquareIntegrable --> sabrFarDigital
  market --> sabrFarDigital
  pricingFunctional --> sabrFarDigital
  sabrModel --> sabrFarDigital
  simpleItoIntegral --> sabrFarDigital
  isometryExtension --> sabrFarDigital
  itoFormulaFamilyLocalEnergy --> sabrFarDigital
  itoIntegralMartingale --> sabrFarDigital
  sabrRightTailCorrection --> sabrFarDigital
  stateEquationComparison --> sabrFarDigital
  emeryTopology --> secondFtapJumps
  integralOperator --> secondFtapJumps
  localMartingale --> secondFtapJumps
  sigmaMartingale --> secondFtapJumps
  stochasticIntegralGeneral --> secondFtapJumps
  delbaenSchachermayer --> secondFtapJumps
  delbaenSchachermayerSigma --> secondFtapJumps
  jumpIntegralLocalMartingale --> secondFtapJumps
  localMartingaleIntegrator --> secondFtapJumps
  martingaleIntegralsClosed --> secondFtapJumps
  emeryTopology --> semimartingaleEquationStability
  integralOperator --> semimartingaleEquationStability
  localMartingale --> semimartingaleEquationStability
  pathCovariation --> semimartingaleEquationStability
  quadraticCovariation --> semimartingaleEquationStability
  stochasticIntegralGeneral --> semimartingaleEquationStability
  bichtelerDellacherie --> semimartingaleEquationStability
  doobMaximalInequality --> semimartingaleEquationStability
  jumpIntegralLocalMartingale --> semimartingaleEquationStability
  localMartingaleIntegrator --> semimartingaleEquationStability
  quadraticCovariation --> semimartingaleEquationStability
  semimartingaleEquation --> semimartingaleEquationStability
  specialSemimartingale --> semimartingaleEquationStability
  compensator --> unboundedJumpSuperhedging
  densityProcess --> unboundedJumpSuperhedging
  emeryTopology --> unboundedJumpSuperhedging
  integralOperator --> unboundedJumpSuperhedging
  localMartingale --> unboundedJumpSuperhedging
  pathCovariation --> unboundedJumpSuperhedging
  quadraticCovariation --> unboundedJumpSuperhedging
  sigmaMartingale --> unboundedJumpSuperhedging
  stochasticExponential --> unboundedJumpSuperhedging
  stochasticIntegralGeneral --> unboundedJumpSuperhedging
  bichtelerDellacherie --> unboundedJumpSuperhedging
  compensator --> unboundedJumpSuperhedging
  delbaenSchachermayerSigma --> unboundedJumpSuperhedging
  jumpIntegralLocalMartingale --> unboundedJumpSuperhedging
  jumpSuperhedging --> unboundedJumpSuperhedging
  krepsYan --> unboundedJumpSuperhedging
  localMartingaleIntegrator --> unboundedJumpSuperhedging
  quadraticCovariation --> unboundedJumpSuperhedging
  specialSemimartingale --> unboundedJumpSuperhedging
  stochasticExponentialEquation --> unboundedJumpSuperhedging
  vectorIntegralClosed --> unboundedJumpSuperhedging
  wealthProcessesEmery --> unboundedJumpSuperhedging
  americanPrice --> americanPutBoundaryContinuous
  americanPutValue --> americanPutBoundaryContinuous
  brownianFamily --> americanPutBoundaryContinuous
  brownianMotion --> americanPutBoundaryContinuous
  contract --> americanPutBoundaryContinuous
  contractValue --> americanPutBoundaryContinuous
  filteredBrownianMotion --> americanPutBoundaryContinuous
  fullHorizonItoIntegral --> americanPutBoundaryContinuous
  heatSolution --> americanPutBoundaryContinuous
  itoDifferential --> americanPutBoundaryContinuous
  itoIntegralClm --> americanPutBoundaryContinuous
  localItoPathwiseSquareIntegrable --> americanPutBoundaryContinuous
  localMartingale --> americanPutBoundaryContinuous
  market --> americanPutBoundaryContinuous
  pricingMeasure --> americanPutBoundaryContinuous
  simpleItoIntegral --> americanPutBoundaryContinuous
  snellEnvelope --> americanPutBoundaryContinuous
  stoppingRule --> americanPutBoundaryContinuous
  americanPutOptimalExercise --> americanPutBoundaryContinuous
  bermudanApproximation --> americanPutBoundaryContinuous
  exponentialMartingaleIndependentIncrements --> americanPutBoundaryContinuous
  feynmanKacHeatEq --> americanPutBoundaryContinuous
  isometryExtension --> americanPutBoundaryContinuous
  itoFormulaPredictableCoefficients --> americanPutBoundaryContinuous
  stoppedLocalItoEnergy --> americanPutBoundaryContinuous
  americanPutFreeBoundaryProblem --> americanPutClassicalVerification
  americanPutValue --> americanPutClassicalVerification
  brownianFamily --> americanPutClassicalVerification
  brownianMotion --> americanPutClassicalVerification
  filteredBrownianMotion --> americanPutClassicalVerification
  fullHorizonItoIntegral --> americanPutClassicalVerification
  heatSolution --> americanPutClassicalVerification
  itoDifferential --> americanPutClassicalVerification
  itoIntegralClm --> americanPutClassicalVerification
  localItoPathwiseSquareIntegrable --> americanPutClassicalVerification
  localMartingale --> americanPutClassicalVerification
  simpleItoIntegral --> americanPutClassicalVerification
  stoppingRule --> americanPutClassicalVerification
  feynmanKacHeatEq --> americanPutClassicalVerification
  isometryExtension --> americanPutClassicalVerification
  itoFormulaPredictableCoefficients --> americanPutClassicalVerification
  stoppedLocalItoEnergy --> americanPutClassicalVerification
  americanPrice --> americanPutPremiumIntegral
  americanPutValue --> americanPutPremiumIntegral
  blackScholesLaw --> americanPutPremiumIntegral
  brownianFamily --> americanPutPremiumIntegral
  brownianMotion --> americanPutPremiumIntegral
  contract --> americanPutPremiumIntegral
  contractValue --> americanPutPremiumIntegral
  filteredBrownianMotion --> americanPutPremiumIntegral
  fullHorizonItoIntegral --> americanPutPremiumIntegral
  heatSolution --> americanPutPremiumIntegral
  itoDifferential --> americanPutPremiumIntegral
  itoIntegralClm --> americanPutPremiumIntegral
  localItoPathwiseSquareIntegrable --> americanPutPremiumIntegral
  localMartingale --> americanPutPremiumIntegral
  market --> americanPutPremiumIntegral
  pricingMeasure --> americanPutPremiumIntegral
  simpleItoIntegral --> americanPutPremiumIntegral
  snellEnvelope --> americanPutPremiumIntegral
  standardNormalCdf --> americanPutPremiumIntegral
  stoppingRule --> americanPutPremiumIntegral
  americanPutDominatesEuropean --> americanPutPremiumIntegral
  americanPutOptimalExercise --> americanPutPremiumIntegral
  bermudanApproximation --> americanPutPremiumIntegral
  exponentialMartingaleIndependentIncrements --> americanPutPremiumIntegral
  feynmanKacHeatEq --> americanPutPremiumIntegral
  isometryExtension --> americanPutPremiumIntegral
  itoFormulaPredictableCoefficients --> americanPutPremiumIntegral
  stoppedLocalItoEnergy --> americanPutPremiumIntegral
  americanPrice --> americanPutSmoothFit
  americanPutValue --> americanPutSmoothFit
  brownianFamily --> americanPutSmoothFit
  brownianMotion --> americanPutSmoothFit
  contract --> americanPutSmoothFit
  contractValue --> americanPutSmoothFit
  filteredBrownianMotion --> americanPutSmoothFit
  fullHorizonItoIntegral --> americanPutSmoothFit
  heatSolution --> americanPutSmoothFit
  itoDifferential --> americanPutSmoothFit
  itoIntegralClm --> americanPutSmoothFit
  localItoPathwiseSquareIntegrable --> americanPutSmoothFit
  localMartingale --> americanPutSmoothFit
  market --> americanPutSmoothFit
  pricingMeasure --> americanPutSmoothFit
  simpleItoIntegral --> americanPutSmoothFit
  snellEnvelope --> americanPutSmoothFit
  stoppingRule --> americanPutSmoothFit
  americanPutOptimalExercise --> americanPutSmoothFit
  bermudanApproximation --> americanPutSmoothFit
  exponentialMartingaleIndependentIncrements --> americanPutSmoothFit
  feynmanKacHeatEq --> americanPutSmoothFit
  isometryExtension --> americanPutSmoothFit
  itoFormulaPredictableCoefficients --> americanPutSmoothFit
  stoppedLocalItoEnergy --> americanPutSmoothFit
  brownianFamily --> dupireZeroRates
  brownianMotion --> dupireZeroRates
  callTransform --> dupireZeroRates
  filteredBrownianMotion --> dupireZeroRates
  fullHorizonItoIntegral --> dupireZeroRates
  itoDifferential --> dupireZeroRates
  itoIntegralClm --> dupireZeroRates
  localItoPathwiseSquareIntegrable --> dupireZeroRates
  localMartingale --> dupireZeroRates
  simpleItoIntegral --> dupireZeroRates
  carrMadan --> dupireZeroRates
  doobMaximalInequality --> dupireZeroRates
  isometryExtension --> dupireZeroRates
  itoFormulaPredictableCoefficients --> dupireZeroRates
  stoppedLocalItoEnergy --> dupireZeroRates
  brownianFamily --> dynkinFormulaBoundedItoProcess
  brownianMotion --> dynkinFormulaBoundedItoProcess
  filteredBrownianMotion --> dynkinFormulaBoundedItoProcess
  fullHorizonItoIntegral --> dynkinFormulaBoundedItoProcess
  itoIntegralClm --> dynkinFormulaBoundedItoProcess
  localItoPathwiseSquareIntegrable --> dynkinFormulaBoundedItoProcess
  simpleItoIntegral --> dynkinFormulaBoundedItoProcess
  isometryExtension --> dynkinFormulaBoundedItoProcess
  itoFormulaPredictableCoefficients --> dynkinFormulaBoundedItoProcess
  brownianFamily --> gyongyMimicking
  brownianMotion --> gyongyMimicking
  filteredBrownianMotion --> gyongyMimicking
  fullHorizonItoIntegral --> gyongyMimicking
  itoDifferential --> gyongyMimicking
  itoIntegralClm --> gyongyMimicking
  localItoPathwiseSquareIntegrable --> gyongyMimicking
  localMartingale --> gyongyMimicking
  simpleItoIntegral --> gyongyMimicking
  weakForwardFlow --> gyongyMimicking
  doobMaximalInequality --> gyongyMimicking
  isometryExtension --> gyongyMimicking
  itoFormulaPredictableCoefficients --> gyongyMimicking
  stoppedLocalItoEnergy --> gyongyMimicking
  brownianFamily --> hjbVerification
  brownianMotion --> hjbVerification
  filteredBrownianMotion --> hjbVerification
  fullHorizonItoIntegral --> hjbVerification
  itoIntegralClm --> hjbVerification
  localItoPathwiseSquareIntegrable --> hjbVerification
  simpleItoIntegral --> hjbVerification
  doobMaximalInequality --> hjbVerification
  isometryExtension --> hjbVerification
  itoFormulaFamilyC12 --> hjbVerification
  itoFormulaPredictableCoefficients --> hjbVerification
  brownianFamily --> hjmBondDynamics
  brownianMotion --> hjmBondDynamics
  brownianNaturalFiltration --> hjmBondDynamics
  filteredBrownianMotion --> hjmBondDynamics
  fullHorizonItoIntegral --> hjmBondDynamics
  hjmModel --> hjmBondDynamics
  itoDifferential --> hjmBondDynamics
  itoIntegralClm --> hjmBondDynamics
  localItoPathwiseSquareIntegrable --> hjmBondDynamics
  simpleItoIntegral --> hjmBondDynamics
  hjmLogBondDynamics --> hjmBondDynamics
  isometryExtension --> hjmBondDynamics
  itoFormulaPredictableCoefficients --> hjmBondDynamics
  brownianFamily --> itoFormulaC2
  brownianMotion --> itoFormulaC2
  filteredBrownianMotion --> itoFormulaC2
  fullHorizonItoIntegral --> itoFormulaC2
  itoIntegralClm --> itoFormulaC2
  localItoPathwiseSquareIntegrable --> itoFormulaC2
  simpleItoIntegral --> itoFormulaC2
  isometryExtension --> itoFormulaC2
  itoFormulaPredictableCoefficients --> itoFormulaC2
  brownianFamily --> itoProductRule
  brownianMotion --> itoProductRule
  filteredBrownianMotion --> itoProductRule
  fullHorizonItoIntegral --> itoProductRule
  itoDifferential --> itoProductRule
  itoIntegralClm --> itoProductRule
  localItoPathwiseSquareIntegrable --> itoProductRule
  simpleItoIntegral --> itoProductRule
  isometryExtension --> itoProductRule
  itoFormulaPredictableCoefficients --> itoProductRule
  americanPrice --> perpetualAmerican
  americanPutValue --> perpetualAmerican
  brownianFamily --> perpetualAmerican
  brownianMotion --> perpetualAmerican
  contract --> perpetualAmerican
  contractValue --> perpetualAmerican
  filteredBrownianMotion --> perpetualAmerican
  fullHorizonItoIntegral --> perpetualAmerican
  heatSolution --> perpetualAmerican
  itoDifferential --> perpetualAmerican
  itoIntegralClm --> perpetualAmerican
  localItoPathwiseSquareIntegrable --> perpetualAmerican
  localMartingale --> perpetualAmerican
  market --> perpetualAmerican
  pricingMeasure --> perpetualAmerican
  simpleItoIntegral --> perpetualAmerican
  snellEnvelope --> perpetualAmerican
  stoppingRule --> perpetualAmerican
  americanPutOptimalExercise --> perpetualAmerican
  bermudanApproximation --> perpetualAmerican
  exponentialMartingaleIndependentIncrements --> perpetualAmerican
  feynmanKacHeatEq --> perpetualAmerican
  isometryExtension --> perpetualAmerican
  itoFormulaPredictableCoefficients --> perpetualAmerican
  stoppedLocalItoEnergy --> perpetualAmerican
  brownianFamily --> sabrAbsorbedExistence
  brownianMotion --> sabrAbsorbedExistence
  filteredBrownianMotion --> sabrAbsorbedExistence
  fullHorizonItoIntegral --> sabrAbsorbedExistence
  itoIntegralClm --> sabrAbsorbedExistence
  localItoPathwiseSquareIntegrable --> sabrAbsorbedExistence
  sabrModel --> sabrAbsorbedExistence
  simpleItoIntegral --> sabrAbsorbedExistence
  isometryExtension --> sabrAbsorbedExistence
  itoFormulaFamilyLocalEnergy --> sabrAbsorbedExistence
  itoFormulaPredictableCoefficients --> sabrAbsorbedExistence
  brownianFamily --> sabrAbsorbedUniqueness
  brownianMotion --> sabrAbsorbedUniqueness
  filteredBrownianMotion --> sabrAbsorbedUniqueness
  fullHorizonItoIntegral --> sabrAbsorbedUniqueness
  itoIntegralClm --> sabrAbsorbedUniqueness
  localItoPathwiseSquareIntegrable --> sabrAbsorbedUniqueness
  sabrModel --> sabrAbsorbedUniqueness
  simpleItoIntegral --> sabrAbsorbedUniqueness
  isometryExtension --> sabrAbsorbedUniqueness
  itoFormulaFamilyLocalEnergy --> sabrAbsorbedUniqueness
  itoFormulaPredictableCoefficients --> sabrAbsorbedUniqueness
  emeryTopology --> sellerPriceProcess
  integralOperator --> sellerPriceProcess
  localMartingale --> sellerPriceProcess
  sigmaMartingale --> sellerPriceProcess
  stochasticIntegralGeneral --> sellerPriceProcess
  bichtelerDellacherie --> sellerPriceProcess
  jumpIntegralLocalMartingale --> sellerPriceProcess
  krepsYan --> sellerPriceProcess
  localMartingaleIntegrator --> sellerPriceProcess
  unboundedJumpSuperhedging --> sellerPriceProcess
  vectorIntegralClosed --> sellerPriceProcess
  wealthProcessesEmery --> sellerPriceProcess
  compensator --> varianceOptimalHedgeJumps
  emeryTopology --> varianceOptimalHedgeJumps
  integralOperator --> varianceOptimalHedgeJumps
  localMartingale --> varianceOptimalHedgeJumps
  pathCovariation --> varianceOptimalHedgeJumps
  predictableBracket --> varianceOptimalHedgeJumps
  quadraticCovariation --> varianceOptimalHedgeJumps
  stochasticIntegralGeneral --> varianceOptimalHedgeJumps
  compensator --> varianceOptimalHedgeJumps
  doobMaximalInequality --> varianceOptimalHedgeJumps
  jumpIntegralLocalMartingale --> varianceOptimalHedgeJumps
  kunitaWatanabeDecomposition --> varianceOptimalHedgeJumps
  localMartingaleIntegrator --> varianceOptimalHedgeJumps
  quadraticCovariation --> varianceOptimalHedgeJumps
  varianceOptimalHedging --> varianceOptimalHedgeJumps
  americanPrice --> americanPutBoundaryConvex
  americanPutFreeBoundaryProblem --> americanPutBoundaryConvex
  americanPutValue --> americanPutBoundaryConvex
  brownianFamily --> americanPutBoundaryConvex
  brownianMotion --> americanPutBoundaryConvex
  contract --> americanPutBoundaryConvex
  contractValue --> americanPutBoundaryConvex
  filteredBrownianMotion --> americanPutBoundaryConvex
  fullHorizonItoIntegral --> americanPutBoundaryConvex
  heatSolution --> americanPutBoundaryConvex
  itoDifferential --> americanPutBoundaryConvex
  itoIntegralClm --> americanPutBoundaryConvex
  localItoPathwiseSquareIntegrable --> americanPutBoundaryConvex
  localMartingale --> americanPutBoundaryConvex
  market --> americanPutBoundaryConvex
  pricingMeasure --> americanPutBoundaryConvex
  simpleItoIntegral --> americanPutBoundaryConvex
  snellEnvelope --> americanPutBoundaryConvex
  stoppingRule --> americanPutBoundaryConvex
  americanPutBoundaryContinuous --> americanPutBoundaryConvex
  americanPutOptimalExercise --> americanPutBoundaryConvex
  bermudanApproximation --> americanPutBoundaryConvex
  exponentialMartingaleIndependentIncrements --> americanPutBoundaryConvex
  feynmanKacHeatEq --> americanPutBoundaryConvex
  isometryExtension --> americanPutBoundaryConvex
  itoFormulaPredictableCoefficients --> americanPutBoundaryConvex
  stoppedLocalItoEnergy --> americanPutBoundaryConvex
  americanPrice --> americanPutBoundaryHypertranscendental
  americanPutFreeBoundaryProblem --> americanPutBoundaryHypertranscendental
  americanPutValue --> americanPutBoundaryHypertranscendental
  brownianFamily --> americanPutBoundaryHypertranscendental
  brownianMotion --> americanPutBoundaryHypertranscendental
  contract --> americanPutBoundaryHypertranscendental
  contractValue --> americanPutBoundaryHypertranscendental
  filteredBrownianMotion --> americanPutBoundaryHypertranscendental
  fullHorizonItoIntegral --> americanPutBoundaryHypertranscendental
  heatSolution --> americanPutBoundaryHypertranscendental
  itoDifferential --> americanPutBoundaryHypertranscendental
  itoIntegralClm --> americanPutBoundaryHypertranscendental
  localItoPathwiseSquareIntegrable --> americanPutBoundaryHypertranscendental
  localMartingale --> americanPutBoundaryHypertranscendental
  market --> americanPutBoundaryHypertranscendental
  pricingMeasure --> americanPutBoundaryHypertranscendental
  simpleItoIntegral --> americanPutBoundaryHypertranscendental
  snellEnvelope --> americanPutBoundaryHypertranscendental
  stoppingRule --> americanPutBoundaryHypertranscendental
  americanPutBoundaryContinuous --> americanPutBoundaryHypertranscendental
  americanPutOptimalExercise --> americanPutBoundaryHypertranscendental
  bermudanApproximation --> americanPutBoundaryHypertranscendental
  exponentialMartingaleIndependentIncrements --> americanPutBoundaryHypertranscendental
  feynmanKacHeatEq --> americanPutBoundaryHypertranscendental
  isometryExtension --> americanPutBoundaryHypertranscendental
  itoFormulaPredictableCoefficients --> americanPutBoundaryHypertranscendental
  stoppedLocalItoEnergy --> americanPutBoundaryHypertranscendental
  americanPrice --> americanPutBoundaryIntegralEquation
  americanPutValue --> americanPutBoundaryIntegralEquation
  blackScholesLaw --> americanPutBoundaryIntegralEquation
  brownianFamily --> americanPutBoundaryIntegralEquation
  brownianMotion --> americanPutBoundaryIntegralEquation
  contract --> americanPutBoundaryIntegralEquation
  contractValue --> americanPutBoundaryIntegralEquation
  filteredBrownianMotion --> americanPutBoundaryIntegralEquation
  fullHorizonItoIntegral --> americanPutBoundaryIntegralEquation
  heatSolution --> americanPutBoundaryIntegralEquation
  itoDifferential --> americanPutBoundaryIntegralEquation
  itoIntegralClm --> americanPutBoundaryIntegralEquation
  localItoPathwiseSquareIntegrable --> americanPutBoundaryIntegralEquation
  localMartingale --> americanPutBoundaryIntegralEquation
  market --> americanPutBoundaryIntegralEquation
  pricingMeasure --> americanPutBoundaryIntegralEquation
  simpleItoIntegral --> americanPutBoundaryIntegralEquation
  snellEnvelope --> americanPutBoundaryIntegralEquation
  standardNormalCdf --> americanPutBoundaryIntegralEquation
  stoppingRule --> americanPutBoundaryIntegralEquation
  americanPutOptimalExercise --> americanPutBoundaryIntegralEquation
  americanPutPremiumIntegral --> americanPutBoundaryIntegralEquation
  bermudanApproximation --> americanPutBoundaryIntegralEquation
  exponentialMartingaleIndependentIncrements --> americanPutBoundaryIntegralEquation
  feynmanKacHeatEq --> americanPutBoundaryIntegralEquation
  isometryExtension --> americanPutBoundaryIntegralEquation
  itoFormulaPredictableCoefficients --> americanPutBoundaryIntegralEquation
  stoppedLocalItoEnergy --> americanPutBoundaryIntegralEquation
  americanPrice --> americanPutSmoothBoundary
  americanPutFreeBoundaryProblem --> americanPutSmoothBoundary
  americanPutValue --> americanPutSmoothBoundary
  brownianFamily --> americanPutSmoothBoundary
  brownianMotion --> americanPutSmoothBoundary
  contract --> americanPutSmoothBoundary
  contractValue --> americanPutSmoothBoundary
  filteredBrownianMotion --> americanPutSmoothBoundary
  fullHorizonItoIntegral --> americanPutSmoothBoundary
  heatSolution --> americanPutSmoothBoundary
  itoDifferential --> americanPutSmoothBoundary
  itoIntegralClm --> americanPutSmoothBoundary
  localItoPathwiseSquareIntegrable --> americanPutSmoothBoundary
  localMartingale --> americanPutSmoothBoundary
  market --> americanPutSmoothBoundary
  pricingMeasure --> americanPutSmoothBoundary
  simpleItoIntegral --> americanPutSmoothBoundary
  snellEnvelope --> americanPutSmoothBoundary
  stoppingRule --> americanPutSmoothBoundary
  americanPutBoundaryContinuous --> americanPutSmoothBoundary
  americanPutOptimalExercise --> americanPutSmoothBoundary
  bermudanApproximation --> americanPutSmoothBoundary
  exponentialMartingaleIndependentIncrements --> americanPutSmoothBoundary
  feynmanKacHeatEq --> americanPutSmoothBoundary
  isometryExtension --> americanPutSmoothBoundary
  itoFormulaPredictableCoefficients --> americanPutSmoothBoundary
  stoppedLocalItoEnergy --> americanPutSmoothBoundary
  brownianFamily --> discountedPricingEquation
  brownianMotion --> discountedPricingEquation
  filteredBrownianMotion --> discountedPricingEquation
  fullHorizonItoIntegral --> discountedPricingEquation
  itoDifferential --> discountedPricingEquation
  itoIntegralClm --> discountedPricingEquation
  localItoPathwiseSquareIntegrable --> discountedPricingEquation
  localMartingale --> discountedPricingEquation
  simpleItoIntegral --> discountedPricingEquation
  isometryExtension --> discountedPricingEquation
  itoFormulaFamilyC12 --> discountedPricingEquation
  itoFormulaPredictableCoefficients --> discountedPricingEquation
  itoProductRule --> discountedPricingEquation
  stoppedLocalItoEnergy --> discountedPricingEquation
  brownianFamily --> gbmSdeSolution
  brownianMotion --> gbmSdeSolution
  filteredBrownianMotion --> gbmSdeSolution
  fullHorizonItoIntegral --> gbmSdeSolution
  gbm --> gbmSdeSolution
  itoDifferential --> gbmSdeSolution
  itoIntegralClm --> gbmSdeSolution
  localItoPathwiseSquareIntegrable --> gbmSdeSolution
  sdeWeakSolution --> gbmSdeSolution
  simpleItoIntegral --> gbmSdeSolution
  isometryExtension --> gbmSdeSolution
  itoFormulaPredictableCoefficients --> gbmSdeSolution
  itoProductRule --> gbmSdeSolution
  brownianFamily --> hjbVerificationInfiniteHorizon
  brownianMotion --> hjbVerificationInfiniteHorizon
  filteredBrownianMotion --> hjbVerificationInfiniteHorizon
  fullHorizonItoIntegral --> hjbVerificationInfiniteHorizon
  itoIntegralClm --> hjbVerificationInfiniteHorizon
  localItoPathwiseSquareIntegrable --> hjbVerificationInfiniteHorizon
  simpleItoIntegral --> hjbVerificationInfiniteHorizon
  doobMaximalInequality --> hjbVerificationInfiniteHorizon
  hjbVerification --> hjbVerificationInfiniteHorizon
  isometryExtension --> hjbVerificationInfiniteHorizon
  itoFormulaFamilyC12 --> hjbVerificationInfiniteHorizon
  brownianFamily --> hjmBondMarket
  brownianMotion --> hjmBondMarket
  brownianNaturalFiltration --> hjmBondMarket
  continuousDoleansExponential --> hjmBondMarket
  filteredBrownianMotion --> hjmBondMarket
  fullHorizonItoIntegral --> hjmBondMarket
  hjmModel --> hjmBondMarket
  itoDifferential --> hjmBondMarket
  itoIntegralClm --> hjmBondMarket
  localItoPathwiseSquareIntegrable --> hjmBondMarket
  market --> hjmBondMarket
  pricingMeasure --> hjmBondMarket
  simpleItoIntegral --> hjmBondMarket
  hjmBondDynamics --> hjmBondMarket
  hjmLogBondDynamics --> hjmBondMarket
  isometryExtension --> hjmBondMarket
  itoFormulaPredictableCoefficients --> hjmBondMarket
  itoIntegralMartingale --> hjmBondMarket
  brownianFamily --> hjmDriftCondition
  brownianMotion --> hjmDriftCondition
  brownianNaturalFiltration --> hjmDriftCondition
  filteredBrownianMotion --> hjmDriftCondition
  fullHorizonItoIntegral --> hjmDriftCondition
  hjmModel --> hjmDriftCondition
  itoDifferential --> hjmDriftCondition
  itoIntegralClm --> hjmDriftCondition
  localItoPathwiseSquareIntegrable --> hjmDriftCondition
  localMartingale --> hjmDriftCondition
  simpleItoIntegral --> hjmDriftCondition
  hjmBondDynamics --> hjmDriftCondition
  hjmLogBondDynamics --> hjmDriftCondition
  isometryExtension --> hjmDriftCondition
  itoFormulaPredictableCoefficients --> hjmDriftCondition
  itoProcessLocalMartingaleIffZeroDrift --> hjmDriftCondition
  brownianFamily --> itoIntegralMoments
  brownianMotion --> itoIntegralMoments
  filteredBrownianMotion --> itoIntegralMoments
  fullHorizonItoIntegral --> itoIntegralMoments
  itoDifferential --> itoIntegralMoments
  itoIntegralClm --> itoIntegralMoments
  localItoPathwiseSquareIntegrable --> itoIntegralMoments
  localMartingale --> itoIntegralMoments
  simpleItoIntegral --> itoIntegralMoments
  burkholderDavisGundy --> itoIntegralMoments
  doobMaximalInequality --> itoIntegralMoments
  isometryExtension --> itoIntegralMoments
  itoProcessLocalMartingaleIffZeroDrift --> itoIntegralMoments
  itoProductRule --> itoIntegralMoments
  stoppedLocalItoEnergy --> itoIntegralMoments
  brownianFamily --> marketDupire
  contract --> marketDupire
  contractValue --> marketDupire
  itoDifferential --> marketDupire
  market --> marketDupire
  pricingFunctional --> marketDupire
  dupireZeroRates --> marketDupire
  brownianFamily --> martingaleRepresentationVector
  brownianMotion --> martingaleRepresentationVector
  brownianNaturalFiltration --> martingaleRepresentationVector
  filteredBrownianMotion --> martingaleRepresentationVector
  fullHorizonItoIntegral --> martingaleRepresentationVector
  itoIntegralClm --> martingaleRepresentationVector
  localItoPathwiseSquareIntegrable --> martingaleRepresentationVector
  simpleItoIntegral --> martingaleRepresentationVector
  exponentialMartingaleIndependentIncrements --> martingaleRepresentationVector
  isometryExtension --> martingaleRepresentationVector
  itoFormulaC2 --> martingaleRepresentationVector
  brownianFamily --> mertonAdaptedStrategies
  brownianMotion --> mertonAdaptedStrategies
  filteredBrownianMotion --> mertonAdaptedStrategies
  fullHorizonItoIntegral --> mertonAdaptedStrategies
  itoDifferential --> mertonAdaptedStrategies
  itoIntegralClm --> mertonAdaptedStrategies
  localItoPathwiseSquareIntegrable --> mertonAdaptedStrategies
  simpleItoIntegral --> mertonAdaptedStrategies
  doobMaximalInequality --> mertonAdaptedStrategies
  hjbVerification --> mertonAdaptedStrategies
  isometryExtension --> mertonAdaptedStrategies
  itoFormulaFamilyC12 --> mertonAdaptedStrategies
  itoFormulaPredictableCoefficients --> mertonAdaptedStrategies
  mertonPortfolioFraction --> mertonAdaptedStrategies
  brownianFamily --> mertonExponentialConstraints
  brownianMotion --> mertonExponentialConstraints
  filteredBrownianMotion --> mertonExponentialConstraints
  fullHorizonItoIntegral --> mertonExponentialConstraints
  itoDifferential --> mertonExponentialConstraints
  itoIntegralClm --> mertonExponentialConstraints
  localItoPathwiseSquareIntegrable --> mertonExponentialConstraints
  localMartingale --> mertonExponentialConstraints
  simpleItoIntegral --> mertonExponentialConstraints
  doobMaximalInequality --> mertonExponentialConstraints
  isometryExtension --> mertonExponentialConstraints
  itoFormulaPredictableCoefficients --> mertonExponentialConstraints
  itoProcessLocalMartingaleIffZeroDrift --> mertonExponentialConstraints
  itoProductRule --> mertonExponentialConstraints
  kazamakiBmo --> mertonExponentialConstraints
  stoppedLocalItoEnergy --> mertonExponentialConstraints
  brownianFamily --> sdeLipschitzSolution
  brownianMotion --> sdeLipschitzSolution
  filteredBrownianMotion --> sdeLipschitzSolution
  fullHorizonItoIntegral --> sdeLipschitzSolution
  itoDifferential --> sdeLipschitzSolution
  itoIntegralClm --> sdeLipschitzSolution
  localItoPathwiseSquareIntegrable --> sdeLipschitzSolution
  localMartingale --> sdeLipschitzSolution
  simpleItoIntegral --> sdeLipschitzSolution
  burkholderDavisGundy --> sdeLipschitzSolution
  doobMaximalInequality --> sdeLipschitzSolution
  isometryExtension --> sdeLipschitzSolution
  itoProcessLocalMartingaleIffZeroDrift --> sdeLipschitzSolution
  itoProductRule --> sdeLipschitzSolution
  stoppedLocalItoEnergy --> sdeLipschitzSolution
  brownianFamily --> selfFinancingNumeraireInvariance
  brownianMotion --> selfFinancingNumeraireInvariance
  filteredBrownianMotion --> selfFinancingNumeraireInvariance
  fullHorizonItoIntegral --> selfFinancingNumeraireInvariance
  itoDifferential --> selfFinancingNumeraireInvariance
  itoIntegralClm --> selfFinancingNumeraireInvariance
  localItoPathwiseSquareIntegrable --> selfFinancingNumeraireInvariance
  selfFinancingPortfolio --> selfFinancingNumeraireInvariance
  simpleItoIntegral --> selfFinancingNumeraireInvariance
  isometryExtension --> selfFinancingNumeraireInvariance
  itoFormulaPredictableCoefficients --> selfFinancingNumeraireInvariance
  itoProductRule --> selfFinancingNumeraireInvariance
  brownianFamily --> stochasticVolterraLipschitz
  brownianMotion --> stochasticVolterraLipschitz
  filteredBrownianMotion --> stochasticVolterraLipschitz
  fullHorizonItoIntegral --> stochasticVolterraLipschitz
  itoDifferential --> stochasticVolterraLipschitz
  itoIntegralClm --> stochasticVolterraLipschitz
  localItoPathwiseSquareIntegrable --> stochasticVolterraLipschitz
  localMartingale --> stochasticVolterraLipschitz
  simpleItoIntegral --> stochasticVolterraLipschitz
  stochasticVolterraEquation --> stochasticVolterraLipschitz
  burkholderDavisGundy --> stochasticVolterraLipschitz
  isometryExtension --> stochasticVolterraLipschitz
  itoProcessLocalMartingaleIffZeroDrift --> stochasticVolterraLipschitz
  itoProductRule --> stochasticVolterraLipschitz
  stoppedLocalItoEnergy --> stochasticVolterraLipschitz
  brownianFamily --> unitBallPathwiseUniqueness
  brownianMotion --> unitBallPathwiseUniqueness
  filteredBrownianMotion --> unitBallPathwiseUniqueness
  localItoPathwiseSquareIntegrable --> unitBallPathwiseUniqueness
  sdePathwiseUniqueness --> unitBallPathwiseUniqueness
  dynkinFormulaBoundedItoProcess --> unitBallPathwiseUniqueness
  osgoodLemma --> unitBallPathwiseUniqueness
  brownianFamily --> brownianVarianceOptimalHedge
  brownianMotion --> brownianVarianceOptimalHedge
  brownianNaturalFiltration --> brownianVarianceOptimalHedge
  filteredBrownianMotion --> brownianVarianceOptimalHedge
  fullHorizonItoIntegral --> brownianVarianceOptimalHedge
  itoIntegralClm --> brownianVarianceOptimalHedge
  simpleItoIntegral --> brownianVarianceOptimalHedge
  isometryExtension --> brownianVarianceOptimalHedge
  martingaleRepresentationVector --> brownianVarianceOptimalHedge
  brownianFamily --> bsDiscountedStock
  brownianMotion --> bsDiscountedStock
  filteredBrownianMotion --> bsDiscountedStock
  fullHorizonItoIntegral --> bsDiscountedStock
  gbm --> bsDiscountedStock
  itoDifferential --> bsDiscountedStock
  itoIntegralClm --> bsDiscountedStock
  localItoPathwiseSquareIntegrable --> bsDiscountedStock
  simpleItoIntegral --> bsDiscountedStock
  gbmSdeSolution --> bsDiscountedStock
  isometryExtension --> bsDiscountedStock
  brownianFamily --> bsdeLipschitz
  brownianMotion --> bsdeLipschitz
  brownianNaturalFiltration --> bsdeLipschitz
  filteredBrownianMotion --> bsdeLipschitz
  fullHorizonItoIntegral --> bsdeLipschitz
  itoDifferential --> bsdeLipschitz
  itoIntegralClm --> bsdeLipschitz
  localItoPathwiseSquareIntegrable --> bsdeLipschitz
  localMartingale --> bsdeLipschitz
  simpleItoIntegral --> bsdeLipschitz
  doobMaximalInequality --> bsdeLipschitz
  isometryExtension --> bsdeLipschitz
  itoFormulaPredictableCoefficients --> bsdeLipschitz
  martingaleRepresentationVector --> bsdeLipschitz
  stoppedLocalItoEnergy --> bsdeLipschitz
  brownianFamily --> discountedPricingEquationMartingale
  brownianMotion --> discountedPricingEquationMartingale
  filteredBrownianMotion --> discountedPricingEquationMartingale
  fullHorizonItoIntegral --> discountedPricingEquationMartingale
  itoDifferential --> discountedPricingEquationMartingale
  itoIntegralClm --> discountedPricingEquationMartingale
  localItoPathwiseSquareIntegrable --> discountedPricingEquationMartingale
  localMartingale --> discountedPricingEquationMartingale
  simpleItoIntegral --> discountedPricingEquationMartingale
  discountedPricingEquation --> discountedPricingEquationMartingale
  isometryExtension --> discountedPricingEquationMartingale
  itoFormulaPredictableCoefficients --> discountedPricingEquationMartingale
  itoProductRule --> discountedPricingEquationMartingale
  stoppedLocalItoEnergy --> discountedPricingEquationMartingale
  blackScholesLaw --> discreteHedgeExpectedShortfall
  brownianFamily --> discreteHedgeExpectedShortfall
  brownianMotion --> discreteHedgeExpectedShortfall
  brownianNaturalFiltration --> discreteHedgeExpectedShortfall
  bsCallPrice --> discreteHedgeExpectedShortfall
  callTransform --> discreteHedgeExpectedShortfall
  continuousDoleansExponential --> discreteHedgeExpectedShortfall
  contract --> discreteHedgeExpectedShortfall
  contractValue --> discreteHedgeExpectedShortfall
  expectedShortfall --> discreteHedgeExpectedShortfall
  filteredBrownianMotion --> discreteHedgeExpectedShortfall
  fullHorizonItoIntegral --> discreteHedgeExpectedShortfall
  gbm --> discreteHedgeExpectedShortfall
  itoDifferential --> discreteHedgeExpectedShortfall
  itoIntegralClm --> discreteHedgeExpectedShortfall
  localItoPathwiseSquareIntegrable --> discreteHedgeExpectedShortfall
  market --> discreteHedgeExpectedShortfall
  pricingFunctional --> discreteHedgeExpectedShortfall
  quantile --> discreteHedgeExpectedShortfall
  simpleItoIntegral --> discreteHedgeExpectedShortfall
  standardNormalCdf --> discreteHedgeExpectedShortfall
  valueAtRisk --> discreteHedgeExpectedShortfall
  bsGreeks --> discreteHedgeExpectedShortfall
  bsPde --> discreteHedgeExpectedShortfall
  exponentialMartingaleIndependentIncrements --> discreteHedgeExpectedShortfall
  gbmSdeSolution --> discreteHedgeExpectedShortfall
  girsanovBrownianCharacterisation --> discreteHedgeExpectedShortfall
  isometryExtension --> discreteHedgeExpectedShortfall
  itoFormulaPredictableCoefficients --> discreteHedgeExpectedShortfall
  itoProductRule --> discreteHedgeExpectedShortfall
  quantileTransform --> discreteHedgeExpectedShortfall
  brownianFamily --> hjbStationaryViscosity
  brownianMotion --> hjbStationaryViscosity
  filteredBrownianMotion --> hjbStationaryViscosity
  localItoPathwiseSquareIntegrable --> hjbStationaryViscosity
  viscositySolution --> hjbStationaryViscosity
  hjbVerificationInfiniteHorizon --> hjbStationaryViscosity
  hjbViscosityComparison --> hjbStationaryViscosity
  ishiiLemma --> hjbStationaryViscosity
  brownianFamily --> martingaleRepresentation
  brownianMotion --> martingaleRepresentation
  brownianNaturalFiltration --> martingaleRepresentation
  filteredBrownianMotion --> martingaleRepresentation
  fullHorizonItoIntegral --> martingaleRepresentation
  itoIntegralClm --> martingaleRepresentation
  isometryExtension --> martingaleRepresentation
  martingaleRepresentationVector --> martingaleRepresentation
  brownianFamily --> martingaleRepresentationL1
  brownianMotion --> martingaleRepresentationL1
  brownianNaturalFiltration --> martingaleRepresentationL1
  filteredBrownianMotion --> martingaleRepresentationL1
  fullHorizonItoIntegral --> martingaleRepresentationL1
  itoDifferential --> martingaleRepresentationL1
  itoIntegralClm --> martingaleRepresentationL1
  localItoPathwiseSquareIntegrable --> martingaleRepresentationL1
  localMartingale --> martingaleRepresentationL1
  simpleItoIntegral --> martingaleRepresentationL1
  doobMaximalInequality --> martingaleRepresentationL1
  isometryExtension --> martingaleRepresentationL1
  itoProductRule --> martingaleRepresentationL1
  martingaleRepresentationVector --> martingaleRepresentationL1
  stoppedLocalItoEnergy --> martingaleRepresentationL1
  brownianFamily --> sdeFlowDerivative
  brownianMotion --> sdeFlowDerivative
  filteredBrownianMotion --> sdeFlowDerivative
  fullHorizonItoIntegral --> sdeFlowDerivative
  itoDifferential --> sdeFlowDerivative
  itoIntegralClm --> sdeFlowDerivative
  localItoPathwiseSquareIntegrable --> sdeFlowDerivative
  localMartingale --> sdeFlowDerivative
  simpleItoIntegral --> sdeFlowDerivative
  burkholderDavisGundy --> sdeFlowDerivative
  doobMaximalInequality --> sdeFlowDerivative
  isometryExtension --> sdeFlowDerivative
  itoProcessLocalMartingaleIffZeroDrift --> sdeFlowDerivative
  itoProductRule --> sdeFlowDerivative
  sdeLipschitzSolution --> sdeFlowDerivative
  stoppedLocalItoEnergy --> sdeFlowDerivative
  brownianFamily --> sdeHolderSolution
  brownianMotion --> sdeHolderSolution
  filteredBrownianMotion --> sdeHolderSolution
  fullHorizonItoIntegral --> sdeHolderSolution
  itoDifferential --> sdeHolderSolution
  itoIntegralClm --> sdeHolderSolution
  localItoPathwiseSquareIntegrable --> sdeHolderSolution
  localMartingale --> sdeHolderSolution
  simpleItoIntegral --> sdeHolderSolution
  burkholderDavisGundy --> sdeHolderSolution
  doobMaximalInequality --> sdeHolderSolution
  isometryExtension --> sdeHolderSolution
  itoFormulaPredictableCoefficients --> sdeHolderSolution
  itoProcessLocalMartingaleIffZeroDrift --> sdeHolderSolution
  itoProductRule --> sdeHolderSolution
  sdeLipschitzSolution --> sdeHolderSolution
  stoppedLocalItoEnergy --> sdeHolderSolution
  brownianFamily --> sdeLipschitzUniqueLaw
  brownianMotion --> sdeLipschitzUniqueLaw
  brownianNaturalFiltration --> sdeLipschitzUniqueLaw
  filteredBrownianMotion --> sdeLipschitzUniqueLaw
  fullHorizonItoIntegral --> sdeLipschitzUniqueLaw
  itoDifferential --> sdeLipschitzUniqueLaw
  itoIntegralClm --> sdeLipschitzUniqueLaw
  localItoPathwiseSquareIntegrable --> sdeLipschitzUniqueLaw
  localMartingale --> sdeLipschitzUniqueLaw
  sdePathwiseUniqueness --> sdeLipschitzUniqueLaw
  sdeUniquenessInLaw --> sdeLipschitzUniqueLaw
  sdeWeakSolution --> sdeLipschitzUniqueLaw
  simpleItoIntegral --> sdeLipschitzUniqueLaw
  burkholderDavisGundy --> sdeLipschitzUniqueLaw
  doobMaximalInequality --> sdeLipschitzUniqueLaw
  isometryExtension --> sdeLipschitzUniqueLaw
  itoProcessLocalMartingaleIffZeroDrift --> sdeLipschitzUniqueLaw
  itoProductRule --> sdeLipschitzUniqueLaw
  sdeLipschitzSolution --> sdeLipschitzUniqueLaw
  stoppedLocalItoEnergy --> sdeLipschitzUniqueLaw
  yamadaWatanabe --> sdeLipschitzUniqueLaw
  brownianFamily --> sdeSolutionMap
  brownianMotion --> sdeSolutionMap
  filteredBrownianMotion --> sdeSolutionMap
  fullHorizonItoIntegral --> sdeSolutionMap
  itoDifferential --> sdeSolutionMap
  itoIntegralClm --> sdeSolutionMap
  localItoPathwiseSquareIntegrable --> sdeSolutionMap
  localMartingale --> sdeSolutionMap
  sdePathwiseUniqueness --> sdeSolutionMap
  simpleItoIntegral --> sdeSolutionMap
  burkholderDavisGundy --> sdeSolutionMap
  doobMaximalInequality --> sdeSolutionMap
  isometryExtension --> sdeSolutionMap
  itoProcessLocalMartingaleIffZeroDrift --> sdeSolutionMap
  itoProductRule --> sdeSolutionMap
  sdeLipschitzSolution --> sdeSolutionMap
  stoppedLocalItoEnergy --> sdeSolutionMap
  yamadaWatanabeStrong --> sdeSolutionMap
  brownianFamily --> vectorBrownianMarketCompleteness
  brownianMotion --> vectorBrownianMarketCompleteness
  brownianNaturalFiltration --> vectorBrownianMarketCompleteness
  filteredBrownianMotion --> vectorBrownianMarketCompleteness
  fullHorizonItoIntegral --> vectorBrownianMarketCompleteness
  itoIntegralClm --> vectorBrownianMarketCompleteness
  market --> vectorBrownianMarketCompleteness
  simpleItoIntegral --> vectorBrownianMarketCompleteness
  isometryExtension --> vectorBrownianMarketCompleteness
  martingaleRepresentationVector --> vectorBrownianMarketCompleteness
  admissibleGain --> vectorMartingaleLawUnique
  boundedReplication --> vectorMartingaleLawUnique
  brownianFamily --> vectorMartingaleLawUnique
  brownianMotion --> vectorMartingaleLawUnique
  brownianNaturalFiltration --> vectorMartingaleLawUnique
  filteredBrownianMotion --> vectorMartingaleLawUnique
  fullHorizonItoIntegral --> vectorMartingaleLawUnique
  itoIntegralClm --> vectorMartingaleLawUnique
  localMartingale --> vectorMartingaleLawUnique
  market --> vectorMartingaleLawUnique
  nflvr --> vectorMartingaleLawUnique
  pricingMeasure --> vectorMartingaleLawUnique
  simpleItoIntegral --> vectorMartingaleLawUnique
  continuousNflvr --> vectorMartingaleLawUnique
  continuousSecondFtap --> vectorMartingaleLawUnique
  isometryExtension --> vectorMartingaleLawUnique
  krepsYan --> vectorMartingaleLawUnique
  martingaleRepresentationVector --> vectorMartingaleLawUnique
  brownianFamily --> sdeTransitionKernel
  brownianMotion --> sdeTransitionKernel
  brownianNaturalFiltration --> sdeTransitionKernel
  filteredBrownianMotion --> sdeTransitionKernel
  fullHorizonItoIntegral --> sdeTransitionKernel
  itoDifferential --> sdeTransitionKernel
  itoIntegralClm --> sdeTransitionKernel
  localItoPathwiseSquareIntegrable --> sdeTransitionKernel
  localMartingale --> sdeTransitionKernel
  sdeWeakSolution --> sdeTransitionKernel
  simpleItoIntegral --> sdeTransitionKernel
  burkholderDavisGundy --> sdeTransitionKernel
  doobMaximalInequality --> sdeTransitionKernel
  isometryExtension --> sdeTransitionKernel
  itoProcessLocalMartingaleIffZeroDrift --> sdeTransitionKernel
  itoProductRule --> sdeTransitionKernel
  sdeLipschitzUniqueLaw --> sdeTransitionKernel
  sdeSolutionMap --> sdeTransitionKernel
  stoppedLocalItoEnergy --> sdeTransitionKernel
  brownianFamily --> bachelierPricingLaw
  brownianMotion --> bachelierPricingLaw
  brownianNaturalFiltration --> bachelierPricingLaw
  filteredBrownianMotion --> bachelierPricingLaw
  fullHorizonItoIntegral --> bachelierPricingLaw
  itoDifferential --> bachelierPricingLaw
  itoIntegralClm --> bachelierPricingLaw
  localItoPathwiseSquareIntegrable --> bachelierPricingLaw
  market --> bachelierPricingLaw
  pricingMeasure --> bachelierPricingLaw
  simpleItoIntegral --> bachelierPricingLaw
  isometryExtension --> bachelierPricingLaw
  vectorMartingaleLawUnique --> bachelierPricingLaw
  brownianFamily --> bassMartingale
  brownianMotion --> bassMartingale
  brownianNaturalFiltration --> bassMartingale
  convexOrder --> bassMartingale
  filteredBrownianMotion --> bassMartingale
  fullHorizonItoIntegral --> bassMartingale
  itoIntegralClm --> bassMartingale
  simpleItoIntegral --> bassMartingale
  upperSemianalytic --> bassMartingale
  analyticSelection --> bassMartingale
  isometryExtension --> bassMartingale
  itoIntegralMartingale --> bassMartingale
  martingaleRepresentation --> bassMartingale
  weakTransportDuality --> bassMartingale
  brownianFamily --> brownianClaimDisagreement
  brownianMotion --> brownianClaimDisagreement
  brownianNaturalFiltration --> brownianClaimDisagreement
  filteredBrownianMotion --> brownianClaimDisagreement
  fullHorizonItoIntegral --> brownianClaimDisagreement
  itoIntegralClm --> brownianClaimDisagreement
  simpleItoIntegral --> brownianClaimDisagreement
  brownianVarianceOptimalHedge --> brownianClaimDisagreement
  isometryExtension --> brownianClaimDisagreement
  brownianFamily --> brownianPriceSensitivity
  brownianMotion --> brownianPriceSensitivity
  brownianNaturalFiltration --> brownianPriceSensitivity
  filteredBrownianMotion --> brownianPriceSensitivity
  fullHorizonItoIntegral --> brownianPriceSensitivity
  itoIntegralClm --> brownianPriceSensitivity
  simpleItoIntegral --> brownianPriceSensitivity
  brownianVarianceOptimalHedge --> brownianPriceSensitivity
  isometryExtension --> brownianPriceSensitivity
  brownianFamily --> brownianSecondFtap
  brownianMotion --> brownianSecondFtap
  brownianNaturalFiltration --> brownianSecondFtap
  filteredBrownianMotion --> brownianSecondFtap
  fullHorizonItoIntegral --> brownianSecondFtap
  itoIntegralClm --> brownianSecondFtap
  simpleItoIntegral --> brownianSecondFtap
  brownianUnhedgeableClaim --> brownianSecondFtap
  isometryExtension --> brownianSecondFtap
  itoIntegralMartingale --> brownianSecondFtap
  martingaleRepresentationVector --> brownianSecondFtap
  vectorMartingaleLawUnique --> brownianSecondFtap
  brownianFamily --> brownianStockPricingLaw
  brownianMotion --> brownianStockPricingLaw
  brownianNaturalFiltration --> brownianStockPricingLaw
  filteredBrownianMotion --> brownianStockPricingLaw
  fullHorizonItoIntegral --> brownianStockPricingLaw
  itoIntegralClm --> brownianStockPricingLaw
  simpleItoIntegral --> brownianStockPricingLaw
  isometryExtension --> brownianStockPricingLaw
  itoIntegralMartingale --> brownianStockPricingLaw
  martingaleRepresentation --> brownianStockPricingLaw
  vectorMartingaleLawUnique --> brownianStockPricingLaw
  blackScholesLaw --> bsDeltaHedge
  brownianFamily --> bsDeltaHedge
  brownianMotion --> bsDeltaHedge
  brownianNaturalFiltration --> bsDeltaHedge
  bsCallPrice --> bsDeltaHedge
  continuousSelfFinancing --> bsDeltaHedge
  contract --> bsDeltaHedge
  contractValue --> bsDeltaHedge
  filteredBrownianMotion --> bsDeltaHedge
  fullHorizonItoIntegral --> bsDeltaHedge
  gbm --> bsDeltaHedge
  itoDifferential --> bsDeltaHedge
  itoIntegralClm --> bsDeltaHedge
  localItoPathwiseSquareIntegrable --> bsDeltaHedge
  market --> bsDeltaHedge
  selfFinancingPortfolio --> bsDeltaHedge
  simpleItoIntegral --> bsDeltaHedge
  standardNormalCdf --> bsDeltaHedge
  bsDiscountedStock --> bsDeltaHedge
  bsGreeks --> bsDeltaHedge
  bsPde --> bsDeltaHedge
  gbmSdeSolution --> bsDeltaHedge
  isometryExtension --> bsDeltaHedge
  itoFormulaPredictableCoefficients --> bsDeltaHedge
  itoProductRule --> bsDeltaHedge
  brownianFamily --> bsPricingMeasureUniqueGeneral
  brownianMotion --> bsPricingMeasureUniqueGeneral
  brownianNaturalFiltration --> bsPricingMeasureUniqueGeneral
  continuousDoleansExponential --> bsPricingMeasureUniqueGeneral
  filteredBrownianMotion --> bsPricingMeasureUniqueGeneral
  fullHorizonItoIntegral --> bsPricingMeasureUniqueGeneral
  gbm --> bsPricingMeasureUniqueGeneral
  itoDifferential --> bsPricingMeasureUniqueGeneral
  itoIntegralClm --> bsPricingMeasureUniqueGeneral
  localItoPathwiseSquareIntegrable --> bsPricingMeasureUniqueGeneral
  market --> bsPricingMeasureUniqueGeneral
  pricingMeasure --> bsPricingMeasureUniqueGeneral
  simpleItoIntegral --> bsPricingMeasureUniqueGeneral
  gbmSdeSolution --> bsPricingMeasureUniqueGeneral
  girsanovBrownianCharacterisation --> bsPricingMeasureUniqueGeneral
  isometryExtension --> bsPricingMeasureUniqueGeneral
  vectorMartingaleLawUnique --> bsPricingMeasureUniqueGeneral
  brownianFamily --> bsdeComparison
  brownianMotion --> bsdeComparison
  filteredBrownianMotion --> bsdeComparison
  fullHorizonItoIntegral --> bsdeComparison
  itoDifferential --> bsdeComparison
  itoIntegralClm --> bsdeComparison
  localItoPathwiseSquareIntegrable --> bsdeComparison
  localMartingale --> bsdeComparison
  simpleItoIntegral --> bsdeComparison
  bsdeLipschitz --> bsdeComparison
  doobMaximalInequality --> bsdeComparison
  isometryExtension --> bsdeComparison
  itoFormulaPredictableCoefficients --> bsdeComparison
  itoProductRule --> bsdeComparison
  stoppedLocalItoEnergy --> bsdeComparison
  brownianFamily --> bsdeQuadratic
  brownianMotion --> bsdeQuadratic
  brownianNaturalFiltration --> bsdeQuadratic
  filteredBrownianMotion --> bsdeQuadratic
  fullHorizonItoIntegral --> bsdeQuadratic
  itoDifferential --> bsdeQuadratic
  itoIntegralClm --> bsdeQuadratic
  localItoPathwiseSquareIntegrable --> bsdeQuadratic
  localMartingale --> bsdeQuadratic
  simpleItoIntegral --> bsdeQuadratic
  bsdeLipschitz --> bsdeQuadratic
  doobMaximalInequality --> bsdeQuadratic
  isometryExtension --> bsdeQuadratic
  itoFormulaPredictableCoefficients --> bsdeQuadratic
  itoProductRule --> bsdeQuadratic
  martingaleRepresentationVector --> bsdeQuadratic
  stoppedLocalItoEnergy --> bsdeQuadratic
  brownianFamily --> cirBondExpectation
  brownianMotion --> cirBondExpectation
  filteredBrownianMotion --> cirBondExpectation
  fullHorizonItoIntegral --> cirBondExpectation
  itoDifferential --> cirBondExpectation
  itoIntegralClm --> cirBondExpectation
  localItoPathwiseSquareIntegrable --> cirBondExpectation
  localMartingale --> cirBondExpectation
  simpleItoIntegral --> cirBondExpectation
  cirBondLoadings --> cirBondExpectation
  discountedPricingEquationMartingale --> cirBondExpectation
  isometryExtension --> cirBondExpectation
  itoFormulaPredictableCoefficients --> cirBondExpectation
  stoppedLocalItoEnergy --> cirBondExpectation
  brownianFamily --> hestonCf
  brownianMotion --> hestonCf
  filteredBrownianMotion --> hestonCf
  fullHorizonItoIntegral --> hestonCf
  itoDifferential --> hestonCf
  itoIntegralClm --> hestonCf
  localItoPathwiseSquareIntegrable --> hestonCf
  localMartingale --> hestonCf
  simpleItoIntegral --> hestonCf
  discountedPricingEquationMartingale --> hestonCf
  isometryExtension --> hestonCf
  itoFormulaPredictableCoefficients --> hestonCf
  stoppedLocalItoEnergy --> hestonCf
  brownianFamily --> hestonLaw
  brownianMotion --> hestonLaw
  brownianNaturalFiltration --> hestonLaw
  filteredBrownianMotion --> hestonLaw
  fullHorizonItoIntegral --> hestonLaw
  itoDifferential --> hestonLaw
  itoIntegralClm --> hestonLaw
  localItoPathwiseSquareIntegrable --> hestonLaw
  localMartingale --> hestonLaw
  sdePathwiseUniqueness --> hestonLaw
  sdeUniquenessInLaw --> hestonLaw
  sdeWeakSolution --> hestonLaw
  simpleItoIntegral --> hestonLaw
  isometryExtension --> hestonLaw
  itoFormulaPredictableCoefficients --> hestonLaw
  sdeHolderSolution --> hestonLaw
  stoppedLocalItoEnergy --> hestonLaw
  yamadaWatanabe --> hestonLaw
  brownianMotion --> marketCompleteness
  brownianNaturalFiltration --> marketCompleteness
  contract --> marketCompleteness
  contractValue --> marketCompleteness
  filteredBrownianMotion --> marketCompleteness
  fullHorizonItoIntegral --> marketCompleteness
  itoIntegralClm --> marketCompleteness
  market --> marketCompleteness
  pricingFunctional --> marketCompleteness
  pricingMeasure --> marketCompleteness
  simpleItoIntegral --> marketCompleteness
  itoIntegralMartingale --> marketCompleteness
  martingaleRepresentation --> marketCompleteness
  brownianFamily --> vectorMarketPricingLaw
  brownianMotion --> vectorMarketPricingLaw
  brownianNaturalFiltration --> vectorMarketPricingLaw
  filteredBrownianMotion --> vectorMarketPricingLaw
  fullHorizonItoIntegral --> vectorMarketPricingLaw
  itoIntegralClm --> vectorMarketPricingLaw
  market --> vectorMarketPricingLaw
  pricingMeasure --> vectorMarketPricingLaw
  simpleItoIntegral --> vectorMarketPricingLaw
  isometryExtension --> vectorMarketPricingLaw
  vectorMartingaleLawUnique --> vectorMarketPricingLaw
  bsdeComparison --> stochasticDifferentialUtility
  bsdeLipschitz --> stochasticDifferentialUtility
  brownianFamily --> batesTerminalCf
  brownianMotion --> batesTerminalCf
  filteredBrownianMotion --> batesTerminalCf
  localItoPathwiseSquareIntegrable --> batesTerminalCf
  compoundPoissonMgf --> batesTerminalCf
  hestonCf --> batesTerminalCf
  jumpDiffusionLaw --> batesTerminalCf
  bivariateNormal --> binaryBarrierPrices
  brownianMotion --> binaryBarrierPrices
  brownianNaturalFiltration --> binaryBarrierPrices
  continuousDoleansExponential --> binaryBarrierPrices
  contractValue --> binaryBarrierPrices
  filteredBrownianMotion --> binaryBarrierPrices
  fullHorizonItoIntegral --> binaryBarrierPrices
  gbm --> binaryBarrierPrices
  itoIntegralClm --> binaryBarrierPrices
  market --> binaryBarrierPrices
  pricingFunctional --> binaryBarrierPrices
  pricingMeasure --> binaryBarrierPrices
  standardNormalCdf --> binaryBarrierPrices
  barrierImagePayoff --> binaryBarrierPrices
  bsPricingMeasureUniqueGeneral --> binaryBarrierPrices
  girsanovBrownianCharacterisation --> binaryBarrierPrices
  admissibleGain --> blackScholesFundedCallStrip
  blackScholesLaw --> blackScholesFundedCallStrip
  boundedReplication --> blackScholesFundedCallStrip
  brownianMotion --> blackScholesFundedCallStrip
  brownianNaturalFiltration --> blackScholesFundedCallStrip
  bsCallPrice --> blackScholesFundedCallStrip
  continuousDoleansExponential --> blackScholesFundedCallStrip
  contract --> blackScholesFundedCallStrip
  contractValue --> blackScholesFundedCallStrip
  exDividendPrice --> blackScholesFundedCallStrip
  filteredBrownianMotion --> blackScholesFundedCallStrip
  fullHorizonItoIntegral --> blackScholesFundedCallStrip
  gbm --> blackScholesFundedCallStrip
  itoIntegralClm --> blackScholesFundedCallStrip
  jumpDiffusionLogReturn --> blackScholesFundedCallStrip
  localMartingale --> blackScholesFundedCallStrip
  market --> blackScholesFundedCallStrip
  nflvr --> blackScholesFundedCallStrip
  pricingFunctional --> blackScholesFundedCallStrip
  pricingMeasure --> blackScholesFundedCallStrip
  standardNormalCdf --> blackScholesFundedCallStrip
  blackScholesMarket --> blackScholesFundedCallStrip
  bsPricingMeasureUniqueGeneral --> blackScholesFundedCallStrip
  compoundPoissonMgf --> blackScholesFundedCallStrip
  continuousNflvr --> blackScholesFundedCallStrip
  continuousSecondFtap --> blackScholesFundedCallStrip
  fundedHedgeCashflows --> blackScholesFundedCallStrip
  girsanovBrownianCharacterisation --> blackScholesFundedCallStrip
  krepsYan --> blackScholesFundedCallStrip
  physicalMeasurePricing --> blackScholesFundedCallStrip
  brownianFamily --> brownianClaimReplication
  brownianMotion --> brownianClaimReplication
  brownianNaturalFiltration --> brownianClaimReplication
  filteredBrownianMotion --> brownianClaimReplication
  fullHorizonItoIntegral --> brownianClaimReplication
  itoIntegralClm --> brownianClaimReplication
  simpleItoIntegral --> brownianClaimReplication
  brownianClaimDisagreement --> brownianClaimReplication
  isometryExtension --> brownianClaimReplication
  americanPrice --> bsAmericanMarket
  americanPutValue --> bsAmericanMarket
  brownianMotion --> bsAmericanMarket
  brownianNaturalFiltration --> bsAmericanMarket
  continuousDoleansExponential --> bsAmericanMarket
  contract --> bsAmericanMarket
  contractValue --> bsAmericanMarket
  filteredBrownianMotion --> bsAmericanMarket
  fullHorizonItoIntegral --> bsAmericanMarket
  gbm --> bsAmericanMarket
  itoIntegralClm --> bsAmericanMarket
  market --> bsAmericanMarket
  pricingMeasure --> bsAmericanMarket
  snellEnvelope --> bsAmericanMarket
  stoppingRule --> bsAmericanMarket
  bermudanApproximation --> bsAmericanMarket
  blackScholesMarket --> bsAmericanMarket
  bsPricingMeasureUniqueGeneral --> bsAmericanMarket
  exponentialMartingaleIndependentIncrements --> bsAmericanMarket
  girsanovBrownianCharacterisation --> bsAmericanMarket
  blackScholesLaw --> bsArbitrageFreePrice
  brownianFamily --> bsArbitrageFreePrice
  brownianMotion --> bsArbitrageFreePrice
  brownianNaturalFiltration --> bsArbitrageFreePrice
  bsCallPrice --> bsArbitrageFreePrice
  continuousDoleansExponential --> bsArbitrageFreePrice
  contract --> bsArbitrageFreePrice
  contractValue --> bsArbitrageFreePrice
  filteredBrownianMotion --> bsArbitrageFreePrice
  fullHorizonItoIntegral --> bsArbitrageFreePrice
  gbm --> bsArbitrageFreePrice
  itoDifferential --> bsArbitrageFreePrice
  itoIntegralClm --> bsArbitrageFreePrice
  localItoPathwiseSquareIntegrable --> bsArbitrageFreePrice
  market --> bsArbitrageFreePrice
  pricingFunctional --> bsArbitrageFreePrice
  pricingMeasure --> bsArbitrageFreePrice
  simpleItoIntegral --> bsArbitrageFreePrice
  standardNormalCdf --> bsArbitrageFreePrice
  blackScholesMarket --> bsArbitrageFreePrice
  bsGreeks --> bsArbitrageFreePrice
  bsPde --> bsArbitrageFreePrice
  bsPricingMeasureUniqueGeneral --> bsArbitrageFreePrice
  gbmSdeSolution --> bsArbitrageFreePrice
  girsanovBrownianCharacterisation --> bsArbitrageFreePrice
  isometryExtension --> bsArbitrageFreePrice
  itoFormulaPredictableCoefficients --> bsArbitrageFreePrice
  itoIntegralMartingale --> bsArbitrageFreePrice
  itoProductRule --> bsArbitrageFreePrice
  marketCompleteness --> bsArbitrageFreePrice
  martingaleRepresentation --> bsArbitrageFreePrice
  physicalMeasurePricing --> bsArbitrageFreePrice
  admissibleGain --> bsCallWealth
  blackScholesLaw --> bsCallWealth
  boundedReplication --> bsCallWealth
  brownianMotion --> bsCallWealth
  brownianNaturalFiltration --> bsCallWealth
  bsCallPrice --> bsCallWealth
  continuousDoleansExponential --> bsCallWealth
  contract --> bsCallWealth
  contractValue --> bsCallWealth
  filteredBrownianMotion --> bsCallWealth
  fullHorizonItoIntegral --> bsCallWealth
  gbm --> bsCallWealth
  itoIntegralClm --> bsCallWealth
  jumpDiffusionLogReturn --> bsCallWealth
  localMartingale --> bsCallWealth
  market --> bsCallWealth
  nflvr --> bsCallWealth
  pricingFunctional --> bsCallWealth
  pricingMeasure --> bsCallWealth
  standardNormalCdf --> bsCallWealth
  admissibleReplication --> bsCallWealth
  blackScholesMarket --> bsCallWealth
  bsPricingMeasureUniqueGeneral --> bsCallWealth
  compoundPoissonMgf --> bsCallWealth
  continuousNflvr --> bsCallWealth
  continuousSecondFtap --> bsCallWealth
  girsanovBrownianCharacterisation --> bsCallWealth
  krepsYan --> bsCallWealth
  physicalMeasurePricing --> bsCallWealth
  brownianFamily --> cirIntensitySurvival
  brownianMotion --> cirIntensitySurvival
  coxDefaultTime --> cirIntensitySurvival
  filteredBrownianMotion --> cirIntensitySurvival
  fullHorizonItoIntegral --> cirIntensitySurvival
  itoDifferential --> cirIntensitySurvival
  itoIntegralClm --> cirIntensitySurvival
  localItoPathwiseSquareIntegrable --> cirIntensitySurvival
  localMartingale --> cirIntensitySurvival
  simpleItoIntegral --> cirIntensitySurvival
  cirBondExpectation --> cirIntensitySurvival
  isometryExtension --> cirIntensitySurvival
  itoFormulaPredictableCoefficients --> cirIntensitySurvival
  stoppedLocalItoEnergy --> cirIntensitySurvival
  brownianMotion --> crrOneTouchLimit
  brownianNaturalFiltration --> crrOneTouchLimit
  coinFlipMeasure --> crrOneTouchLimit
  continuousDoleansExponential --> crrOneTouchLimit
  contract --> crrOneTouchLimit
  contractValue --> crrOneTouchLimit
  crrRiskNeutralProbability --> crrOneTouchLimit
  emm --> crrOneTouchLimit
  filteredBrownianMotion --> crrOneTouchLimit
  fullHorizonItoIntegral --> crrOneTouchLimit
  gbm --> crrOneTouchLimit
  itoIntegralClm --> crrOneTouchLimit
  market --> crrOneTouchLimit
  pricingFunctional --> crrOneTouchLimit
  pricingMeasure --> crrOneTouchLimit
  standardNormalCdf --> crrOneTouchLimit
  barrierImagePayoff --> crrOneTouchLimit
  bsPricingMeasureUniqueGeneral --> crrOneTouchLimit
  crrPathLimit --> crrOneTouchLimit
  girsanovBrownianCharacterisation --> crrOneTouchLimit
  brownianFamily --> exponentialUtilityConstraints
  brownianMotion --> exponentialUtilityConstraints
  brownianNaturalFiltration --> exponentialUtilityConstraints
  filteredBrownianMotion --> exponentialUtilityConstraints
  fullHorizonItoIntegral --> exponentialUtilityConstraints
  itoDifferential --> exponentialUtilityConstraints
  itoIntegralClm --> exponentialUtilityConstraints
  localItoPathwiseSquareIntegrable --> exponentialUtilityConstraints
  localMartingale --> exponentialUtilityConstraints
  simpleItoIntegral --> exponentialUtilityConstraints
  bsdeQuadratic --> exponentialUtilityConstraints
  doobMaximalInequality --> exponentialUtilityConstraints
  isometryExtension --> exponentialUtilityConstraints
  itoFormulaPredictableCoefficients --> exponentialUtilityConstraints
  itoProcessLocalMartingaleIffZeroDrift --> exponentialUtilityConstraints
  itoProductRule --> exponentialUtilityConstraints
  kazamakiBmo --> exponentialUtilityConstraints
  stoppedLocalItoEnergy --> exponentialUtilityConstraints
  brownianFamily --> feynmanKacVariableCoefficient
  brownianMotion --> feynmanKacVariableCoefficient
  brownianNaturalFiltration --> feynmanKacVariableCoefficient
  filteredBrownianMotion --> feynmanKacVariableCoefficient
  fullHorizonItoIntegral --> feynmanKacVariableCoefficient
  itoDifferential --> feynmanKacVariableCoefficient
  itoIntegralClm --> feynmanKacVariableCoefficient
  localItoPathwiseSquareIntegrable --> feynmanKacVariableCoefficient
  localMartingale --> feynmanKacVariableCoefficient
  sdePathwiseUniqueness --> feynmanKacVariableCoefficient
  sdeTransitionKernel --> feynmanKacVariableCoefficient
  sdeUniquenessInLaw --> feynmanKacVariableCoefficient
  sdeWeakSolution --> feynmanKacVariableCoefficient
  simpleItoIntegral --> feynmanKacVariableCoefficient
  burkholderDavisGundy --> feynmanKacVariableCoefficient
  discountedPricingEquationMartingale --> feynmanKacVariableCoefficient
  doobMaximalInequality --> feynmanKacVariableCoefficient
  isometryExtension --> feynmanKacVariableCoefficient
  itoFormulaPredictableCoefficients --> feynmanKacVariableCoefficient
  itoProcessLocalMartingaleIffZeroDrift --> feynmanKacVariableCoefficient
  itoProductRule --> feynmanKacVariableCoefficient
  sdeFlowDerivative --> feynmanKacVariableCoefficient
  sdeSolutionMap --> feynmanKacVariableCoefficient
  stoppedLocalItoEnergy --> feynmanKacVariableCoefficient
  yamadaWatanabe --> feynmanKacVariableCoefficient
  bivariateNormal --> partialBarrierCallPrice
  brownianMotion --> partialBarrierCallPrice
  brownianNaturalFiltration --> partialBarrierCallPrice
  continuousDoleansExponential --> partialBarrierCallPrice
  contractValue --> partialBarrierCallPrice
  filteredBrownianMotion --> partialBarrierCallPrice
  fullHorizonItoIntegral --> partialBarrierCallPrice
  gbm --> partialBarrierCallPrice
  itoIntegralClm --> partialBarrierCallPrice
  market --> partialBarrierCallPrice
  pricingFunctional --> partialBarrierCallPrice
  pricingMeasure --> partialBarrierCallPrice
  barrierImagePayoff --> partialBarrierCallPrice
  bsPricingMeasureUniqueGeneral --> partialBarrierCallPrice
  girsanovBrownianCharacterisation --> partialBarrierCallPrice
  brownianFamily --> sdeMarkov
  brownianMotion --> sdeMarkov
  brownianNaturalFiltration --> sdeMarkov
  filteredBrownianMotion --> sdeMarkov
  fullHorizonItoIntegral --> sdeMarkov
  itoDifferential --> sdeMarkov
  itoIntegralClm --> sdeMarkov
  localItoPathwiseSquareIntegrable --> sdeMarkov
  localMartingale --> sdeMarkov
  sdePathwiseUniqueness --> sdeMarkov
  sdeTransitionKernel --> sdeMarkov
  sdeUniquenessInLaw --> sdeMarkov
  sdeWeakSolution --> sdeMarkov
  simpleItoIntegral --> sdeMarkov
  burkholderDavisGundy --> sdeMarkov
  doobMaximalInequality --> sdeMarkov
  isometryExtension --> sdeMarkov
  itoProcessLocalMartingaleIffZeroDrift --> sdeMarkov
  itoProductRule --> sdeMarkov
  sdeSolutionMap --> sdeMarkov
  stoppedLocalItoEnergy --> sdeMarkov
  yamadaWatanabe --> sdeMarkov
  americanPrice --> americanPutLateMaturityConvexity
  americanPutFreeBoundaryProblem --> americanPutLateMaturityConvexity
  americanPutValue --> americanPutLateMaturityConvexity
  brownianFamily --> americanPutLateMaturityConvexity
  brownianMotion --> americanPutLateMaturityConvexity
  contract --> americanPutLateMaturityConvexity
  contractValue --> americanPutLateMaturityConvexity
  filteredBrownianMotion --> americanPutLateMaturityConvexity
  fullHorizonItoIntegral --> americanPutLateMaturityConvexity
  heatSolution --> americanPutLateMaturityConvexity
  itoDifferential --> americanPutLateMaturityConvexity
  itoIntegralClm --> americanPutLateMaturityConvexity
  localItoPathwiseSquareIntegrable --> americanPutLateMaturityConvexity
  localMartingale --> americanPutLateMaturityConvexity
  market --> americanPutLateMaturityConvexity
  pricingMeasure --> americanPutLateMaturityConvexity
  simpleItoIntegral --> americanPutLateMaturityConvexity
  snellEnvelope --> americanPutLateMaturityConvexity
  stoppingRule --> americanPutLateMaturityConvexity
  americanPutBoundaryContinuous --> americanPutLateMaturityConvexity
  americanPutOptimalExercise --> americanPutLateMaturityConvexity
  bermudanApproximation --> americanPutLateMaturityConvexity
  bsAmericanMarket --> americanPutLateMaturityConvexity
  exponentialMartingaleIndependentIncrements --> americanPutLateMaturityConvexity
  feynmanKacHeatEq --> americanPutLateMaturityConvexity
  isometryExtension --> americanPutLateMaturityConvexity
  itoFormulaPredictableCoefficients --> americanPutLateMaturityConvexity
  stoppedLocalItoEnergy --> americanPutLateMaturityConvexity
  americanPrice --> crrAmericanPutLimit
  brownianMotion --> crrAmericanPutLimit
  brownianNaturalFiltration --> crrAmericanPutLimit
  coinFlipMeasure --> crrAmericanPutLimit
  continuousDoleansExponential --> crrAmericanPutLimit
  contract --> crrAmericanPutLimit
  contractValue --> crrAmericanPutLimit
  crrRiskNeutralProbability --> crrAmericanPutLimit
  emm --> crrAmericanPutLimit
  filteredBrownianMotion --> crrAmericanPutLimit
  fullHorizonItoIntegral --> crrAmericanPutLimit
  gbm --> crrAmericanPutLimit
  itoIntegralClm --> crrAmericanPutLimit
  market --> crrAmericanPutLimit
  pricingMeasure --> crrAmericanPutLimit
  snellEnvelope --> crrAmericanPutLimit
  statePricePricing --> crrAmericanPutLimit
  stoppingRule --> crrAmericanPutLimit
  bermudanApproximation --> crrAmericanPutLimit
  binomialAmericanMarket --> crrAmericanPutLimit
  bsAmericanMarket --> crrAmericanPutLimit
  bsPricingMeasureUniqueGeneral --> crrAmericanPutLimit
  girsanovBrownianCharacterisation --> crrAmericanPutLimit
  brownianFamily --> markovStatePrice
  brownianMotion --> markovStatePrice
  brownianNaturalFiltration --> markovStatePrice
  contract --> markovStatePrice
  contractValue --> markovStatePrice
  filteredBrownianMotion --> markovStatePrice
  fullHorizonItoIntegral --> markovStatePrice
  itoDifferential --> markovStatePrice
  itoIntegralClm --> markovStatePrice
  localItoPathwiseSquareIntegrable --> markovStatePrice
  localMartingale --> markovStatePrice
  market --> markovStatePrice
  pricingFunctional --> markovStatePrice
  sdePathwiseUniqueness --> markovStatePrice
  sdeUniquenessInLaw --> markovStatePrice
  sdeWeakSolution --> markovStatePrice
  simpleItoIntegral --> markovStatePrice
  burkholderDavisGundy --> markovStatePrice
  doobMaximalInequality --> markovStatePrice
  isometryExtension --> markovStatePrice
  itoProcessLocalMartingaleIffZeroDrift --> markovStatePrice
  itoProductRule --> markovStatePrice
  sdeMarkov --> markovStatePrice
  sdeSolutionMap --> markovStatePrice
  stoppedLocalItoEnergy --> markovStatePrice
  yamadaWatanabe --> markovStatePrice
  brownianMotion --> adaptiveBrownianApproximation
  brownianMotion --> advanceInformationFiltration
  copula --> aggregationSet
  stoppingRule --> americanFloatingAsianValue
  brownianMotion --> americanFloatingAsianValue
  stoppingRule --> annuityPurchaseProblem
  brownianMotion --> annuityPurchaseProblem
  survivalFunction --> annuityPurchaseProblem
  gev --> asymptoticIndependence
  brownianFamily --> bailoutParticleSystem
  convexOrder --> bassFunctional
  market --> bidAskMarket
  brownianMotion --> branchingDensitySpde
  poissonRandomMeasure --> branchingDensitySpde
  brownianMotion --> brownianBridge
  levyCharacterization --> brownianBridge
  pathSignature --> brownianSignature
  brownianFamily --> brownianSignature
  itoIntegralClm --> brownianSignature
  sdeWeakSolution --> calibratedLsvSolution
  brownianMotion --> calibratedLsvSolution
  filteredBrownianMotion --> calibratedLsvSolution
  convexRiskMeasure --> capitalRequirement
  supercooledStefanSolution --> commonNoiseStefanSolution
  brownianMotion --> commonNoiseStefanSolution
  brownianMotion --> comonotonicAnnuityBounds
  conditionalLaws --> conditionalFullSupport
  callTransform --> consistentQuotesWithSpread
  poissonRandomMeasure --> controlledIntensity
  compensatedPoissonIntegral --> controlledIntensity
  optimalPlanBidAsk --> convexTradingCosts
  finiteStationaryDistribution --> creditNetwork
  quantile --> distortionRiskmetric
  supercooledStefanSolution --> driftControlledStefanSolution
  brownianMotion --> driftControlledStefanSolution
  stoppingRule --> dualDividendProblem
  hjbVerification --> equilibriumControl
  poissonRandomMeasure --> fellerRandomMeasure
  proportionalCostMarket --> finiteHorizonConsumptionWithCosts
  gbm --> finiteHorizonConsumptionWithCosts
  localMartingale --> forkConvexWealthFamily
  continuousSelfFinancing --> forwardPerformance
  fullHorizonItoIntegral --> fourFactorPdv
  brownianMotion --> fourFactorPdv
  brownianMotion --> fractionalBrownianMotion
  stoppingRule --> gameOptionShortfall
  selfFinancingPortfolio --> gameOptionShortfall
  wienerIntegral --> gaussianVolterraProcess
  brownianMotion --> gaussianVolterraProcess
  hjmModel --> genericShortRateModel
  hjmMusiela --> genericShortRateModel
  glostenMilgromQuote --> glostenInsiderEquilibrium
  expectedShortfall --> haezendonckGoovaertsPremium
  poissonRandomMeasure --> hawkesProcess
  compensatedPoissonIntegral --> hawkesProcess
  sdeWeakSolution --> jacobiVolatility
  brownianMotion --> jacobiVolatility
  completeMixability --> jointMix
  filteredBrownianMotion --> kyleDepthDual
  backEquilibrium --> kyleDepthDual
  brownianMotion --> liquidationGame
  convexOrder --> martingaleSchrodingerBridge
  entropyProjection --> martingaleSchrodingerBridge
  brownianMotion --> meanFieldSde
  sdeWeakSolution --> meanFieldSde
  optimalTontine --> mixedCohortTontine
  hawkesProcess --> multivariateHawkesProcess
  nflvr --> noArbitrageFirstKind
  stochasticIntegralGeneral --> noArbitrageFirstKind
  emm --> nondominatedModel
  conditionalLaws --> nondominatedModel
  allMartingaleLaws --> nondominatedModel
  propagatorNoArbitrage --> nonlinearPropagatorCost
  valueAtRisk --> pelve
  expectedShortfall --> pelve
  expectedUtility --> prospectTheoryValue
  filteredBrownianMotion --> radnerEquilibrium
  arrowDebreuEquilibrium --> radnerEquilibrium
  sdeWeakSolution --> rankBasedDiffusion
  stoppingRule --> refractedSwingValue
  blackScholesLaw --> refractedSwingValue
  sdeLipschitzSolution --> relaxedControlledDiffusion
  americanPrice --> representableAmericanPayoff
  blackScholesLaw --> representableAmericanPayoff
  convexRiskMeasure --> riskMeasureForProcesses
  entropicRiskSharing --> riskSharingGame
  brownianMotion --> riskTakingContest
  stoppingRule --> riskTakingContest
  wienerIntegral --> roughBergomiModel
  fullHorizonItoIntegral --> roughBergomiModel
  brownianMotion --> roughBergomiModel
  stochasticVolterraEquation --> roughLognormalSv
  brownianFamily --> roughLognormalSv
  jumpDiffusionDrivers --> scaleFunction
  convexRiskMeasure --> setValuedRiskMeasure
  stoppingRule --> shoutPutValue
  blackScholesLaw --> shoutPutValue
  poissonRandomMeasure --> stiglerLuckockModel
  stoppingRule --> stoppingEquilibria
  brownianMotion --> supercooledStefanSolution
  market --> superlinearFrictionMarket
  propagatorNoArbitrage --> transientImpactGame
  copula --> truncationInvariantCopula
  copulaOfVector --> truncationInvariantCopula
  stoppingRule --> twoAssetAmericanValue
  brownianMotion --> twoAssetAmericanValue
  convexOrder --> twoDateAmericanTransportValue
  convexRiskMeasure --> utilityShortfallRisk
  lawInvariant --> utilityShortfallRisk
  fatouProperty --> utilityShortfallRisk
  entropicRiskCertaintyEquivalent --> utilityShortfallRisk
  zakaiEquationSingularControl --> zakaiEquation
  stableLaw --> absoluteOneStableDiversification
  usualStochasticOrder --> absoluteOneStableDiversification
  nupbrSigmaMartingaleDeflator --> absolutelyContinuousChangeArbitrage
  girsanovSemimartingale --> absolutelyContinuousChangeArbitrage
  delbaenSchachermayer --> absolutelyContinuousChangeArbitrage
  delbaenRepresentation --> acceptabilityIndexRepresentation
  coherentRiskMeasure --> acceptabilityIndexRepresentation
  fatouProperty --> acceptabilityIndexRepresentation
  adaptiveBrownianApproximation --> adaptiveSobolevDriftLowerBound
  sdeWeakSolution --> adaptiveSobolevDriftLowerBound
  lawInvariant --> additivePremiumPrinciples
  filteredBrownianMotion --> affineDiffusionCanonical
  sdeHolderSolution --> affineDiffusionCanonical
  yamadaWatanabeStrong --> affineDiffusionCanonical
  hestonMomentExplosion --> affineSvMomentExplosion
  hestonLaw --> affineSvMomentExplosion
  affineBondPde --> affineTermStructure
  vasicekBondPde --> affineTermStructure
  sdeLipschitzSolution --> affineTermStructure
  itoFormulaPredictableCoefficients --> affineTermStructureNecessary
  itoProcessLocalMartingaleIffZeroDrift --> affineTermStructureNecessary
  sdeWeakSolution --> affineTermStructureNecessary
  stoppingEquilibria --> ambiguityOptimalEquilibriumStrong
  stoppingRule --> ambiguityOptimalEquilibriumStrong
  americanFloatingAsianValue --> americanAsianBoundaryOrdering
  stoppingRule --> americanAsianBoundaryOrdering
  optimalPlanBidAsk --> americanBidAskPrice
  snellEnvelope --> americanBidAskPrice
  binomialAmericanHedge --> americanBidAskPrice
  americanPutBoundaryIntegralEquation --> americanBoundaryPicardConvergence
  americanPutValue --> americanBoundaryPicardConvergence
  localMartingale --> americanCallStrictLocalMartingale
  twoDateAmericanTransportValue --> americanExerciseMeasureUniqueness
  strassenMartingaleKernel --> americanExerciseMeasureUniqueness
  convexOrder --> americanExerciseMeasureUniqueness
  viscositySolution --> americanObstacleViscosity
  hjbViscosityComparison --> americanObstacleViscosity
  sdeLipschitzSolution --> americanObstacleViscosity
  sdeMarkov --> americanObstacleViscosity
  americanPutPremiumIntegral --> americanPremiumDiffusion
  americanObstacleViscosity --> americanPremiumDiffusion
  americanPutBoundaryContinuous --> americanPutBoundaryAtExpiry
  americanPutNearExpiry --> americanPutBoundaryAtExpiry
  jumpDiffusionLogReturn --> americanPutBoundaryAtExpiry
  binomialAmericanMarket --> americanPutCallSymmetry
  crrAmericanPutLimit --> americanPutCallSymmetry
  americanPutValue --> americanPutPenalisation
  bsdeLipschitz --> americanPutPenalisation
  americanPrice --> americanPutQuoteConditions
  putCallParity --> americanPutQuoteConditions
  representableAmericanPayoff --> americanPutRepresentable
  americanPutValue --> americanPutRepresentable
  blackScholesLaw --> americanPutRepresentable
  americanSuperhedgingDuality --> americanPutSuperhedgingPrice
  americanPutValue --> americanPutSuperhedgingPrice
  bsAmericanMarket --> americanPutSuperhedgingPrice
  bsPricingMeasureUniqueGeneral --> americanPutSuperhedgingPrice
  continuousSelfFinancing --> americanPutSuperhedgingPrice
  twoAssetAmericanValue --> americanRainbowCorrelationMonotone
  americanPrice --> americanRainbowCorrelationMonotone
  finiteSemistaticSuperhedging --> americanSemistaticSuperhedging
  dynamicSuperhedging --> americanSemistaticSuperhedging
  snellEnvelope --> americanSemistaticSuperhedging
  snellEnvelopeContinuous --> americanSuperhedgingDuality
  optionalDecompositionContinuous --> americanSuperhedgingDuality
  americanPrice --> americanSuperhedgingDuality
  poissonProcess --> ammArbitrageWithFees
  brownianMotion --> ammArbitrageWithFees
  comonotonicAnnuityBounds --> annuityBoundsSingleCrossing
  brownianMotion --> annuityBoundsSingleCrossing
  convexOrder --> annuityBoundsSingleCrossing
  annuityPurchaseProblem --> annuityStoppingRegionShape
  stoppingRule --> annuityStoppingRegionShape
  relativeArbitrageVolatility --> arbitrageHorizonThreeAssets
  optimalRelativeArbitrage --> arbitrageHorizonThreeAssets
  paretoRiskSharing --> arrowDebreuEquilibrium
  expectedUtility --> arrowDebreuEquilibrium
  asianPriceBounds --> asianConditioningBound
  freidlinWentzell --> asianShortMaturity
  impliedVolPriceAsymptotics --> asianShortMaturity
  sdeLipschitzSolution --> asianShortMaturity
  convexOrder --> asianTwoDateOptimiserDominates
  strassenMartingaleKernel --> asianTwoDateOptimiserDominates
  delbaenSchachermayer --> asymptoticExponentialArbitrage
  unboundedJumpSuperhedging --> asymptoticExponentialArbitrage
  kunitaWatanabeDecomposition --> asymptoticExponentialArbitrage
  completeMixability --> asymptoticMixability
  quantile --> asymptoticMixability
  lebesgueProperty --> attainmentLebesgueProperty
  verificationControlledJumps --> avellanedaStoikovSolution
  brownianMotion --> avellanedaStoikovSolution
  brownianMotion --> azemaYorLookbackBound
  strongMarkov --> azemaYorLookbackBound
  brownianBridge --> backEquilibrium
  feynmanKacHeatEq --> backEquilibrium
  itoFormulaC2 --> backEquilibrium
  itoIntegralClm --> backEquilibrium
  bailoutParticleSystem --> bailoutNegligibleWithContagion
  brownianFamily --> bailoutNegligibleWithContagion
  runningMinimumDrift --> barrierLookbackClosedForms
  bsCall --> barrierLookbackClosedForms
  bassFunctional --> bassFlowExponentialRate
  convexOrder --> bassFlowExponentialRate
  batesTerminalCf --> batesCf
  fourierCallPrice --> batesCf
  hestonMarket --> batesCf
  wonhamFilter --> bayesianDividendThreshold
  dividendBarrierBrownian --> bayesianDividendThreshold
  filteredBrownianMotion --> bayesianDividendThreshold
  optimalPlanBidAsk --> bidAskFtap
  proportionalCostMarket --> bidAskFtap
  stiemke --> bidAskFtap
  bidAskMarket --> bidAskLiquidationClosedness
  bidAskFtap --> bidAskSecondKind
  consistentQuotesWithSpread --> bidAskSurfaceConsistency
  americanPutValue --> binomialAmericanPutRate
  americanPutBoundaryContinuous --> binomialAmericanPutRate
  americanPutSmoothBoundary --> binomialAmericanPutRate
  americanPutNearExpiry --> binomialAmericanPutRate
  dynkinGameValue --> binomialGameOption
  binomialRepresentation --> binomialGameOption
  binomialAmericanHedge --> binomialGameOption
  sdeFlowDerivative --> bismutElworthyLi
  feynmanKacVariableCoefficient --> bismutElworthyLi
  executionNonlinearImpact --> blockTradeLiquidationPremium
  poissonRandomMeasure --> bnsCharacteristicFunction
  poissonRandomMeasureCounts --> bnsCharacteristicFunction
  itoIntegralClm --> bnsCharacteristicFunction
  reinsuranceLayers --> bowleyReinsurance
  marketCompleteness --> brownianSuperreplicationDuality
  continuousSuperhedging --> brownianSuperreplicationDuality
  brownianSecondFtap --> brownianSuperreplicationDuality
  bsdeLipschitz --> bsdeL1LogarithmicGrowth
  bsdeComparison --> bsdeL1LogarithmicGrowth
  weakTransportCMonotone --> cMonotoneImpliesOptimalUsc
  conditionalFullSupport --> cadlagStickyApproximation
  capitalRequirement --> capitalRequirementDuality
  coherentRiskRepresentation --> capitalRequirementDuality
  hedgedCoherentRiskDuality --> capitalRequirementDuality
  capitalRequirement --> capitalRequirementFiniteness
  coherentRiskMeasure --> capitalRequirementFiniteness
  almgrenChrissContinuous --> caraLiquidationDeterministic
  girsanovBrownianCharacterisation --> caraLiquidationDeterministic
  itoIntegralClm --> caraLiquidationDeterministic
  liquidationGame --> caraLiquidationGameUniqueness
  caraLiquidationDeterministic --> caraLiquidationGameUniqueness
  convexRiskRepresentation --> cashSubadditiveRepresentation
  fatouProperty --> cashSubadditiveRepresentation
  chainLadderPrediction --> chainLadderPoissonLikelihood
  martingaleRepresentation --> clarkOcone
  malliavinDerivative --> clarkOcone
  kusuoka --> coherentElicitableExpectile
  lawInvariant --> coherentElicitableExpectile
  expectedShortfallNotElicitable --> coherentElicitableExpectile
  commonNoiseStefanSolution --> commonNoiseStefanUniqueness
  brownianMotion --> commonNoiseStefanUniqueness
  schmeidlerRepresentation --> comonotoneAdditiveCoherentRisk
  lawInvariant --> comonotoneAdditiveCoherentRisk
  coherentRiskMeasure --> comonotoneAdditiveCoherentRisk
  expectedShortfall --> comonotoneAdditiveCoherentRisk
  expectedShortfallDual --> comonotoneAdditiveCoherentRisk
  quantileTransform --> comonotoneAdditiveCoherentRisk
  convexOrder --> comonotoneImprovement
  lawInvariant --> comonotoneImprovement
  comonotoneWorstCase --> comonotoneImprovement
  utilityConjugate --> completeMarketOptimalWealth
  admissibleReplication --> completeMarketOptimalWealth
  girsanovContinuousEmm --> completeMarketOptimalWealth
  functionallyGeneratedPortfolios --> concaveGammaCovariation
  localTime --> concaveGammaCovariation
  pathCovariation --> concaveGammaCovariation
  quantileElicitability --> conditionalElicitabilityComponent
  expectedShortfallNotElicitable --> conditionalElicitabilityComponent
  fisslerZiegel --> conditionalElicitabilityComponent
  convexOrder --> conditionalMeanSharing
  convexRiskRepresentation --> conditionalRiskRepresentation
  fatouProperty --> conditionalRiskRepresentation
  convexRiskMeasure --> conditionalRiskRepresentation
  mertonAdaptedStrategies --> constrainedAuxiliaryMarket
  itoFormulaPredictableCoefficients --> constrainedAuxiliaryMarket
  abstractUtilityDuality --> consumptionInvestmentDuality
  bipolarL0 --> consumptionInvestmentDuality
  optionalDecompositionJumps --> consumptionInvestmentDuality
  utilityConjugate --> consumptionInvestmentDuality
  riskTakingContest --> contestCutoffAboveRank
  wienerIntegral --> continuousConvolutionMeager
  proportionalCostMarket --> continuousCostFtap
  continuouslyAffineTransition --> continuouslyAffineFiniteVariation
  driftControlledStefanSolution --> controlledStefanMinimalStability
  brownianMotion --> controlledStefanMinimalStability
  convexTradingCosts --> convexCostFtap
  stiemke --> convexCostFtap
  convexTradingCosts --> convexCostSuperhedging
  superhedgingDuality --> convexCostSuperhedging
  propagatorNoArbitrage --> convexDecayNoManipulation
  utilityShortfallRisk --> convexLevelSetsShortfall
  lawInvariantFatou --> convexLevelSetsShortfall
  convexOrder --> convexOrderMinimalSum
  frechetHoeffding --> convexOrderMinimalSum
  americanPutValue --> convexStoppingValueVolatility
  sdeLipschitzSolution --> convexStoppingValueVolatility
  stochasticIntegralGeneral --> convolutionContinuityFiniteVariation
  itoFormulaC2 --> correlatedQueueUpProbability
  orderBookUpMove --> correlatedQueueUpProbability
  randomForestConnectivity --> creditNetworkLiquidity
  creditNetwork --> creditNetworkLiquidity
  controlledIntensity --> darkPoolLiquidation
  almgrenChrissContinuous --> darkPoolLiquidation
  itoFormulaJumps --> darkPoolLiquidation
  proportionalCostMarket --> davisNorman
  hjbVerificationInfiniteHorizon --> davisNorman
  mertonConsumption --> davisNorman
  reflectedSdeSolution --> davisNorman
  poissonProcess --> deVylderGoovaerts
  convexOrder --> deductibleOptimal
  esConvexOrder --> deductibleOptimal
  expectedUtility --> deductibleOptimal
  coxDefaultConstruction --> defaultClusteringLimit
  sdeHolderSolution --> defaultClusteringLimit
  hazardProcessPricing --> defaultDensity
  immersionHypothesis --> defaultDensity
  forkConvexWealthFamily --> deflatorWithoutNumeraire
  selfFinancingPortfolio --> delayedFeedbackPositivity
  poissonProcess --> delbaenHaezendonck
  compoundPoissonMgf --> delbaenHaezendonck
  exponentialMartingaleIndependentIncrements --> delbaenHaezendonck
  bsdeLipschitz --> differentialRatesPricing
  bsdeComparison --> differentialRatesPricing
  bsPde --> differentialRatesPricing
  perpetualAmerican --> diffusionStoppingConcaveMajorant
  strongMarkov --> diffusionStoppingConcaveMajorant
  itoFormulaC2 --> diffusionStoppingConcaveMajorant
  sdePathwiseUniqueness --> discountedSquareRootPathwiseUniqueness
  sdeHolderSolution --> discountedSquareRootPathwiseUniqueness
  discreteHedgeExpectedShortfall --> discreteHedgingErrorRate
  bsGreeks --> discreteHedgingErrorRate
  onePeriodUtilityMaximisation --> discreteUtilityMaximisation
  dmwMultiAsset --> discreteUtilityMaximisation
  modelFreeVariance --> discreteVarianceSwapStrike
  burkholderDavisGundy --> discreteVarianceSwapStrike
  itoFormulaC2 --> discreteVarianceSwapStrike
  optimalDividendProblem --> dividendBarrierBrownian
  runningMinimumDrift --> dividendBarrierBrownian
  hjbVerification --> dividendBarrierBrownian
  scaleFunctionExit --> dividendBarrierLevy
  scaleFunction --> dividendBarrierLevy
  optimalDividendProblem --> dividendBarrierLevy
  dividendBarrierBrownian --> dividendBarrierLevy
  dividendBarrierBrownian --> dividendCapitalInjection
  dividendBarrierBrownian --> dividendFiniteHorizon
  runningMinimumDrift --> dividendFiniteHorizon
  snellEnvelopeContinuous --> dividendFiniteHorizon
  optimalDividendProblem --> dividendRatcheting
  hjbVerification --> dividendRatcheting
  runningMinimumDrift --> dividendRatcheting
  optimalDividendProblem --> dividendValueViscosity
  cramerLundbergClaims --> dividendValueViscosity
  viscositySolution --> dividendValueViscosity
  mertonAdaptedStrategies --> drawdownConstraint
  gbm --> drawdownConstraint
  dualDividendProblem --> dualDividendBarrierOptimality
  dividendBarrierLevy --> dualDividendBarrierOptimality
  dupireZeroRates --> dupireLocalVol
  gyongyMimicking --> dupireLocalVol
  upperSemianalytic --> dynamicProgrammingMeasurableSelection
  analyticSelection --> dynamicProgrammingMeasurableSelection
  robustDynamicProgrammingStep --> dynamicProgrammingMeasurableSelection
  convexRiskMeasure --> dynamicRiskConsistency
  convexRiskRepresentation --> dynamicRiskConsistency
  fatouProperty --> dynamicRiskConsistency
  snellEnvelope --> dynkinGameValue
  snellEnvelope --> dynkinGameValue
  gbm --> efficientCouplingGbm
  brownianFamily --> efficientCouplingGbm
  robustAsymptoticGrowth --> eigenMeasureRobustClass
  brownianFamily --> ellipticPlanarMartingaleHitsPoints
  stochasticIntegralGeneral --> ellipticPlanarMartingaleHitsPoints
  entropicRiskCertaintyEquivalent --> entropicRiskSharing
  convexRiskMeasure --> entropicRiskSharing
  entropicLeastPenalty --> entropyBallWorstCase
  entropicGibbsGap --> entropyBallWorstCase
  relativeArbitrageVolatility --> entropyVolatileArbitrageHorizon
  functionallyGeneratedPortfolios --> entropyVolatileArbitrageHorizon
  epsteinZinUtility --> epsteinZinMerton
  mertonAdaptedStrategies --> epsteinZinMerton
  stochasticDifferentialUtility --> epsteinZinUtility
  bsdeLipschitz --> epsteinZinUtility
  bsdeComparison --> epsteinZinUtility
  sdeLipschitzSolution --> eulerMaruyamaRates
  burkholderDavisGundy --> eulerMaruyamaRates
  feynmanKacVariableCoefficient --> eulerMaruyamaRates
  sdeFlowDerivative --> eulerMaruyamaRates
  exponentialRuinBound --> exactRuinProbability
  cramerLundbergClaims --> exactRuinProbability
  poissonRandomMeasure --> excessOfLossOptimal
  itoLevyFormula --> excessOfLossOptimal
  compoundPoissonMgf --> excessOfLossOptimal
  jointMix --> exchangeableNaJointMix
  negativeAssociation --> exchangeableNaJointMix
  obizhaevaWang --> executionGeneralBookShape
  propagatorNoArbitrage --> executionTimeVaryingDepth
  obizhaevaWang --> executionTimeVaryingDepth
  obizhaevaWang --> executionTimeVaryingResilience
  almgrenChrissContinuous --> executionWithPriceDrift
  obizhaevaWang --> exogenousFlowNoManipulation
  propagatorNoArbitrage --> exogenousFlowNoManipulation
  expectedShortfallDual --> expectedShortfallContributions
  expectedShortfall --> expectedShortfallContributions
  valueAtRisk --> expectedShortfallContributions
  pathSignature --> expectedSignatureMomentProblem
  brownianSignature --> expectedSignatureMomentProblem
  expectileMeanShortfall --> expectileDualRepresentation
  expectedShortfallDual --> expectileDualRepresentation
  riskMeasureFamilies --> expectileDualRepresentation
  esscherEmmLevy --> exponentialLevyFtap
  exponentialMartingaleIndependentIncrements --> exponentialLevyFtap
  equilibriumControl --> extendedHjbVerification
  sdeLipschitzSolution --> extendedHjbVerification
  itoFormulaPredictableCoefficients --> extendedHjbVerification
  constrainedAuxiliaryMarket --> faceliftSuperreplication
  girsanovBrownianCharacterisation --> faceliftSuperreplication
  bsPde --> fastMeanReversionPrice
  itoFormulaC2 --> fastMeanReversionPrice
  sdeLipschitzSolution --> fastMeanReversionPrice
  fatouProperty --> fatouDualOrlicz
  coherentRiskMeasure --> fatouDualOrlicz
  fractionalBrownianMotion --> fbmFrictionArbitrage
  superlinearFrictionMarket --> fbmFrictionArbitrage
  fellerRandomMeasure --> fellerMeasureDensity
  bsPde --> finiteDifferenceScheme
  bsCall --> finiteDifferenceScheme
  robustAsymptoticGrowth --> finiteHorizonArbitrageLimit
  regularVariation --> fisherTippettGnedenko
  quantile --> fisherTippettGnedenko
  conditionalFullSupport --> fixedCostBuyAndHold
  coherentRiskMeasure --> foldingScoreLawInvariant
  lawInvariant --> foldingScoreLawInvariant
  kusuoka --> foldingScoreLawInvariant
  expectedShortfall --> foldingScoreLawInvariant
  anselStricker --> follmerMeasure
  changeOfNumeraire --> follmerMeasure
  girsanovSemimartingale --> follmerMeasure
  kunitaWatanabeDecomposition --> follmerSchweizerDecomposition
  varianceOptimalHedgeJumps --> follmerSchweizerDecomposition
  hjmModel --> forwardMortalityDrift
  hjmDriftCondition --> forwardMortalityDrift
  coxDefaultConstruction --> forwardMortalityDrift
  gaussianVolterraProcess --> fouVolatilityMartingale
  localMartingale --> fouVolatilityMartingale
  fullHorizonItoIntegral --> fouVolatilityMartingale
  fourFactorPdv --> fourFactorPdvMartingale
  localMartingale --> fourFactorPdvMartingale
  emm --> fourFactorPdvMartingale
  largeDeviationPrinciple --> freidlinWentzell
  sdeLipschitzSolution --> freidlinWentzell
  itoFormulaContinuousSemimartingales --> functionallyGeneratedPortfolios
  semimartingaleIntegral --> functionallyGeneratedPortfolios
  hoLeeHjm --> futuresForwardConvexity
  zeroCouponBondPrice --> futuresForwardConvexity
  forwardMeasure --> futuresForwardConvexity
  pricingFunctional --> futuresPriceExpectation
  forwardMeasure --> futuresPriceExpectation
  bsdeLipschitz --> gExpectationRiskMeasure
  bsdeComparison --> gExpectationRiskMeasure
  itoProductRule --> gExpectationRiskMeasure
  convexRiskMeasure --> gExpectationRiskMeasure
  reflectedBsde --> gExpectationStopping
  bsdeComparison --> gExpectationStopping
  gameOptionShortfall --> gameOptionShortfallHedge
  blackScholesMarket --> gameOptionShortfallHedge
  goldieImplicitRenewal --> garchStationarity
  largeDeviationPrinciple --> gartnerEllis
  convexOrder --> gaussianMixtureProjectionTest
  fullHorizonItoIntegral --> gaussianVolatilityExponentialMoments
  localMartingale --> gaussianVolatilityExponentialMoments
  carrLeeMoment --> gaussianVolatilityWing
  smileTailLimit --> gaussianVolatilityWing
  impliedVolExistence --> gaussianVolatilityWing
  genericShortRateModel --> genericShortRateDimensionTwo
  hjmmExistence --> genericShortRateDimensionTwo
  glostenMilgromQuote --> glostenMilgromInsiderEquilibrium
  poissonProcess --> glostenMilgromInsiderEquilibrium
  gbm --> glwbBangBang
  keyRenewalDensity --> goldieImplicitRenewal
  bsdeLipschitz --> goodDealBounds
  bsdeComparison --> goodDealBounds
  girsanovBrownianCharacterisation --> goodDealBounds
  quantile --> granularPortfolio
  valueAtRisk --> granularPortfolio
  logOptimalNumeraire --> growthOptimalMinimalTime
  sharpeRatio --> grsTest
  noncentralChiSquared --> grsTest
  utilityConjugate --> habitFormationReduction
  haezendonckGoovaertsPremium --> haezendonckGoovaertsDistributionLsc
  multivariateHawkesProcess --> hawkesCovariance
  multivariateHawkesProcess --> hawkesLimitTheorems
  donskerInvariance --> hawkesLimitTheorems
  hawkesProcess --> hawkesNearlyUnstable
  yamadaWatanabeStrong --> hawkesNearlyUnstable
  hawkesNearlyUnstable --> hawkesRoughHestonLimit
  hawkesProcess --> hawkesRoughHestonLimit
  stochasticVolterraEquation --> hawkesRoughHestonLimit
  roughHestonCf --> hawkesRoughHestonLimit
  coxDefaultConstruction --> hazardProcessPricing
  hestonCf --> hestonMarket
  pricingMeasure --> hestonMarket
  hestonCf --> hestonMomentExplosion
  hestonLaw --> hestonMomentExplosion
  hestonPde --> hestonMomentExplosion
  hestonMarket --> hestonMomentExplosion
  regularVariation --> hillEstimator
  quantile --> hillEstimator
  quantileTransform --> hillEstimator
  viscositySolution --> hjbValueViscosity
  hjbViscosityComparison --> hjbValueViscosity
  sdeLipschitzSolution --> hjbValueViscosity
  sdeMarkov --> hjbValueViscosity
  hjmModel --> hjmMusiela
  stochasticFubiniProcess --> hjmMusiela
  hjmModel --> hjmShortRate
  stochasticFubiniProcess --> hjmShortRate
  hjmDriftCondition --> hjmmExistence
  girsanovBrownianCharacterisation --> holmstromMilgromLinearContract
  martingaleRepresentation --> holmstromMilgromLinearContract
  bsdeQuadratic --> holmstromMilgromLinearContract
  bsdeComparison --> holmstromMilgromLinearContract
  asymptoticIndependence --> homotheticAsymptoticIndependence
  homotheticDensity --> homotheticAsymptoticIndependence
  jeulinProgressiveEnlargement --> honestTimeArbitrage
  martingaleRepresentationVector --> honestTimeArbitrage
  noArbitrageFirstKind --> honestTimeArbitrage
  poissonRandomMeasure --> ibnrMarkedPoisson
  poissonRandomMeasureExists --> ibnrMarkedPoisson
  hazardProcessPricing --> immersionHypothesis
  coxDefaultConstruction --> immersionHypothesis
  impactGameEquilibrium --> impactGameContinuousTime
  obizhaevaWang --> impactGameContinuousTime
  transientImpactGame --> impactGameCriticalCost
  impactGameEquilibrium --> impactGameCriticalCost
  convexDecayNoManipulation --> impactGameCriticalCost
  propagatorNoArbitrage --> impactGameEquilibrium
  convexDecayNoManipulation --> impactGameEquilibrium
  impliedVolExistence --> impliedVolPriceAsymptotics
  hazardProcessPricing --> incompleteInformationIntensity
  reflectionPrinciple --> incompleteInformationIntensity
  runningMinimumDrift --> incompleteInformationIntensity
  convexRiskMeasure --> increasingConvexRepresentation
  exponentialIndifferenceEquation --> indifferencePriceIndependentRisk
  exponentialEntropyDuality --> indifferencePriceIndependentRisk
  hedgedEntropicRisk --> indifferencePriceIndependentRisk
  exponentialUtilityConstraints --> indifferencePriceNontradedAsset
  girsanovBrownianCharacterisation --> indifferencePriceNontradedAsset
  convexRiskRepresentation --> infConvolutionPenalty
  lebesgueProperty --> infConvolutionPenalty
  delbaenRepresentation --> infConvolutionPenalty
  transientImpactGame --> infiniteHorizonImpactEquilibrium
  levyCharacterization --> innovationBrownianMotion
  filteredBrownianMotion --> innovationBrownianMotion
  glostenInsiderEquilibrium --> insiderCompetitionNecessary
  jacodInitialEnlargement --> insiderLogUtility
  mertonAdaptedStrategies --> insiderLogUtility
  bidAskMarket --> integrableTradeDecomposition
  copula --> invariantCopulaSingular
  truncationInvariantCopula --> invariantCopulaSingular
  irreversibleInvestmentFirstOrder --> irreversibleInvestmentBaseCapacity
  irreversibleInvestmentProblem --> irreversibleInvestmentFirstOrder
  stochasticExponential --> iteratedIntegralsStochasticExponential
  stochasticIntegralGeneral --> iteratedIntegralsStochasticExponential
  itoIntegralClm --> itoIntegralHorizonFree
  itoFormulaC2 --> itoIntegralHorizonFree
  itoFormulaJumps --> itoIntegralHorizonFree
  vectorBrownianMarketCompleteness --> itoMarketFundamentalTheorems
  girsanovContinuousEmm --> itoMarketFundamentalTheorems
  marketCompleteness --> itoMarketFundamentalTheorems
  continuousSecondFtap --> itoMarketFundamentalTheorems
  martingaleRepresentationVector --> itoMarketFundamentalTheorems
  jacobiVolatility --> jacobiNegativeMoments
  itoDifferential --> jacobiNegativeMoments
  martingaleRepresentation --> jacodInitialEnlargement
  girsanovBrownianCharacterisation --> jacodInitialEnlargement
  levyCharacterization --> jacodInitialEnlargement
  filteredBrownianMotion --> jacodInitialEnlargement
  girsanovBrownianCharacterisation --> jarrowYildirimIndexSde
  black76Caplet --> jarrowYildirimIndexSde
  zeroCouponBondPrice --> jarrowYildirimIndexSde
  hazardProcessPricing --> jeulinProgressiveEnlargement
  specialSemimartingale --> jeulinProgressiveEnlargement
  girsanovSemimartingale --> jeulinProgressiveEnlargement
  innovationBrownianMotion --> kalmanBucyDriftFilter
  itoProductRule --> kalmanBucyDriftFilter
  hjbVerification --> kimOmberg
  mertonAdaptedStrategies --> kimOmberg
  jumpDiffusionLaw --> kouJumpDiffusion
  bsCall --> kouJumpDiffusion
  coherentRiskMeasure --> kusuoka
  delbaenRepresentation --> kusuoka
  lawInvariantFatou --> kusuoka
  quantileTransform --> kusuoka
  expectedShortfall --> kusuoka
  kyleSequential --> kyleContinuousLimit
  backEquilibrium --> kyleDynamicInformation
  itoFormulaC2 --> kyleDynamicInformation
  kyleDepthDual --> kyleMultiassetDepthMartingale
  backEquilibrium --> kyleRandomHorizon
  itoFormulaC2 --> kyleRandomHorizon
  kyleEquilibrium --> kyleSeveralInsiders
  kyleEquilibriumUnique --> kyleSeveralInsiders
  secondFtapIntegral --> largeMarketContiguity
  secondFtapJumps --> largeMarketContiguity
  unboundedJumpSuperhedging --> largeMarketContiguity
  delbaenSchachermayer --> largeMarketFtap
  emeryTopology --> largeMarketFtap
  emeryComplete --> largeMarketFtap
  wealthProcessesEmery --> largeMarketFtap
  indifferencePriceNontradedAsset --> largePositionIndifferencePrice
  lawInvariant --> lawInvariantFatou
  convexRiskMeasure --> lawInvariantFatou
  fatouProperty --> lawInvariantFatou
  convexRiskRepresentation --> lawInvariantFatou
  quantileTransform --> lawInvariantFatou
  fatouProperty --> lawInvariantFatouDual
  lawInvariant --> lawInvariantFatouDual
  monotoneConvexContinuity --> lawInvariantLpContinuity
  lawInvariant --> lawInvariantLpContinuity
  quantileTransform --> lawInvariantLpContinuity
  quantileConvergenceInDistribution --> lawInvariantLpContinuity
  glivenkoCantelli --> lawInvariantLpContinuity
  hjbVerification --> leastRuinDiffusion
  runningMinimumDrift --> leastRuinDiffusion
  hjbVerification --> leastRuinInvestment
  jumpDiffusionPriceEquation --> leastRuinInvestment
  ruinRiskyInvestment --> leastRuinInvestment
  convexRiskRepresentation --> lebesgueProperty
  fatouProperty --> lebesgueProperty
  esContinuityFromBelow --> lebesgueProperty
  continuityFromAboveFails --> lebesgueProperty
  perpetualAmerican --> levyPerpetualStopping
  strongMarkov --> levyPerpetualStopping
  survivalModel --> lifeTableFractionalAges
  hjbVerificationInfiniteHorizon --> lifetimeRuinInvestment
  brownianMotion --> lifetimeRuinInvestment
  quantile --> limitMarketOrderSplit
  verificationControlledJumps --> liquidationLimitOrders
  bsdeLipschitz --> liquidationSingularBsde
  bsdeComparison --> liquidationSingularBsde
  itoProductRule --> liquidationSingularBsde
  snellEnvelopeContinuous --> liquidationUnknownDrift
  brownianMotion --> liquidationValueDecreasingVolatility
  stoppingRule --> liquidationValueDecreasingVolatility
  changeOfNumeraire --> logOptimalNumeraire
  continuousSelfFinancing --> logOptimalNumeraire
  girsanovContinuousEmm --> logOptimalNumeraire
  finiteDynamicLogNumeraire --> logOptimalNumeraire
  innovationBrownianMotion --> logUtilityPartialInformation
  mertonAdaptedStrategies --> logUtilityPartialInformation
  continuousSelfFinancing --> logUtilityPartialInformation
  gyongyMimicking --> lognormalMixtureDynamics
  sdeLipschitzSolution --> lognormalMixtureDynamics
  gartnerEllis --> longMaturitySmile
  impliedVolPriceAsymptotics --> longMaturitySmile
  hestonMomentExplosion --> longMaturitySmile
  hestonCf --> longMaturitySmile
  market --> longOnlyArbitrageExclusion
  pricingFunctional --> longRatesNeverFall
  mertonAdaptedStrategies --> longRunOutperformance
  girsanovBrownianCharacterisation --> longRunOutperformance
  itoFormulaC2 --> longRunPowerUtility
  girsanovSemimartingale --> longRunPowerUtility
  mertonAdaptedStrategies --> longRunPowerUtility
  perronFrobeniusMarkov --> longTermFactorisation
  longstaffSchwartzPopulation --> longstaffSchwartz
  snellEnvelope --> longstaffSchwartz
  monteCarloPricing --> longstaffSchwartz
  snellEnvelope --> lowerSnellEnvelope
  snellEnvelope --> lowerSnellEnvelope
  bsdeLipschitz --> lqOpenLoopEquilibrium
  calibratedLsvSolution --> lsvCalibratedUniqueness
  sdeUniquenessInLaw --> lsvCalibratedUniqueness
  delbaenRepresentation --> mStableTimeConsistency
  dynamicRiskConsistency --> mStableTimeConsistency
  mackChainLadder --> mackReserveError
  marchenkoPasturLaw --> marchenkoPasturLimit
  verificationControlledJumps --> marketMakingGeneralIntensity
  avellanedaStoikovSolution --> marketMakingGeneralIntensity
  brownianMotion --> marketMakingGeneralIntensity
  avellanedaStoikovSolution --> marketMakingStationaryQuotes
  dynamicProgrammingMeasurableSelection --> markovRiskDynamicProgramming
  dynamicRiskConsistency --> markovRiskDynamicProgramming
  martingaleSchrodingerBridge --> martingaleSchrodingerPotentials
  convexOrder --> martingaleSchrodingerPotentials
  kazamakiBmo --> matrixReverseHolderFails
  sdeWeakSolution --> matrixReverseHolderFails
  onePeriodUtilityMaximisation --> maxminNoTrade
  meanFieldSde --> meanFieldAdditiveNoise
  brownianMotion --> meanFieldAdditiveNoise
  sdePathwiseUniqueness --> meanFieldAdditiveNoise
  meanVarianceContinuous --> meanVarianceCone
  continuousSelfFinancing --> meanVarianceContinuous
  itoIntegralClm --> meanVarianceContinuous
  itoFormulaC2 --> meanVarianceContinuous
  gbm --> meanVarianceContinuous
  equilibriumControl --> meanVarianceEquilibrium
  meanVarianceContinuous --> meanVarianceNoBankruptcy
  admissibleReplication --> meanVarianceNoBankruptcy
  hjbVerificationInfiniteHorizon --> mertonConsumption
  mertonAdaptedStrategies --> mertonConsumption
  completeMarketOptimalWealth --> mertonDualHeatEquation
  utilityConjugate --> mertonDualHeatEquation
  feynmanKacHeatEq --> mertonDualHeatEquation
  jumpDiffusionDrivers --> mertonJumpDiffusion
  itoLevyFormula --> mertonJumpDiffusion
  mertonAdaptedStrategies --> mertonJumpDiffusion
  hjbVerification --> mertonLifeInsurance
  mertonAdaptedStrategies --> mertonLifeInsurance
  survivalModel --> mertonLifeInsurance
  jumpDiffusionMixing --> mertonPide
  bsPde --> mertonPide
  mertonPortfolioFraction --> mertonRiskConstraint
  mertonAdaptedStrategies --> mertonRiskConstraint
  convexRiskMeasure --> monotoneConvexContinuity
  meanVarianceContinuous --> monotoneMeanVariance
  wienerIntegral --> movingAverageRoughnessAndMemory
  hjmDriftCondition --> multiCurveDriftCondition
  forwardMeasure --> multiCurveDriftCondition
  densityProcess --> multiCurveDriftCondition
  breedenLitzenberger --> multiassetBreedenLitzenberger
  carrMadan --> multiassetBreedenLitzenberger
  optimalDividendProblem --> multidimensionalDividendBoundary
  multipleStoppingSnell --> multipleStoppingDual
  snellDoobDecomposition --> multipleStoppingDual
  snellEnvelope --> multipleStoppingSnell
  snellEnvelope --> multipleStoppingSnell
  singularControlOptimalStopping --> multiplicativeImpactLiquidation
  obizhaevaWang --> multiplicativeImpactLiquidation
  setValuedRiskMeasure --> multiportfolioTimeConsistency
  dynamicRiskConsistency --> multiportfolioTimeConsistency
  kramkovSchachermayer --> mutualFundNumeraire
  logOptimalNumeraire --> mutualFundNumeraire
  martingaleRepresentation --> mutualFundNumeraire
  mixedCohortTontine --> naturalTontineEquitableUnique
  hjmDriftCondition --> nelsonSiegelInconsistent
  itoFormulaPredictableCoefficients --> nelsonSiegelInconsistent
  itoProcessLocalMartingaleIffZeroDrift --> nelsonSiegelInconsistent
  dmwFtap --> noArbitrageBeforeRandomTimeDiscrete
  dmwMultiAsset --> noArbitrageBeforeRandomTimeDiscrete
  finiteVariationLocalMartingale --> noIncreasingProfit
  continuousSelfFinancing --> noIncreasingProfit
  proportionalCostMarket --> noTradeRegionLongRun
  reflectedSdeSolution --> noTradeRegionLongRun
  utilityConjugate --> nonConcaveUtilityConcavification
  equilibriumControl --> nonExponentialDiscountingMerton
  mertonAdaptedStrategies --> nonExponentialDiscountingMerton
  market --> nontradableNumeraireCompleteness
  continuousSecondFtap --> nontradableNumeraireCompleteness
  completeMixability --> normInequalitiesCompleteMixability
  lawDeterminedNorm --> normInequalitiesCompleteMixability
  girsanovBrownianCharacterisation --> novikovDensityMartingale
  continuousDoleansExponential --> novikovDensityMartingale
  noArbitrageFirstKind --> numerairePortfolioExistence
  nupbrSigmaMartingaleDeflator --> numerairePortfolioExistence
  wealthProcessesEmery --> numerairePortfolioExistence
  jeulinProgressiveEnlargement --> nupbrBeforeRandomTime
  nupbrSigmaMartingaleDeflator --> nupbrBeforeRandomTime
  noArbitrageFirstKind --> nupbrSigmaMartingaleDeflator
  sigmaMartingale --> nupbrSigmaMartingaleDeflator
  delbaenSchachermayerSigma --> nupbrSigmaMartingaleDeflator
  integrabilityContinuousSemimartingale --> nupbrSigmaMartingaleDeflator
  propagatorNoArbitrage --> obizhaevaWang
  consumptionInvestmentDuality --> opportunityProcess
  utilityConjugate --> opportunityProcess
  martingaleRepresentationVector --> optimalRelativeArbitrage
  relativeArbitrageVolatility --> optimalRelativeArbitrage
  itoFormulaContinuousSemimartingales --> optimalRelativeArbitrage
  optimalRelativeArbitrage --> optimalRelativeArbitrageEigenvalueBound
  reflectedBsde --> optimalSwitching
  survivalFunction --> optimalTontine
  convexRiskRepresentation --> optimizedCertaintyEquivalent
  rockafellarUryasev --> optimizedCertaintyEquivalent
  entropicLeastPenalty --> optimizedCertaintyEquivalent
  expectedShortfallDual --> optimizedCertaintyEquivalent
  itoFormulaLocalContdiff --> optionPriceDecomposition
  martingaleRepresentation --> optionPriceDecomposition
  bsPde --> optionPriceDecomposition
  markovPathMeasure --> orderBookErgodicity
  poissonProcess --> orderBookErgodicity
  orderBookErgodicity --> orderBookStationaryDepth
  arrivalCount --> orderQueueFluidLimit
  quantileElicitability --> osbandPrinciple
  itoFormulaC2 --> ouOptimalEntryExit
  brownianMotion --> ouOptimalEntryExit
  expectedUtility --> paretoRiskSharing
  marginalUtilityIsSdf --> paretoRiskSharing
  valueAtRisk --> paretoVarSuperadditivity
  quantile --> paretoVarSuperadditivity
  generalizedPareto --> paretoVarSuperadditivity
  distortionRiskmetric --> paretoWeightedSumRiskmetrics
  comonotoneImprovement --> paretoWeightedSumRiskmetrics
  nondominatedModel --> pathwiseSuperhedgingDuality
  valueAtRisk --> pelveDeterminesTail
  expectedShortfall --> pelveDeterminesTail
  pelve --> pelveDeterminesTail
  regularVariation --> pelveDeterminesTail
  perpetualAmerican --> perpetualGameCall
  itoFormulaC2 --> perpetualGameCall
  fisherTippettGnedenko --> pickandsBalkemaDeHaan
  markowitzLagrangian --> plugInPortfolioLoss
  convexRiskMeasure --> plugInRateQRegular
  lawInvariant --> plugInRateQRegular
  expectedShortfall --> plugInRateQRegular
  kusuoka --> plugInRateQRegular
  pointwiseSuperhedgingDuality --> pointwiseFtap
  discreteSuperhedgingDuality --> pointwiseSuperhedgingDuality
  finiteSemistaticSuperhedging --> pointwiseSuperhedgingDuality
  completeMarketOptimalWealth --> portfolioTurnpike
  utilityConjugate --> portfolioTurnpike
  pricingFunctional --> positiveRatesPotential
  stableLaw --> positiveStableSuperCauchy
  superCauchy --> positiveStableSuperCauchy
  nonlinearPropagatorCost --> powerLawPropagatorManipulation
  executionNonlinearImpact --> powerLawPropagatorManipulation
  bsdeQuadratic --> powerUtilityConstraints
  exponentialUtilityConstraints --> powerUtilityConstraints
  mertonAdaptedStrategies --> powerUtilityDistortion
  itoFormulaC2 --> powerUtilityDistortion
  girsanovBrownianCharacterisation --> powerUtilityDistortion
  kramkovSchachermayer --> powerUtilityValueDerivative
  logOptimalNumeraire --> powerUtilityValueDerivative
  donskerInvariance --> priceLimitMarkovRenewal
  perronFrobeniusMarkov --> priceLimitMarkovRenewal
  sdeHolderSolution --> pricingEquationUniqueness
  feynmanKacVariableCoefficient --> pricingEquationUniqueness
  itoFormulaLocalContdiff --> pricingEquationUniqueness
  riskMeasureForProcesses --> processRiskSingleProcess
  fatouProperty --> processRiskSingleProcess
  advanceInformationFiltration --> progressiveInsiderViability
  jacodInitialEnlargement --> progressiveInsiderViability
  insiderLogUtility --> progressiveInsiderViability
  brownianBridge --> progressiveInsiderViability
  brownianMotion --> proportionalImpactLiquidation
  executionNonlinearImpact --> proportionalImpactLiquidation
  prospectTheoryValue --> prospectTheoryDiscreteWellPosedness
  prospectTheoryWellPosedness --> prospectTheoryDiscreteWellPosedness
  prospectTheoryValue --> prospectTheoryOptimalPortfolio
  quantileTransform --> prospectTheoryOptimalPortfolio
  quantile --> prospectTheoryOptimalPortfolio
  prospectTheoryValue --> prospectTheoryWellPosedness
  quantile --> prospectTheoryWellPosedness
  rankBasedDiffusion --> pureHybridCurveConvexity
  completeMarketOptimalWealth --> quantileEfficientHedging
  quantileTransform --> quantileFormulation
  quantile --> quantileFormulation
  aggregationSet --> quantileMixtureAggregation
  quantile --> quantileMixtureAggregation
  valueAtRisk --> quantileRiskSharing
  expectedShortfall --> quantileRiskSharing
  quantileTransform --> quantileRiskSharing
  quasiOuProcess --> quasiOuLogMomentExistence
  convexRiskRepresentation --> quasiconvexRiskRepresentation
  fatouProperty --> quasiconvexRiskRepresentation
  poissonProcess --> queueDepletionTime
  orderBookUpMove --> queueDepletionTime
  radnerEquilibrium --> radnerUniquenessCara
  bsdeQuadratic --> radnerUniquenessCara
  rankBasedDiffusion --> rankDiffusionStrongAfterTripleCollision
  sdePathwiseUniqueness --> rankDiffusionStrongAfterTripleCollision
  rankBasedDiffusion --> rankVolatilityStabilizedUniqueness
  sdeUniquenessInLaw --> rankVolatilityStabilizedUniqueness
  itoDifferential --> realisedVarianceClt
  itoProductRule --> realisedVarianceClt
  quadraticVariation --> realisedVarianceClt
  burkholderDavisGundy --> realisedVarianceClt
  lindebergClt --> realisedVarianceClt
  realisedVarianceClt --> realisedVarianceTwoScales
  poissonProcess --> realizedVarianceOrderAsymmetric
  convexOrder --> realizedVarianceOrderAsymmetric
  bsdeLipschitz --> reflectedBsde
  snellEnvelopeContinuous --> reflectedBsde
  sdeLipschitzSolution --> reflectedSdeSolution
  brownianFamily --> reflectedSdeSolution
  riskMeasureFamilies --> reinsuranceLayers
  expectedShortfall --> reinsuranceLayers
  deductibleOptimal --> reinsuranceLayers
  functionallyGeneratedPortfolios --> relativeArbitrageVolatility
  semimartingaleIntegral --> relativeArbitrageVolatility
  mertonExponentialConstraints --> relativePerformanceEquilibrium
  mertonAdaptedStrategies --> relativePerformanceEquilibrium
  girsanovBrownianCharacterisation --> relativePerformanceEquilibrium
  coneSeparation --> replicatingMarketMakers
  coherentRiskMeasure --> riskDeviationCorrespondence
  coherentRiskRepresentation --> riskDeviationCorrespondence
  convexRiskMeasure --> riskIndifferencePriceBounds
  convexRiskRepresentation --> riskIndifferencePriceBounds
  kunitaWatanabeDecomposition --> riskMinimisingPaymentProcesses
  varianceOptimalHedgeJumps --> riskMinimisingPaymentProcesses
  riskSharingGame --> riskSharingGameUniqueness
  nondominatedModel --> robustAmericanIrregularDuality
  snellEnvelope --> robustAmericanIrregularDuality
  robustSnellAggregation --> robustAmericanIrregularDuality
  itoFormulaLocalContdiff --> robustAsymptoticGrowth
  discreteUtilityMaximisation --> robustDiscreteUtilityMaximisation
  robustDynamicProgrammingStep --> robustDiscreteUtilityMaximisation
  conditionalLaws --> robustDiscreteUtilityMaximisation
  onePeriodUtilityMaximisation --> robustDiscreteUtilityMaximisation
  nondominatedModel --> robustFtapNondominated
  dmwMultiAsset --> robustFtapNondominated
  robustDynamicProgrammingStep --> robustFtapNondominated
  mertonAdaptedStrategies --> robustMertonSaddlePoint
  mertonPortfolioFraction --> robustMertonSaddlePoint
  itoFormulaPredictableCoefficients --> robustMertonSaddlePoint
  brownianMotion --> rootRostVarianceBound
  strongMarkov --> rootRostVarianceBound
  viscositySolution --> rootRostVarianceBound
  roughBergomiModel --> roughBergomiMoments
  wienerIntegral --> roughBergomiMoments
  fullHorizonItoIntegral --> roughBergomiMoments
  stochasticVolterraExistence --> roughHestonCf
  stochasticVolterraEquation --> roughHestonCf
  girsanovBrownianCharacterisation --> roughHestonCf
  stochasticVolterraEquation --> roughHestonPathwiseUniqueness
  stochasticVolterraExistence --> roughHestonPathwiseUniqueness
  roughLognormalSv --> roughLognormalPositivity
  roughLognormalSv --> roughLognormalStrictLocal
  localMartingale --> roughLognormalStrictLocal
  largeDeviationPrinciple --> roughVolatilityShortTimeLdp
  freidlinWentzell --> roughVolatilityShortTimeLdp
  impliedVolPriceAsymptotics --> roughVolatilityShortTimeLdp
  stochasticVolterraEquation --> roughVolatilityShortTimeLdp
  ruinGeometricSum --> ruinDiffusionApproximation
  runningMinimumDrift --> ruinDiffusionApproximation
  exponentialRuinBound --> ruinInterestReinsurance
  gbm --> ruinRiskyInvestment
  poissonProcess --> ruinRiskyInvestment
  cramerLundbergClaims --> ruinRiskyInvestment
  goldieImplicitRenewal --> ruinRiskyInvestment
  poissonInterarrivalIid --> ruinRiskyInvestment
  sabrModel --> sabrHagan
  impliedVolExistence --> sabrHagan
  sabrModel --> sabrMassAtZero
  sabrAbsorbedUniqueness --> sabrMassAtZero
  cevCall --> sabrMassAtZero
  scaleFunction --> scaleFunctionExit
  ruinGeometricSum --> scaleFunctionExit
  distortionRiskmetric --> scenarioPoolingEquivalence
  convexOrder --> scenarioPoolingEquivalence
  coherentRiskMeasure --> schmeidlerRepresentation
  sdeWeakSolution --> sdeLpqWeakNonuniqueness
  sdeUniquenessInLaw --> sdeLpqWeakNonuniqueness
  semistaticNoArbitrage --> semistaticFtap
  dmwFtap --> semistaticFtap
  setValuedRiskMeasure --> setValuedRiskDuality
  coherentRiskRepresentation --> setValuedRiskDuality
  convexRiskRepresentation --> setValuedRiskDuality
  transactionCostDuality --> shadowPriceContinuous
  itoFormulaC2 --> sheppStoppingRule
  functionallyGeneratedPortfolios --> shortHorizonRelativeArbitrage
  relativeArbitrageVolatility --> shortHorizonRelativeArbitrage
  roughVolatilityShortTimeLdp --> shortMaturityAtmSkew
  impliedVolPriceAsymptotics --> shortMaturityAtmSkew
  impliedVolExistence --> shortMaturityHarmonicMean
  sdeLipschitzSolution --> shortMaturityHarmonicMean
  girsanovBrownianCharacterisation --> shortMaturityHarmonicMean
  itoFormulaC2 --> shortMaturityHarmonicMean
  impliedVolPriceAsymptotics --> shortMaturityLevyJumps
  jumpDiffusionLogReturn --> shortMaturityLevyJumps
  freidlinWentzell --> shortMaturityStochasticVol
  impliedVolPriceAsymptotics --> shortMaturityStochasticVol
  sdeLipschitzSolution --> shortMaturityStochasticVol
  shortSaleFtapDiscrete --> shortSaleFtap
  delbaenSchachermayer --> shortSaleFtap
  wealthProcessesEmery --> shortSaleFtap
  stiemke --> shortSaleFtapDiscrete
  firstFtap --> shortSaleFtapDiscrete
  utilityShortfallRisk --> shortfallRiskPenalty
  convexRiskRepresentation --> shortfallRiskPenalty
  entropicLeastPenalty --> shortfallRiskPenalty
  americanPrice --> shoutFloorValue
  bsCall --> shoutFloorValue
  putCallParity --> shoutFloorValue
  shoutPutValue --> shoutPutBoundaryMonotone
  stoppingRule --> shoutPutBoundaryMonotone
  changeOfNumeraire --> siegelParadox
  pathSignature --> signatureLengthConjecture
  continuousFtap --> simpleStrategyArbitrage
  snellEnvelopeContinuous --> singularControlOptimalStopping
  reflectedSdeSolution --> singularTrackingBand
  itoFormulaJumps --> singularTrackingBand
  itoFormulaJumps --> singularVerification
  hjbVerificationInfiniteHorizon --> singularVerification
  brownianMotion --> skorokhodEmbeddingDuality
  strongMarkov --> skorokhodEmbeddingDuality
  azemaYorLookbackBound --> skorokhodEmbeddingDuality
  proportionalCostMarket --> smallCostCaraItoPrice
  exponentialEntropyDuality --> smallCostCaraItoPrice
  reflectedSdeSolution --> smallCostCaraItoPrice
  proportionalCostMarket --> smallCostConsumptionExpansion
  mertonConsumption --> smallCostConsumptionExpansion
  viscositySolution --> smallCostConsumptionExpansion
  singularTrackingBand --> smallCostConsumptionExpansion
  hjbVerification --> smallPriceImpactTracking
  feynmanKacVariableCoefficient --> smallPriceImpactTracking
  itoFormulaC2 --> smallPriceImpactTracking
  carrLeeMoment --> smileTailLimit
  impliedVolExistence --> smileTailLimit
  regularVariation --> smileTailLimit
  smileNoArbitrage --> smileWingsAndCalendar
  impliedVolLargeStrike --> smileWingsAndCalendar
  marketCallPriceNormalized --> smileWingsAndCalendar
  convexOrder --> smileWingsAndCalendar
  compensator --> snellEnvelopeContinuous
  usualStochasticOrder --> stPetersburgDominance
  branchingDensitySpde --> stableBranchingSpdeThreshold
  sdePathwiseUniqueness --> stableBranchingSpdeThreshold
  supercooledStefanSolution --> stefanMinimalShiftStability
  supercooledStefanSolution --> stefanUniqueness
  conditionalFullSupport --> stickyConsistentPriceSystem
  proportionalCostMarket --> stickyConsistentPriceSystem
  stiglerLuckockModel --> stiglerLuckockCriticalInvariantLaw
  stochasticFubini --> stochasticFubiniLevy
  compensatedPoissonIntegral --> stochasticFubiniLevy
  bsdeLipschitz --> stochasticMaximumPrinciple
  sdeLipschitzSolution --> stochasticMaximumPrinciple
  bsdeLipschitz --> stochasticMaximumPrincipleSufficient
  sdeLipschitzSolution --> stochasticMaximumPrincipleSufficient
  girsanovBrownianCharacterisation --> stochasticVolMartingality
  sdeLipschitzSolution --> stochasticVolMartingality
  jumpDiffusionMixing --> stochasticVolatilityMixing
  itoIntegralClm --> stochasticVolatilityMixing
  impliedVolExistence --> stochasticVolatilityMixing
  stochasticVolterraLipschitz --> stochasticVolterraExistence
  cramerLundbergClaims --> subexponentialRuin
  poissonInterarrivalIid --> subexponentialRuin
  ruinGeometricSum --> subexponentialRuin
  subexponentialRandomSum --> subexponentialRuin
  branchingDensitySpde --> superBrownianDensityPathwiseUniqueness
  sdePathwiseUniqueness --> superBrownianDensityPathwiseUniqueness
  martingaleRepresentationL1 --> superhedgingWithoutEmm
  martingaleRepresentationVector --> superhedgingWithoutEmm
  continuousSelfFinancing --> superhedgingWithoutEmm
  proportionalCostMarket --> superreplicationProportionalCosts
  rawSvi --> sviFukasawaStrict
  sviDurrlemanFunction --> sviFukasawaStrict
  snellEnvelope --> swingBangBang
  refractedSwingValue --> swingPutBoundaryMonotone
  americanPutValue --> swingPutBoundaryMonotone
  swingBangBang --> swingSingleMartingaleDual
  convexRiskMeasure --> systemicRiskAggregation
  convexRiskRepresentation --> systemicRiskDuality
  systemicRiskAggregation --> systemicRiskDuality
  coherentRiskContributions --> tascheAllocationSuitability
  eulerAllocation --> tascheAllocationSuitability
  entropicRiskSharing --> thinMarketNashUnique
  relaxedControlledDiffusion --> timeInconsistentEquilibrium
  equilibriumControl --> timeInconsistentEquilibrium
  markovPathMeasure --> timeInconsistentStopping
  markovPathLaw --> timeInconsistentStopping
  forwardPerformance --> timeMonotoneForwardPerformance
  itoFormulaC2 --> timeMonotoneForwardPerformance
  ruinGeometricSum --> timeOfRuinTransform
  almgrenChrissContinuous --> tradeCrowdingMeanField
  finiteHorizonConsumptionWithCosts --> transactionCostBoundaryComparativeStatics
  proportionalCostMarket --> transactionCostDuality
  abstractUtilityDuality --> transactionCostDuality
  convexDecayNoManipulation --> transientImpactOptimal
  bsCall --> twoAssetOptionFormulas
  heynenKatIndependent --> twoAssetOptionFormulas
  runningMinimumDrift --> twoAssetOptionFormulas
  calibratedLsvSolution --> twoRegimeLsvUniqueness
  sdeUniquenessInLaw --> twoRegimeLsvUniqueness
  bsPde --> uncertainVolatilityConvexSuperhedging
  bsGreeks --> uncertainVolatilityConvexSuperhedging
  itoFormulaContinuousSemimartingales --> uncertainVolatilityConvexSuperhedging
  nondominatedModel --> uncertainVolatilitySuperhedging
  hjbValueViscosity --> uncertainVolatilitySuperhedging
  uncertainVolatilityConvexSuperhedging --> uncertainVolatilitySuperhedging
  completeMixability --> uniformConvexCompleteMixability
  frechetHoeffding --> uniformConvexCompleteMixability
  relativeArbitrageVolatility --> universalArbitrageThreeStocks
  functionallyGeneratedPortfolios --> universalArbitrageThreeStocks
  kramkovSchachermayer --> utilityDualityBoundedEndowment
  utilityConjugate --> utilityDualityBoundedEndowment
  jumpSuperhedging --> utilityDualityBoundedEndowment
  kramkovSchachermayer --> utilityDualityWholeLine
  jumpSuperhedging --> utilityDualityWholeLine
  kramkovSchachermayer --> utilityMaximisationStability
  utilityConjugate --> utilityMaximisationStability
  completeMarketOptimalWealth --> utilityShortfallConstraint
  utilityConjugate --> utilityShortfallConstraint
  regularVariation --> varHeavyTailSum
  valueAtRisk --> varHeavyTailSum
  varNotSubadditive --> varHeavyTailSum
  freidlinWentzell --> varadhanShortTimeDensity
  bsCall --> varianceGammaCall
  controlledIntensity --> verificationControlledJumps
  bichtelerDellacherie --> viabilityForcesSemimartingale
  modelFreeVariance --> vixFutureBounds
  sdeHolderSolution --> vixFutureBounds
  almgrenChrissContinuous --> vwapOptimalExecution
  feynmanKacHeatEq --> widderBackwardHeat
  impliedVolExistence --> wingExpansionDensityTail
  impliedVolLargeStrike --> wingExpansionDensityTail
  affineDiffusionCanonical --> wishartLaplaceTransform
  itoFormulaC2 --> wishartLaplaceTransform
  sdeWeakSolution --> wishartLaplaceTransform
  innovationBrownianMotion --> wonhamFilter
  martingaleRepresentation --> wonhamFilter
  girsanovBrownianCharacterisation --> wonhamFilter
  spectralStepCoherence --> worstCaseSpectralRisk
  quantile --> worstCaseSpectralRisk
  quantileTransform --> worstCaseSpectralRisk
  valueAtRisk --> worstCaseSpectralRisk
  expectedShortfall --> worstCaseSpectralRisk
  bsdeLipschitz --> xvaBsde
  bsdeComparison --> xvaBsde
  itoProductRule --> xvaBsde

  classDef proved fill:#d4edda,stroke:#28a745,color:#111;
  classDef upstream fill:#d9e8f6,stroke:#1f6fb2,color:#111;
  classDef partial fill:#ffe5d0,stroke:#d9534f,color:#111;
  classDef frontier fill:#fff3cd,stroke:#d39e00,color:#111;
```

| node | status | issues |
|---|---|---|
| `def:admissible-gain` Admissible gains as limits of trading strategies | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aadmissible-gain%22%20in%3Abody) |
| `def:american-put-free-boundary-problem` The free-boundary problem of the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-put-free-boundary-problem%22%20in%3Abody) |
| `def:arrival-count` Counting process of waiting times | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aarrival-count%22%20in%3Abody) |
| `def:attainable-wealth` Attainable terminal wealth | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aattainable-wealth%22%20in%3Abody) |
| `def:binomial-density` Density of one change of coin | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abinomial-density%22%20in%3Abody) |
| `def:bivariate-normal` The standard bivariate normal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abivariate-normal%22%20in%3Abody) |
| `def:black-scholes-law` Black–Scholes terminal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ablack-scholes-law%22%20in%3Abody) |
| `def:bond-convexity` Convexity of a bond portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abond-convexity%22%20in%3Abody) |
| `def:bond-duration` Duration of a bond portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abond-duration%22%20in%3Abody) |
| `def:bounded-replication` Bounded replication by trading limits | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abounded-replication%22%20in%3Abody) |
| `def:brownian-motion` Brownian motion (Mathlib, upstream) | ✅ upstream | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-motion%22%20in%3Abody) |
| `def:brownian-natural-filtration` Natural Brownian filtration | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-natural-filtration%22%20in%3Abody) |
| `def:call-transform` Call prices of a law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acall-transform%22%20in%3Abody) |
| `def:chain-ladder-prediction` Chain-ladder prediction | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Achain-ladder-prediction%22%20in%3Abody) |
| `def:clayton-copula` The Clayton copula function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aclayton-copula%22%20in%3Abody) |
| `def:coin-flip-measure` The coin-flip path law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acoin-flip-measure%22%20in%3Abody) |
| `def:complete-mixability` Complete mixability | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acomplete-mixability%22%20in%3Abody) |
| `def:compound-mass` Law of the aggregate claims | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acompound-mass%22%20in%3Abody) |
| `def:conditional-laws` Families of laws with conditional laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconditional-laws%22%20in%3Abody) |
| `def:constant-mean-invariant` Invariant of a constant-mean pool | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconstant-mean-invariant%22%20in%3Abody) |
| `def:constant-rate-factor` Constant-rate factor | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconstant-rate-factor%22%20in%3Abody) |
| `def:continuous-doleans-exponential` Continuous Doléans exponential | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontinuous-doleans-exponential%22%20in%3Abody) |
| `def:contract` Contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontract%22%20in%3Abody) |
| `def:contract-value` Value of a cashflow claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontract-value%22%20in%3Abody) |
| `def:convex-order` Convex order | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconvex-order%22%20in%3Abody) |
| `def:convex-risk-measure` Convex risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconvex-risk-measure%22%20in%3Abody) |
| `def:copula` Copula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acopula%22%20in%3Abody) |
| `def:copula-of-vector` The copula of a random vector | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acopula-of-vector%22%20in%3Abody) |
| `def:cost-of-capital` Conditional cost of capital | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acost-of-capital%22%20in%3Abody) |
| `def:cox-default-time` Default time of a hazard process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acox-default-time%22%20in%3Abody) |
| `def:crr-risk-neutral-probability` Risk-neutral probability of the binomial tree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acrr-risk-neutral-probability%22%20in%3Abody) |
| `def:dcf-discount-denominator` Discounting at deterministic rates | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adcf-discount-denominator%22%20in%3Abody) |
| `def:emm` Equivalent martingale measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aemm%22%20in%3Abody) |
| `def:entropy-projection` The law of least relative entropy in a set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aentropy-projection%22%20in%3Abody) |
| `def:equicorrelation-matrix` Equicorrelation matrix | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aequicorrelation-matrix%22%20in%3Abody) |
| `def:ess-sup-loss` The essential supremum as a risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aess-sup-loss%22%20in%3Abody) |
| `def:exp-moment-index` The two exponential-moment indices of a law in a scale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aexp-moment-index%22%20in%3Abody) |
| `def:expected-utility` Expected utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aexpected-utility%22%20in%3Abody) |
| `def:fatou-property` The Fatou property of a risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afatou-property%22%20in%3Abody) |
| `def:finite-stationary-distribution` Stationary distribution of a finite chain | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afinite-stationary-distribution%22%20in%3Abody) |
| `def:fx-forward` The cost-of-carry forward | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afx-forward%22%20in%3Abody) |
| `def:gaussian-expected-shortfall` Gaussian expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-expected-shortfall%22%20in%3Abody) |
| `def:gaussian-value-at-risk` Gaussian value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-value-at-risk%22%20in%3Abody) |
| `def:gbm` Geometric Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agbm%22%20in%3Abody) |
| `def:generalized-pareto` The generalized Pareto tail | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ageneralized-pareto%22%20in%3Abody) |
| `def:gev` The generalized extreme value distribution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agev%22%20in%3Abody) |
| `def:glosten-milgrom-posterior` Belief after a buy order | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aglosten-milgrom-posterior%22%20in%3Abody) |
| `def:hazard-survival` Survival curve of a hazard rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahazard-survival%22%20in%3Abody) |
| `def:heat-solution` The heat-kernel solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aheat-solution%22%20in%3Abody) |
| `def:heston-affine-intercept` Heston affine intercept | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aheston-affine-intercept%22%20in%3Abody) |
| `def:integral-operator` Integral of the locally bounded predictable processes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aintegral-operator%22%20in%3Abody) |
| `def:interpolation-knots` Quotes at finitely many strikes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ainterpolation-knots%22%20in%3Abody) |
| `def:jump-diffusion-log-return` Jump-diffusion log-return | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ajump-diffusion-log-return%22%20in%3Abody) |
| `def:lambda-value-at-risk` Lambda value at risk for a capacity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alambda-value-at-risk%22%20in%3Abody) |
| `def:latent-mixture` Claims that are independent given a risk parameter | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alatent-mixture%22%20in%3Abody) |
| `def:law-invariant` Law-invariant risk functional | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alaw-invariant%22%20in%3Abody) |
| `def:lending-exchange-rate` Exchange rate of a lending pool | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alending-exchange-rate%22%20in%3Abody) |
| `def:level-annuity` Level annuity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alevel-annuity%22%20in%3Abody) |
| `def:local-martingale` Local martingale (BrownianMotion, upstream) | ✅ upstream | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alocal-martingale%22%20in%3Abody) |
| `def:lundberg-adjustment-coefficient` Lundberg adjustment coefficient | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alundberg-adjustment-coefficient%22%20in%3Abody) |
| `def:malliavin-derivative` The Malliavin derivative | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amalliavin-derivative%22%20in%3Abody) |
| `def:marchenko-pastur-law` The Marchenko–Pastur law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarchenko-pastur-law%22%20in%3Abody) |
| `def:market` Market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarket%22%20in%3Abody) |
| `def:market-beta` Market beta | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarket-beta%22%20in%3Abody) |
| `def:markov-martingale` Markov martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarkov-martingale%22%20in%3Abody) |
| `def:markov-path-measure` The Markov path measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarkov-path-measure%22%20in%3Abody) |
| `def:merton-spot` The compensated spot after n jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amerton-spot%22%20in%3Abody) |
| `def:nflvr` No free lunch with vanishing risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anflvr%22%20in%3Abody) |
| `def:no-arbitrage` No arbitrage in discrete time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ano-arbitrage%22%20in%3Abody) |
| `def:one-period-optimal-portfolio` Optimal portfolio in one period | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aone-period-optimal-portfolio%22%20in%3Abody) |
| `def:optimal-dividend-problem` The optimal dividend problem of several insurers | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aoptimal-dividend-problem%22%20in%3Abody) |
| `def:optimal-plan-bid-ask` Optimal consumption plan at bid and ask prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aoptimal-plan-bid-ask%22%20in%3Abody) |
| `def:path-covariation` The covariation of one path along grids | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apath-covariation%22%20in%3Abody) |
| `def:payer-swap` Value of a payer swap | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apayer-swap%22%20in%3Abody) |
| `def:poisson-process` Poisson process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apoisson-process%22%20in%3Abody) |
| `def:poisson-random-measure` Poisson random measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apoisson-random-measure%22%20in%3Abody) |
| `def:portfolio-variance` Portfolio variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aportfolio-variance%22%20in%3Abody) |
| `def:quantile` Quantile function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aquantile%22%20in%3Abody) |
| `def:quanto-forward` The quanto forward | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aquanto-forward%22%20in%3Abody) |
| `def:random-sign` The law of a fair sign | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arandom-sign%22%20in%3Abody) |
| `def:rating-buckets` Rating bucket of a latent return | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arating-buckets%22%20in%3Abody) |
| `def:raw-svi` Raw SVI total variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Araw-svi%22%20in%3Abody) |
| `def:reflected-walk` The reflected walk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Areflected-walk%22%20in%3Abody) |
| `def:risk-contribution` Risk contribution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-contribution%22%20in%3Abody) |
| `def:risk-neutral-transversality` Risk-neutral conditional transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-neutral-transversality%22%20in%3Abody) |
| `def:risk-representing-densities` The stress densities a risk measure admits | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-representing-densities%22%20in%3Abody) |
| `def:robust-binomial-model` The robust binomial model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arobust-binomial-model%22%20in%3Abody) |
| `def:robust-snell-envelope` Snell envelope for a family of laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arobust-snell-envelope%22%20in%3Abody) |
| `def:sabr-backbone` The SABR backbone | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asabr-backbone%22%20in%3Abody) |
| `def:sabr-implied-vol` The SABR implied volatility formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asabr-implied-vol%22%20in%3Abody) |
| `def:saccr-effective-notional` SA-CCR effective notional of an interest-rate hedging set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asaccr-effective-notional%22%20in%3Abody) |
| `def:semistatic-strategy` Two-date semistatic trading | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asemistatic-strategy%22%20in%3Abody) |
| `def:sharpe-ratio` Sharpe ratio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asharpe-ratio%22%20in%3Abody) |
| `def:signed-graph-balance` Balanced signed graph | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asigned-graph-balance%22%20in%3Abody) |
| `def:simple-forward-rate` Simple forward rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asimple-forward-rate%22%20in%3Abody) |
| `def:single-index-covariance` Covariance of the single-index model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asingle-index-covariance%22%20in%3Abody) |
| `def:snell-envelope` Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asnell-envelope%22%20in%3Abody) |
| `def:split-loss` The excess loss of a claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asplit-loss%22%20in%3Abody) |
| `def:stableswap-invariant` The StableSwap invariant | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astableswap-invariant%22%20in%3Abody) |
| `def:standard-deviation-principle` The standard-deviation premium principle | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astandard-deviation-principle%22%20in%3Abody) |
| `def:standard-normal-cdf` Standard normal distribution function Φ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astandard-normal-cdf%22%20in%3Abody) |
| `def:state-price-pricing` Pricing by state prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astate-price-pricing%22%20in%3Abody) |
| `def:stopping-rule` Bounded stopping rule | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astopping-rule%22%20in%3Abody) |
| `def:student-t` The Student-t law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astudent-t%22%20in%3Abody) |
| `def:super-replication` Super-replication on finitely many states | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asuper-replication%22%20in%3Abody) |
| `def:survival-function` Survival function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asurvival-function%22%20in%3Abody) |
| `def:survival-probability` Survival probability of a life aged x | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asurvival-probability%22%20in%3Abody) |
| `def:systemic-risk-set` Systemic risk as a set of capital vectors | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asystemic-risk-set%22%20in%3Abody) |
| `def:tail-dependence` Tail dependence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Atail-dependence%22%20in%3Abody) |
| `def:treynor-ratio` Treynor ratio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Atreynor-ratio%22%20in%3Abody) |
| `def:upper-semianalytic` Upper semianalytic functions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aupper-semianalytic%22%20in%3Abody) |
| `def:utility-conjugate` Inada utility functions, their conjugates and asymptotic elasticity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Autility-conjugate%22%20in%3Abody) |
| `def:v3-position-value` Value of a concentrated-liquidity position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Av3-position-value%22%20in%3Abody) |
| `def:vasicek-bond-coefficient` The Vasicek bond coefficient | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Avasicek-bond-coefficient%22%20in%3Abody) |
| `def:viscosity-solution` Viscosity solutions of second-order equations | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aviscosity-solution%22%20in%3Abody) |
| `def:weak-forward-flow` Weak solution of the forward equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aweak-forward-flow%22%20in%3Abody) |
| `thm:affine-bond-pde` Affine bond prices solve the term-structure equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-bond-pde%22%20in%3Abody) |
| `thm:alexandrov` Alexandrov's theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aalexandrov%22%20in%3Abody) |
| `thm:bernoulli-mixture` Joint default in a Bernoulli mixture | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abernoulli-mixture%22%20in%3Abody) |
| `thm:bipolar-l0` The bipolar theorem for nonnegative random variables | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abipolar-l0%22%20in%3Abody) |
| `thm:bounded-smoothing-has-density` A finite measure with bounded smoothings has a square integrable density | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abounded-smoothing-has-density%22%20in%3Abody) |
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
| `thm:exponential-ruin-bound` The exponential bound on ruin | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-ruin-bound%22%20in%3Abody) |
| `thm:feynman-kac-heat-eq` Feynman–Kac formula for the heat equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afeynman-kac-heat-eq%22%20in%3Abody) |
| `thm:hoeffding-covariance` Hoeffding's covariance identity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahoeffding-covariance%22%20in%3Abody) |
| `thm:isometry-extension` An isometry on a dense subspace extends to the closure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aisometry-extension%22%20in%3Abody) |
| `thm:kelly-criterion` The Kelly fraction is a critical point of the growth rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-criterion%22%20in%3Abody) |
| `thm:key-renewal-density` The key renewal theorem for a law with a density | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-renewal-density%22%20in%3Abody) |
| `thm:kkt-sufficiency` Karush–Kuhn–Tucker sufficiency for convex quadratic programs | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akkt-sufficiency%22%20in%3Abody) |
| `thm:lindeberg-clt` Lindeberg's central limit theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alindeberg-clt%22%20in%3Abody) |
| `thm:martingale-transform` Martingale transform | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-transform%22%20in%3Abody) |
| `thm:monte-carlo-consistency` Consistency of the Monte Carlo sample mean | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amonte-carlo-consistency%22%20in%3Abody) |
| `thm:moving-frame-finite-variation` A moving frame removes a path of finite variation, jumps included | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amoving-frame-finite-variation%22%20in%3Abody) |
| `thm:nondominated-linfty-duality` The duality l(L^∞) = E' and atomic laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anondominated-linfty-duality%22%20in%3Abody) |
| `thm:optional-section-raw-filtration` Optional section without the usual conditions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptional-section-raw-filtration%22%20in%3Abody) |
| `thm:osgood-lemma` Osgood's lemma | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aosgood-lemma%22%20in%3Abody) |
| `thm:predictable-section` The predictable section theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apredictable-section%22%20in%3Abody) |
| `thm:product-path-conditioning` Conditional expectation on an independent product path | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aproduct-path-conditioning%22%20in%3Abody) |
| `thm:propagator-no-arbitrage` Transient-impact propagator: no price manipulation iff positive semidefinite | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apropagator-no-arbitrage%22%20in%3Abody) |
| `thm:separated-potentials-closed` Sums of separated potentials are closed under almost everywhere limits | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aseparated-potentials-closed%22%20in%3Abody) |
| `thm:stiemke` Stiemke's lemma | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astiemke%22%20in%3Abody) |
| `thm:universally-measurable-section` Jankov–von Neumann: a universally measurable section | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniversally-measurable-section%22%20in%3Abody) |
| `thm:utility-state-price-density` Marginal utility is a state-price density | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Autility-state-price-density%22%20in%3Abody) |
| `thm:zakai-smoothing-estimate` The smoothing estimate for the Zakai equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Azakai-smoothing-estimate%22%20in%3Abody) |
| `def:all-martingale-laws` The family of all martingale laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aall-martingale-laws%22%20in%3Abody) |
| `def:american-price` The American price of an exercise right | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-price%22%20in%3Abody) |
| `def:american-put-value` The American put value as a supremum over stopping rules | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-put-value%22%20in%3Abody) |
| `def:brownian-family` Independent Brownian family on a filtration | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-family%22%20in%3Abody) |
| `def:bs-call-price` Canonical Black–Scholes call price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abs-call-price%22%20in%3Abody) |
| `def:calibrated-martingale-measures` Calibration to a terminal price law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acalibrated-martingale-measures%22%20in%3Abody) |
| `def:coherent-risk-measure` Coherent risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acoherent-risk-measure%22%20in%3Abody) |
| `def:compensator` Predictable compensator | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acompensator%22%20in%3Abody) |
| `def:covariance-rate` The covariance rate of the prices of a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acovariance-rate%22%20in%3Abody) |
| `def:density-process` The density process of a change of measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adensity-process%22%20in%3Abody) |
| `def:emery-topology` Convergence in the semimartingale topology | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aemery-topology%22%20in%3Abody) |
| `def:filtered-brownian-motion` Brownian motion of a filtration (BrownianMotion, upstream) | ✅ upstream | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afiltered-brownian-motion%22%20in%3Abody) |
| `def:finite-gain-pricing` Pricing probabilities for a finite gains subspace | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afinite-gain-pricing%22%20in%3Abody) |
| `def:heston-transform` The explicit Heston transform | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aheston-transform%22%20in%3Abody) |
| `def:local-time` Local time of a continuous semimartingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alocal-time%22%20in%3Abody) |
| `def:matrix-bracket` Local martingales with brackets of the rate $\sigma\sigma^\top$ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amatrix-bracket%22%20in%3Abody) |
| `def:merton-default-probability` Merton's default probability | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amerton-default-probability%22%20in%3Abody) |
| `def:noncentral-chi-squared` The noncentral chi-squared law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anoncentral-chi-squared%22%20in%3Abody) |
| `def:pricing-functional` The pricing functional | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apricing-functional%22%20in%3Abody) |
| `def:pricing-measure` Pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apricing-measure%22%20in%3Abody) |
| `def:proportional-cost-market` Markets with proportional transaction costs and consistent price systems | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aproportional-cost-market%22%20in%3Abody) |
| `def:quadratic-covariation` Quadratic covariation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aquadratic-covariation%22%20in%3Abody) |
| `def:real-erf` The error function erf, erfc and erfinv | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Areal-erf%22%20in%3Abody) |
| `def:revealed` The market of a value revealed at a random time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arevealed%22%20in%3Abody) |
| `def:sigma-martingale` σ-martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asigma-martingale%22%20in%3Abody) |
| `def:svi-durrleman-function` Durrleman's function of an SVI slice | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asvi-durrleman-function%22%20in%3Abody) |
| `def:value-at-risk` Value-at-risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Avalue-at-risk%22%20in%3Abody) |
| `def:wiener-integral` Wiener integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Awiener-integral%22%20in%3Abody) |
| `thm:abstract-utility-duality` Utility duality between two polar sets of random variables | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aabstract-utility-duality%22%20in%3Abody) |
| `thm:american-put-near-expiry` Near-expiry behaviour of the exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-near-expiry%22%20in%3Abody) |
| `thm:analytic-selection` Jankov–von Neumann: selection from an analytic set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aanalytic-selection%22%20in%3Abody) |
| `thm:bermudan-callable-snell` Callable bonds and Bermudan swaptions by Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abermudan-callable-snell%22%20in%3Abody) |
| `thm:binomial-barrier-reflection` Binomial barrier prices via reflection | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-barrier-reflection%22%20in%3Abody) |
| `thm:binomial-girsanov` Girsanov on the binomial tree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-girsanov%22%20in%3Abody) |
| `thm:binomial-law-in-robust-model` The classical binomial law is a law of the robust model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-law-in-robust-model%22%20in%3Abody) |
| `thm:binomial-representation` Martingale representation in the binomial model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-representation%22%20in%3Abody) |
| `thm:black-litterman-scalar-mixed-estimation` Gaussian conditioning and mixed estimation for a single view | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-litterman-scalar-mixed-estimation%22%20in%3Abody) |
| `thm:black-swaption` Black's swaption formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-swaption%22%20in%3Abody) |
| `thm:bond-immunization` Duration and immunization | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abond-immunization%22%20in%3Abody) |
| `thm:breeden-litzenberger` Breeden–Litzenberger formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abreeden-litzenberger%22%20in%3Abody) |
| `thm:brownian-characterisation` The textbook definition of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-characterisation%22%20in%3Abody) |
| `thm:brownian-nowhere-differentiable` Brownian paths are nowhere differentiable | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-nowhere-differentiable%22%20in%3Abody) |
| `thm:brownian-simple-markov` Brownian motion restarts at a fixed time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-simple-markov%22%20in%3Abody) |
| `thm:bs-pde` The Black–Scholes formula solves the Black–Scholes equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-pde%22%20in%3Abody) |
| `thm:buhlmann-credibility` Bühlmann credibility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abuhlmann-credibility%22%20in%3Abody) |
| `thm:capm-equilibrium` CAPM from market clearing | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acapm-equilibrium%22%20in%3Abody) |
| `thm:capm-from-sharpe-stationarity` CAPM from stationary squared Sharpe in a two-asset market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acapm-from-sharpe-stationarity%22%20in%3Abody) |
| `thm:cds-par-spread` CDS value and par spread | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acds-par-spread%22%20in%3Abody) |
| `thm:cir-bond-pde` The CIR bond price solves the CIR term-structure equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acir-bond-pde%22%20in%3Abody) |
| `thm:clayton-is-copula` The Clayton function is a copula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aclayton-is-copula%22%20in%3Abody) |
| `thm:cml-risk-free-mix` A unique risky and risk-free blend at each Capital Market Line volatility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acml-risk-free-mix%22%20in%3Abody) |
| `thm:coin-flip-markov` The coin-flip law is a Markov chain's path law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acoin-flip-markov%22%20in%3Abody) |
| `thm:compensated-claims-martingale` Compensated claims martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompensated-claims-martingale%22%20in%3Abody) |
| `thm:compensated-poisson-integral` Compensated-Poisson integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompensated-poisson-integral%22%20in%3Abody) |
| `thm:complete-market-scheduled-exercise-hedge` Hedging scheduled exercise in a complete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomplete-market-scheduled-exercise-hedge%22%20in%3Abody) |
| `thm:complete-mix-convex-order-minimum` A complete mix is the convex-order minimum of the sum | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomplete-mix-convex-order-minimum%22%20in%3Abody) |
| `thm:continuity-from-above-fails` On an atomless space the essential supremum is not continuous from above | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuity-from-above-fails%22%20in%3Abody) |
| `thm:continuous-ftap` An equivalent martingale measure excludes simple arbitrage in continuous time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-ftap%22%20in%3Abody) |
| `thm:convex-risk-representation` Representation of convex risk measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-risk-representation%22%20in%3Abody) |
| `thm:cox-default-construction` Default times with a random intensity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acox-default-construction%22%20in%3Abody) |
| `thm:cramer-lundberg-claims` Cramér–Lundberg claims | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acramer-lundberg-claims%22%20in%3Abody) |
| `thm:creditmetrics-joint-default` Joint default in the threshold model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acreditmetrics-joint-default%22%20in%3Abody) |
| `thm:crr-bs-call-rate` An explicit inverse-step error bound for the CRR European call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-bs-call-rate%22%20in%3Abody) |
| `thm:crr-bs-convergence` Cox–Ross–Rubinstein convergence to Black–Scholes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-bs-convergence%22%20in%3Abody) |
| `thm:csiszar-inequality` Csiszár's inequality for the law of least entropy | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acsiszar-inequality%22%20in%3Abody) |
| `thm:dcf-constant-cost-counterexample` Risk-neutral transversality in the constant-cost example | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-constant-cost-counterexample%22%20in%3Abody) |
| `thm:dcf-exit-transversality` Risk-neutral transversality without subjective transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-exit-transversality%22%20in%3Abody) |
| `thm:dcf-finite-continuation` Conditional DCF through a finite cutoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-finite-continuation%22%20in%3Abody) |
| `thm:dcf-gains-emm` Discounted gains and the one-period pricing equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-gains-emm%22%20in%3Abody) |
| `thm:dcf-recombining-cash-flow` Martingale cash flows on a recombining trinomial tree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-recombining-cash-flow%22%20in%3Abody) |
| `thm:defaultable-claim-value` A claim subject to default is discounted at the short rate plus the intensity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adefaultable-claim-value%22%20in%3Abody) |
| `thm:dividend-boundary-waiting` Waiting on the free boundary of the dividend problem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-boundary-waiting%22%20in%3Abody) |
| `thm:dividend-value-poisson` The dividend problem along a Poisson process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-value-poisson%22%20in%3Abody) |
| `thm:dmw-multi-asset` Dalang–Morton–Willinger for several assets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Admw-multi-asset%22%20in%3Abody) |
| `thm:donsker-invariance` Donsker's invariance principle | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adonsker-invariance%22%20in%3Abody) |
| `thm:dynkin-game-saddle` A stopping game in discrete time has a saddle point | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynkin-game-saddle%22%20in%3Abody) |
| `thm:entropic-risk-certainty-equivalent` Entropic risk is the certainty equivalent of exponential utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropic-risk-certainty-equivalent%22%20in%3Abody) |
| `thm:equicorrelation-psd` Admissible equicorrelation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aequicorrelation-psd%22%20in%3Abody) |
| `thm:exp-moment-agree` When the two exponential-moment indices agree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexp-moment-agree%22%20in%3Abody) |
| `thm:expected-utility-axioms` Expected utility satisfies independence and continuity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-utility-axioms%22%20in%3Abody) |
| `thm:expected-utility-integral` Expected utility is the integral against the lottery | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-utility-integral%22%20in%3Abody) |
| `thm:extreme-local-martingale` Extremality and density of trading gains | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aextreme-local-martingale%22%20in%3Abody) |
| `thm:finite-variation-local-martingale` A continuous local martingale of finite variation vanishes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-variation-local-martingale%22%20in%3Abody) |
| `thm:first-ftap` First fundamental theorem on a finite space (Harrison–Pliska) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afirst-ftap%22%20in%3Abody) |
| `thm:first-to-default-spread` First to default: the hazard curves of independent names add | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afirst-to-default-spread%22%20in%3Abody) |
| `thm:forward-measure` Forward measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aforward-measure%22%20in%3Abody) |
| `thm:frechet-hoeffding` Fréchet–Hoeffding bounds | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afrechet-hoeffding%22%20in%3Abody) |
| `thm:futures-basis-convergence` Contango, backwardation and basis convergence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afutures-basis-convergence%22%20in%3Abody) |
| `thm:gaussian-quantile` Gaussian quantile function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-quantile%22%20in%3Abody) |
| `thm:gpd-domain-of-attraction` Maxima of generalized Pareto losses | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agpd-domain-of-attraction%22%20in%3Abody) |
| `thm:hansen-jagannathan-bound` The Hansen–Jagannathan bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahansen-jagannathan-bound%22%20in%3Abody) |
| `thm:implied-vol-existence` Implied volatility for every arbitrage-free price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-existence%22%20in%3Abody) |
| `thm:intensity-default-model` Intensity model of default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintensity-default-model%22%20in%3Abody) |
| `thm:ishii-lemma` Ishii's lemma | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aishii-lemma%22%20in%3Abody) |
| `thm:jump-diffusion-law` Compound-Poisson and jump-diffusion law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-law%22%20in%3Abody) |
| `thm:jump-integral-local-martingale` The integral against a local martingale with jumps is a local martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-integral-local-martingale%22%20in%3Abody) |
| `thm:kelly-even-money-sigmoid-pricing` The sigmoid Kelly stake makes the even-money bet fair | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-even-money-sigmoid-pricing%22%20in%3Abody) |
| `thm:kelly-fixed-fraction-horizon` The Kelly fraction maximizes log growth across iid repetitions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-fixed-fraction-horizon%22%20in%3Abody) |
| `thm:key-rate-duration` Key-rate durations | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-rate-duration%22%20in%3Abody) |
| `thm:kreps-yan` The Kreps–Yan theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akreps-yan%22%20in%3Abody) |
| `thm:lambda-var-inf-convolution` Sharing a loss between two Lambda values at risk need not give a third | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alambda-var-inf-convolution%22%20in%3Abody) |
| `thm:large-pool-loss` Large homogeneous pool loss law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-pool-loss%22%20in%3Abody) |
| `thm:law-invariant-gaussian-portfolio` Gaussian losses: a law-invariant, cash-additive, homogeneous risk measure is mean plus deviation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-invariant-gaussian-portfolio%22%20in%3Abody) |
| `thm:law-invariant-hedge-ratio` One hedge ratio for every law-invariant risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-invariant-hedge-ratio%22%20in%3Abody) |
| `thm:lending-rate-continuous-bound` Interest accrual in a lending pool | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alending-rate-continuous-bound%22%20in%3Abody) |
| `thm:level-annuity-value` A level annuity priced as a contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alevel-annuity-value%22%20in%3Abody) |
| `thm:levy-characterization` Lévy's characterization of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alevy-characterization%22%20in%3Abody) |
| `thm:life-insurance-epv` Whole-life insurance and the life annuity-due: A = 1 − d ä | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alife-insurance-epv%22%20in%3Abody) |
| `thm:local-martingale-integrator` Local martingales with jumps are integrators | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alocal-martingale-integrator%22%20in%3Abody) |
| `thm:longstaff-schwartz-population` Population Longstaff-Schwartz convergence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alongstaff-schwartz-population%22%20in%3Abody) |
| `thm:mack-chain-ladder` Mack's model: the chain-ladder predictions are a martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amack-chain-ladder%22%20in%3Abody) |
| `thm:marchenko-pastur-mean` The mean of the Marchenko–Pastur law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarchenko-pastur-mean%22%20in%3Abody) |
| `thm:markov-path-law` Ionescu–Tulcea theorem: the law of a Markov chain | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkov-path-law%22%20in%3Abody) |
| `thm:markowitz-kkt-necessity` Markowitz first-order conditions are necessary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkowitz-kkt-necessity%22%20in%3Abody) |
| `thm:markowitz-lagrangian` Markowitz mean–variance optimality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkowitz-lagrangian%22%20in%3Abody) |
| `thm:marshall-olkin` Marshall–Olkin first-to-default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarshall-olkin%22%20in%3Abody) |
| `thm:martingale-convergence` Convergence of L²-bounded martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-convergence%22%20in%3Abody) |
| `thm:mean-deviation-kkt-optimality` A mean–variance KKT point minimizes the matching mean plus deviation risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amean-deviation-kkt-optimality%22%20in%3Abody) |
| `thm:merton-portfolio-fraction` The Merton fraction | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-portfolio-fraction%22%20in%3Abody) |
| `thm:merton-risk-neutral-drift` Risk-neutral drift of a jump-diffusion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-risk-neutral-drift%22%20in%3Abody) |
| `thm:merton-series` Merton's series for a call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-series%22%20in%3Abody) |
| `thm:one-period-marginal-utility-pricing` Marginal utility at the optimal wealth is a pricing density | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-period-marginal-utility-pricing%22%20in%3Abody) |
| `thm:one-period-utility-maximisation` An optimal portfolio exists exactly when there is no arbitrage | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-period-utility-maximisation%22%20in%3Abody) |
| `thm:panjer-recursion` Panjer recursion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apanjer-recursion%22%20in%3Abody) |
| `thm:pathwise-ito-formula` Föllmer's Itô formula for one path | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apathwise-ito-formula%22%20in%3Abody) |
| `thm:payer-swap-value` A payer swap priced as a contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apayer-swap-value%22%20in%3Abody) |
| `thm:poisson-interarrival-iid` Poisson interarrivals are iid exponential | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-interarrival-iid%22%20in%3Abody) |
| `thm:poisson-process-wald` Wald's identity along a Poisson process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-process-wald%22%20in%3Abody) |
| `thm:poisson-random-measure-counts` The jumps with marks in disjoint sets are independent Poisson processes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-random-measure-counts%22%20in%3Abody) |
| `thm:poisson-random-measure-exists` Poisson random measures exist | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-random-measure-exists%22%20in%3Abody) |
| `thm:premium-is-price` The life annuity-due is a contract value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apremium-is-price%22%20in%3Abody) |
| `thm:purged-cv-independence` Purged cross-validation: σ-algebra independence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apurged-cv-independence%22%20in%3Abody) |
| `thm:put-call-parity` Put-call parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aput-call-parity%22%20in%3Abody) |
| `thm:quantile-convergence-in-distribution` Quantiles under convergence in distribution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-convergence-in-distribution%22%20in%3Abody) |
| `thm:quantile-transform` Quantile transform and probability integral transform | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-transform%22%20in%3Abody) |
| `thm:quanto-call` The quanto call is Black on the quanto forward | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquanto-call%22%20in%3Abody) |
| `thm:reflection-principle` Reflection principle for Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflection-principle%22%20in%3Abody) |
| `thm:risk-parity-foc` The log-barrier first-order condition gives risk parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-parity-foc%22%20in%3Abody) |
| `thm:risk-parity-n-asset` N-asset risk parity exists and is unique | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-parity-n-asset%22%20in%3Abody) |
| `thm:robust-binomial-duality` Quasi-sure duality for the robust multi-period binomial model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-binomial-duality%22%20in%3Abody) |
| `thm:robust-snell-one-law-discrete` One law and discrete time: the library's Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-snell-one-law-discrete%22%20in%3Abody) |
| `thm:sabr-atm-price` SABR call prices near the money | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-atm-price%22%20in%3Abody) |
| `thm:saccr-effective-notional-variance` The effective notional is a standard deviation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asaccr-effective-notional-variance%22%20in%3Abody) |
| `thm:sdf-capm-hansen-jagannathan` CAPM from a discount factor affine in the market return | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asdf-capm-hansen-jagannathan%22%20in%3Abody) |
| `thm:second-order-immunization` Second-order immunization | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-order-immunization%22%20in%3Abody) |
| `thm:shadow-price-finite` Shadow prices exist on a finite probability space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashadow-price-finite%22%20in%3Abody) |
| `thm:signed-graph-conditioning-balance` Equal conditioning of a signed network does not force balance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asigned-graph-conditioning-balance%22%20in%3Abody) |
| `thm:single-index-network-balanced` The correlation network of a one-factor market is balanced | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asingle-index-network-balanced%22%20in%3Abody) |
| `thm:single-index-variance-by-beta` Single-index variance decomposition by portfolio beta | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asingle-index-variance-by-beta%22%20in%3Abody) |
| `thm:snell-doob-decomposition` Doob decomposition of the Snell envelope | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asnell-doob-decomposition%22%20in%3Abody) |
| `thm:snell-envelope` Snell's theorem: the envelope is the value of optimal stopping | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asnell-envelope%22%20in%3Abody) |
| `thm:split-loss-correlation` The primary loss of one claim and the excess loss of another | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asplit-loss-correlation%22%20in%3Abody) |
| `thm:ssvi-slice-is-raw-svi` An SSVI slice is a raw SVI slice | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Assvi-slice-is-raw-svi%22%20in%3Abody) |
| `thm:stableswap-invariant` StableSwap between constant product and constant sum | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astableswap-invariant%22%20in%3Abody) |
| `thm:static-parity` Static parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astatic-parity%22%20in%3Abody) |
| `thm:stochastic-fubini-integrator` Stochastic Fubini for a general integrator | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini-integrator%22%20in%3Abody) |
| `thm:strassen-martingale-kernel` Strassen's theorem: convex order is a martingale kernel | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astrassen-martingale-kernel%22%20in%3Abody) |
| `thm:superhedging-price-lower-bound` The superhedging price dominates every martingale price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-price-lower-bound%22%20in%3Abody) |
| `thm:survival-model` Survival model and life tables | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asurvival-model%22%20in%3Abody) |
| `thm:svi-positive-variance` Positivity of the raw SVI total variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-positive-variance%22%20in%3Abody) |
| `thm:systemic-var-es-level-sets` The sets of systemic value at risk and expected shortfall have no convex level sets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asystemic-var-es-level-sets%22%20in%3Abody) |
| `thm:thiele-reserve` Thiele's differential equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Athiele-reserve%22%20in%3Abody) |
| `thm:tranche-leg-price` A CDO tranche leg is a contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atranche-leg-price%22%20in%3Abody) |
| `thm:treynor-sharpe` Treynor and Sharpe ratios | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atreynor-sharpe%22%20in%3Abody) |
| `thm:two-asset-risk-parity` Risk parity for two assets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atwo-asset-risk-parity%22%20in%3Abody) |
| `thm:two-fund` The two-fund theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atwo-fund%22%20in%3Abody) |
| `thm:uncorrelated-not-independent` Uncorrelated normal variables may be dependent | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auncorrelated-not-independent%22%20in%3Abody) |
| `thm:uncorrelated-portfolio-diversification` Diversification of uncorrelated returns | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auncorrelated-portfolio-diversification%22%20in%3Abody) |
| `thm:unilateral-cva` Credit valuation adjustment | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aunilateral-cva%22%20in%3Abody) |
| `thm:uniswap-v3-covered-call` A concentrated-liquidity position is dominated by a covered call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniswap-v3-covered-call%22%20in%3Abody) |
| `thm:variance-optimal-hedging` Variance-optimal hedging in a finite-state market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-optimal-hedging%22%20in%3Abody) |
| `thm:variance-var-risk-parity` Variance risk parity and centered component value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-var-risk-parity%22%20in%3Abody) |
| `thm:vasicek-bond-pde` The Vasicek bond price solves the term-structure equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-bond-pde%22%20in%3Abody) |
| `thm:willow-tree-brownian-covariance` The willow tree reproduces Brownian covariance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awillow-tree-brownian-covariance%22%20in%3Abody) |
| `def:dcf-fundamental-deflated-value` Fundamental deflated cashflow value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adcf-fundamental-deflated-value%22%20in%3Abody) |
| `def:ex-dividend-price` Ex-dividend price of a dated claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aex-dividend-price%22%20in%3Abody) |
| `def:expected-shortfall` Expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aexpected-shortfall%22%20in%3Abody) |
| `def:full-horizon-ito-integral` Itô integral on the half-line | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afull-horizon-ito-integral%22%20in%3Abody) |
| `def:gaussian-factor-copula` One-factor Gaussian copula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-factor-copula%22%20in%3Abody) |
| `def:hedged-entropic-risk` Entropic risk after trading | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahedged-entropic-risk%22%20in%3Abody) |
| `def:jump-diffusion-drivers` The drivers of a jump-diffusion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ajump-diffusion-drivers%22%20in%3Abody) |
| `def:market-upper-price` The upper market price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amarket-upper-price%22%20in%3Abody) |
| `def:simple-ito-integral` Itô integral of a simple process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asimple-ito-integral%22%20in%3Abody) |
| `def:stochastic-exponential` Stochastic exponential of a process with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astochastic-exponential%22%20in%3Abody) |
| `def:stock-price-model` Stock-price model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astock-price-model%22%20in%3Abody) |
| `thm:aave-health-factor-bound` Aave multi-asset health factor: a liquidation bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaave-health-factor-bound%22%20in%3Abody) |
| `thm:aave-liquidation-kmv` Liquidation of a lending position is Merton default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaave-liquidation-kmv%22%20in%3Abody) |
| `thm:almgren-chriss-continuous` The Almgren–Chriss schedule is the mean–variance optimal liquidation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aalmgren-chriss-continuous%22%20in%3Abody) |
| `thm:apt-pricing` APT exact-factor pricing | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aapt-pricing%22%20in%3Abody) |
| `thm:asian-price-bounds` Arithmetic average-strike call under Black–Scholes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-price-bounds%22%20in%3Abody) |
| `thm:attainable-claim` Attainability of a claim in a finite-state market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aattainable-claim%22%20in%3Abody) |
| `thm:bachelier-call` Bachelier call price formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abachelier-call%22%20in%3Abody) |
| `thm:balancer-invariant` Balancer constant-mean AMM | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abalancer-invariant%22%20in%3Abody) |
| `thm:bermudan-approximation` Bermudan approximation of the American put value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abermudan-approximation%22%20in%3Abody) |
| `thm:binomial-american-market` The binomial American price is the market's American price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-american-market%22%20in%3Abody) |
| `thm:binomial-knock-in-market` The binomial market prices the knock-in by reflection | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-knock-in-market%22%20in%3Abody) |
| `thm:black76-caplet` Black's caplet formula, given a lognormal forward rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack76-caplet%22%20in%3Abody) |
| `thm:bounded-law-complete-mixability` Complete mixability of bounded absolutely continuous laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abounded-law-complete-mixability%22%20in%3Abody) |
| `thm:bounded-semistatic-ftap` Bounded Fatou FTAP with a quoted terminal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abounded-semistatic-ftap%22%20in%3Abody) |
| `thm:brownian-doob-maximal` Doob's maximal inequality for Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-doob-maximal%22%20in%3Abody) |
| `thm:bs-greeks` The Black–Scholes Greeks | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-greeks%22%20in%3Abody) |
| `thm:burkholder-stochastic-integral` Burkholder's weak-type inequality for stochastic integrals | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aburkholder-stochastic-integral%22%20in%3Abody) |
| `thm:carr-lee-moment` Lee's moment formula for implied variance at large strikes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acarr-lee-moment%22%20in%3Abody) |
| `thm:cms-convexity-adjustment` CMS convexity adjustment in the linear terminal swap-rate model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acms-convexity-adjustment%22%20in%3Abody) |
| `thm:coherent-risk-representation` Robust representation of coherent risk measures on a finite space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acoherent-risk-representation%22%20in%3Abody) |
| `thm:conditional-expectation-pricing-measure` Efficient prices are martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconditional-expectation-pricing-measure%22%20in%3Abody) |
| `thm:continuous-martingale-bracket` The bracket of a continuous local martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-martingale-bracket%22%20in%3Abody) |
| `thm:continuous-nflvr` First fundamental theorem for continuous paths and admissible limits | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-nflvr%22%20in%3Abody) |
| `thm:convertible-bond-game` A callable convertible bond is a game between holder and issuer | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvertible-bond-game%22%20in%3Abody) |
| `thm:cramer-ruin-asymptotics` The exact exponential decay of the ruin probability (Cramér) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acramer-ruin-asymptotics%22%20in%3Abody) |
| `thm:credit-portfolio-is-merton` The one-factor credit portfolio is Merton's | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acredit-portfolio-is-merton%22%20in%3Abody) |
| `thm:crr-market-call-limit` The CRR market call price converges to the Black–Scholes price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-market-call-limit%22%20in%3Abody) |
| `thm:crr-path-limit` The path of the binomial tree converges to geometric Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-path-limit%22%20in%3Abody) |
| `thm:cva-is-price` CVA is the price of the default loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acva-is-price%22%20in%3Abody) |
| `thm:dcf-deflated-transversality` Fixed-measure DCF uniqueness under transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-deflated-transversality%22%20in%3Abody) |
| `thm:dcf-ftap` Finite-horizon FTAP for discounted cash flow | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-ftap%22%20in%3Abody) |
| `thm:dcf-ftap-continuation` Discounted cash-flow valuation under a gains martingale measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-ftap-continuation%22%20in%3Abody) |
| `thm:dcf-ftap-integrable` Finite-horizon DCF under integrable cash flows | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-ftap-integrable%22%20in%3Abody) |
| `thm:dcf-risk-free-debt-interest` Interest on default-free refinanced debt | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-risk-free-debt-interest%22%20in%3Abody) |
| `thm:dcf-transversality-uniform-integrability` Uniform integrability and subjective conditional transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-transversality-uniform-integrability%22%20in%3Abody) |
| `thm:dcf-valuation` Finite-horizon discounted cash-flow valuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-valuation%22%20in%3Abody) |
| `thm:delbaen-representation` Delbaen's representation of coherent risk measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelbaen-representation%22%20in%3Abody) |
| `thm:discrete-optional-decomposition` Optional decomposition in discrete time on any probability space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-optional-decomposition%22%20in%3Abody) |
| `thm:discrete-superhedging-duality` Superhedging duality in discrete time on any probability space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-superhedging-duality%22%20in%3Abody) |
| `thm:dmw-ftap` Dalang–Morton–Willinger FTAP on a market trading grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Admw-ftap%22%20in%3Abody) |
| `thm:entropic-gibbs-gap` Relative entropy gap in the Gibbs bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropic-gibbs-gap%22%20in%3Abody) |
| `thm:entropy-projection` Existence and uniqueness of the law of least entropy | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropy-projection%22%20in%3Abody) |
| `thm:esscher-emm-levy` The Esscher measure of a jump-diffusion process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aesscher-emm-levy%22%20in%3Abody) |
| `thm:esscher-premium-is-price` The Esscher premium is a price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aesscher-premium-is-price%22%20in%3Abody) |
| `thm:expected-utility-risk-aversion` Arrow–Pratt risk aversion gives the Gaussian CARA risk premium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-utility-risk-aversion%22%20in%3Abody) |
| `thm:finite-chain-visit-convergence` Convergence of finite-chain visit probabilities | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-chain-visit-convergence%22%20in%3Abody) |
| `thm:finite-log-optimal-wealth` A finite gains market admits a unique positive log-optimal wealth | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-log-optimal-wealth%22%20in%3Abody) |
| `thm:finite-quoted-ftap` Finite-state FTAP with static quotes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-quoted-ftap%22%20in%3Abody) |
| `thm:finite-utility-marginal-pricing` Optimal utility in a finite gains market is equivalent to marginal-utility pricing | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-utility-marginal-pricing%22%20in%3Abody) |
| `thm:fourier-call-price` Call price from the transform of the terminal price (Carr–Madan) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afourier-call-price%22%20in%3Abody) |
| `thm:gaussian-portfolio-var` Value-at-risk of a Gaussian portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-portfolio-var%22%20in%3Abody) |
| `thm:gaussian-var-subadditive` When Gaussian value at risk is subadditive | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-var-subadditive%22%20in%3Abody) |
| `thm:general-attainable-claim` Attainability of a claim on a general state space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ageneral-attainable-claim%22%20in%3Abody) |
| `thm:general-semimartingale-integral` The stochastic integral against a semimartingale with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ageneral-semimartingale-integral%22%20in%3Abody) |
| `thm:glivenko-cantelli` Glivenko–Cantelli theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglivenko-cantelli%22%20in%3Abody) |
| `thm:gordon-growth-transversality` Gordon–Shapiro valuation and transversality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agordon-growth-transversality%22%20in%3Abody) |
| `thm:gpd-mean-excess` The mean excess of a generalized Pareto loss is linear | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agpd-mean-excess%22%20in%3Abody) |
| `thm:grid-replication` Replication of terminal claims at the market price on a complete grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agrid-replication%22%20in%3Abody) |
| `thm:heston-pde` The explicit Heston transform solves the pricing equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-pde%22%20in%3Abody) |
| `thm:hjb-viscosity-comparison` Comparison of viscosity solutions of a Hamilton–Jacobi–Bellman equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjb-viscosity-comparison%22%20in%3Abody) |
| `thm:holding-gains-jumps` Gains of predictable holdings when prices jump | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aholding-gains-jumps%22%20in%3Abody) |
| `thm:immunization-market-price` Immunization for market prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimmunization-market-price%22%20in%3Abody) |
| `thm:implied-vol-large-strike` Gulisashvili's formula: implied volatility at large strikes and the tail index | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-large-strike%22%20in%3Abody) |
| `thm:implied-vol-newton` Bracketed iteration with a Newton proposal: enclosure and bisection rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-newton%22%20in%3Abody) |
| `thm:interest-rate-parity` Covered interest-rate parity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainterest-rate-parity%22%20in%3Abody) |
| `thm:jump-compensator` The compensator of a jump integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-compensator%22%20in%3Abody) |
| `thm:jump-diffusion-incompleteness` Incompleteness of jump-diffusion markets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-incompleteness%22%20in%3Abody) |
| `thm:jump-diffusion-price` Jump-diffusion prices under the Esscher pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-price%22%20in%3Abody) |
| `thm:key-rate-grid-interpolation` Interpolation between key-rate tenors | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-rate-grid-interpolation%22%20in%3Abody) |
| `thm:kyle-equilibrium` Kyle single-period equilibrium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-equilibrium%22%20in%3Abody) |
| `thm:lambda-var-constant-level` Lambda value at risk with a constant level is value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alambda-var-constant-level%22%20in%3Abody) |
| `thm:law-iterated-logarithm` Law of the iterated logarithm | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-iterated-logarithm%22%20in%3Abody) |
| `thm:levy-characterization-family` Lévy's characterization for a family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alevy-characterization-family%22%20in%3Abody) |
| `thm:lmm-forward-martingale` LIBOR market model forward martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Almm-forward-martingale%22%20in%3Abody) |
| `thm:local-martingale-iff-zero-drift` A drift plus a local martingale is a local martingale iff the drift vanishes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alocal-martingale-iff-zero-drift%22%20in%3Abody) |
| `thm:log-utility-acceptance` Acceptance sets from expected utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-utility-acceptance%22%20in%3Abody) |
| `thm:lp-position-price` An AMM liquidity position is a contract | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alp-position-price%22%20in%3Abody) |
| `thm:marginal-utility-is-sdf` Marginal utility is the stochastic discount factor of a complete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarginal-utility-is-sdf%22%20in%3Abody) |
| `thm:margrabe` Margrabe's exchange option formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amargrabe%22%20in%3Abody) |
| `thm:market-call-price-normalized` A pricing measure gives a normalised call price function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-call-price-normalized%22%20in%3Abody) |
| `thm:market-call-surface` Breeden–Litzenberger for a market's call prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-call-surface%22%20in%3Abody) |
| `thm:market-carr-madan` Carr–Madan replication in a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-carr-madan%22%20in%3Abody) |
| `thm:market-ftap` Grid FTAP for a finite reference measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-ftap%22%20in%3Abody) |
| `thm:market-hansen-jagannathan` The Hansen–Jagannathan bound for a market with a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-hansen-jagannathan%22%20in%3Abody) |
| `thm:market-price-process` A common continuous version of the deflated contract price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-price-process%22%20in%3Abody) |
| `thm:market-sdf-capm` The security market line for a market with a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-sdf-capm%22%20in%3Abody) |
| `thm:market-static-calibration` Simultaneous calibration of cashflow prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-static-calibration%22%20in%3Abody) |
| `thm:martingale-transport-duality` Duality of martingale optimal transport | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-transport-duality%22%20in%3Abody) |
| `thm:merton-structural-default` Merton's structural model of default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-structural-default%22%20in%3Abody) |
| `thm:model-free-variance` Model-free implied variance as a $1/K^2$ strip of options | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amodel-free-variance%22%20in%3Abody) |
| `thm:monte-carlo-pricing` Monte Carlo pricing of a measurable European payoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amonte-carlo-pricing%22%20in%3Abody) |
| `thm:numeraire-invariance` Numéraire invariance of the pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anumeraire-invariance%22%20in%3Abody) |
| `thm:one-factor-copula-default` One-factor Gaussian copula default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-factor-copula-default%22%20in%3Abody) |
| `thm:panjer-mean` The mean of Panjer's law is Wald's mean | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apanjer-mean%22%20in%3Abody) |
| `thm:poisson-process-from-waiting-times` Independent exponential waiting times give a Poisson process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-process-from-waiting-times%22%20in%3Abody) |
| `thm:product-rule-jumps` The product rule for processes with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aproduct-rule-jumps%22%20in%3Abody) |
| `thm:quadratic-covariation` Quadratic covariation as the limit of products of increments | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquadratic-covariation%22%20in%3Abody) |
| `thm:quadratic-variation` Quadratic variation of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquadratic-variation%22%20in%3Abody) |
| `thm:raw-filtration-mimicking-martingale` Kellerer's theorem on ℝᵈ for the raw filtration | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Araw-filtration-mimicking-martingale%22%20in%3Abody) |
| `thm:revealed-market` The pricing measures of the revealed market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arevealed-market%22%20in%3Abody) |
| `thm:risk-measure-families` Entropic, distortion and expectile risk measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-measure-families%22%20in%3Abody) |
| `thm:robust-dynamic-programming-step` One step of a dynamic programme over an analytic set of laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-dynamic-programming-step%22%20in%3Abody) |
| `thm:ruin-bound-entropic` Ruin bound at nonpositive entropic risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aruin-bound-entropic%22%20in%3Abody) |
| `thm:ruin-geometric-sum` The largest loss is a geometric sum (Pollaczek–Khinchine) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aruin-geometric-sum%22%20in%3Abody) |
| `thm:second-ftap` Second fundamental theorem on a finite space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-ftap%22%20in%3Abody) |
| `thm:second-ftap-converse` The second fundamental theorem on a general probability space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-ftap-converse%22%20in%3Abody) |
| `thm:semistatic-no-arbitrage` Calibration and the absence of semistatic arbitrage | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemistatic-no-arbitrage%22%20in%3Abody) |
| `thm:sklar` Sklar's theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asklar%22%20in%3Abody) |
| `thm:sklar-general` Sklar's theorem for arbitrary margins | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asklar-general%22%20in%3Abody) |
| `thm:static-replication` Static replication of a piecewise-linear payoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astatic-replication%22%20in%3Abody) |
| `thm:strong-markov` Strong Markov property of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astrong-markov%22%20in%3Abody) |
| `thm:svi-durrleman-call-convexity` Durrleman's condition is the convexity of the call in strike | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-durrleman-call-convexity%22%20in%3Abody) |
| `thm:svi-polynomial-sign-certificate` Polynomial-sign certificate for butterfly-free raw SVI | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-polynomial-sign-certificate%22%20in%3Abody) |
| `thm:tangent-portfolio-efficient` Tangent portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atangent-portfolio-efficient%22%20in%3Abody) |
| `thm:var-dual-bound` The dual bound for value at risk under dependence uncertainty | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avar-dual-bound%22%20in%3Abody) |
| `thm:var-not-subadditive` Value-at-risk is not subadditive | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avar-not-subadditive%22%20in%3Abody) |
| `thm:vasicek-market` The Vasicek bond market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-market%22%20in%3Abody) |
| `thm:vasicek-price-solves-pde` The Vasicek market price solves the Vasicek PDE | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-price-solves-pde%22%20in%3Abody) |
| `thm:vasicek-short-rate-law` The Vasicek short rate is Gaussian | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-short-rate-law%22%20in%3Abody) |
| `thm:von-neumann-morgenstern` von Neumann–Morgenstern representation theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avon-neumann-morgenstern%22%20in%3Abody) |
| `thm:zero-coupon-bond-price` The zero-coupon bond price is a price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Azero-coupon-bond-price%22%20in%3Abody) |
| `def:hjm-model` Heath–Jarrow–Morton model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahjm-model%22%20in%3Abody) |
| `def:ito-integral-clm` Itô integral and Itô isometry | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aito-integral-clm%22%20in%3Abody) |
| `def:net-ex-dividend-value` Ex-dividend mark of a finite netting set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anet-ex-dividend-value%22%20in%3Abody) |
| `def:spx-vix-potentials` Joint SPX/VIX calibration and its Schrödinger potentials | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aspx-vix-potentials%22%20in%3Abody) |
| `def:stochastic-integral-general` The vector stochastic integral of integrands that are not locally bounded | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astochastic-integral-general%22%20in%3Abody) |
| `thm:american-put-optimal-exercise` Optimal exercise of the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-optimal-exercise%22%20in%3Abody) |
| `thm:american-put-premium` American put early-exercise premium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-premium%22%20in%3Abody) |
| `thm:binomial-american-hedge` The binomial exercise value is the least hedging capital | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-american-hedge%22%20in%3Abody) |
| `thm:bounded-semistatic-superhedging` Calibrated valuation and Fatou coverage | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abounded-semistatic-superhedging%22%20in%3Abody) |
| `thm:burkholder-davis-gundy` The Burkholder–Davis–Gundy inequalities for continuous local martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aburkholder-davis-gundy%22%20in%3Abody) |
| `thm:call-time-value-local-time` The time value of a call is half the mean local time at the strike | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acall-time-value-local-time%22%20in%3Abody) |
| `thm:cashflow-deflated-gains` Deflated gains of a dated claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-deflated-gains%22%20in%3Abody) |
| `thm:cashflow-ex-dividend-numeraire` Change of numéraire for an ex-dividend schedule | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-ex-dividend-numeraire%22%20in%3Abody) |
| `thm:cashflow-price-at-decomposition` Conditional price of the whole cashflow claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-price-at-decomposition%22%20in%3Abody) |
| `thm:coherent-risk-contributions` Risk contributions are unique at almost every portfolio | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acoherent-risk-contributions%22%20in%3Abody) |
| `thm:compensated-poisson-stochastic-integral` The compensated-Poisson integral is the stochastic integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompensated-poisson-stochastic-integral%22%20in%3Abody) |
| `thm:continuous-grid-completeness` When a finite grid in a continuous market is complete | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-grid-completeness%22%20in%3Abody) |
| `thm:continuous-price-interval` Open price interval for a nonreplicable bounded claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-price-interval%22%20in%3Abody) |
| `thm:continuous-second-ftap` The second fundamental theorem on a chosen information set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-second-ftap%22%20in%3Abody) |
| `thm:continuous-superhedging` Least cost of a superhedge for a bounded claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-superhedging%22%20in%3Abody) |
| `thm:dcf-fundamental-limit` The conditional cashflow sums converge to fundamental value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-limit%22%20in%3Abody) |
| `thm:dcf-market-price-at` DCF and the conditional market pricing functional | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-market-price-at%22%20in%3Abody) |
| `thm:dcf-miles-ezzell` The Miles–Ezzell WACC adjustment | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-miles-ezzell%22%20in%3Abody) |
| `thm:discrete-exponential-hedge-duality` Exponential hedge duality at an attained discrete optimum | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-exponential-hedge-duality%22%20in%3Abody) |
| `thm:dynamic-superhedging` Dynamic superhedging on a finite state space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-superhedging%22%20in%3Abody) |
| `thm:embedded-ruin-bound` Lundberg's inequality for the embedded walk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aembedded-ruin-bound%22%20in%3Abody) |
| `thm:emery-complete` The integrators are complete in the semimartingale topology | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aemery-complete%22%20in%3Abody) |
| `thm:empirical-cdf-strong-law` Strong law for the empirical distribution function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aempirical-cdf-strong-law%22%20in%3Abody) |
| `thm:entropic-least-penalty` The least penalty of the entropic risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropic-least-penalty%22%20in%3Abody) |
| `thm:entropy-moment-constraints` Least entropy under countably many moment constraints | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropy-moment-constraints%22%20in%3Abody) |
| `thm:es-convex-order` Expected shortfall respects convex order | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aes-convex-order%22%20in%3Abody) |
| `thm:euler-allocation` Euler allocation of Gaussian value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aeuler-allocation%22%20in%3Abody) |
| `thm:expected-shortfall-coherent` Expected shortfall is a law-invariant coherent risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-coherent%22%20in%3Abody) |
| `thm:expected-shortfall-densities` The stress densities of expected shortfall are those bounded by $1/(1-\alpha)$ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-densities%22%20in%3Abody) |
| `thm:expected-shortfall-dual` Dual representation of expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-dual%22%20in%3Abody) |
| `thm:expected-shortfall-mean-equality` Expected shortfall equals the mean only for a constant loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-mean-equality%22%20in%3Abody) |
| `thm:expected-shortfall-not-elicitable` Expected shortfall is not elicitable | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-not-elicitable%22%20in%3Abody) |
| `thm:expectile-mean-shortfall` Upper expectiles lie between the mean and expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpectile-mean-shortfall%22%20in%3Abody) |
| `thm:exponential-indifference-equation` Cash equalizing exponential utility with and without a liability | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-indifference-equation%22%20in%3Abody) |
| `thm:finite-dynamic-log-optimal-ftap` Absence of arbitrage is equivalent to unique finite dynamic log-optimal wealth | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-dynamic-log-optimal-ftap%22%20in%3Abody) |
| `thm:finite-optional-decomposition` Optional decomposition on a finite state space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-optional-decomposition%22%20in%3Abody) |
| `thm:finite-semistatic-entropy-ftap` Finite-state semistatic FTAP with a quoted terminal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-semistatic-entropy-ftap%22%20in%3Abody) |
| `thm:finite-utility-affine-duality` Statewise affine dual bounds attain the finite utility optimum | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-utility-affine-duality%22%20in%3Abody) |
| `thm:first-passage-increment` First-passage increments of Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afirst-passage-increment%22%20in%3Abody) |
| `thm:forward-measure-market` The forward measure prices the market in bond units | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aforward-measure-market%22%20in%3Abody) |
| `thm:gaussian-portfolio-var-gradient` The gradient of Gaussian portfolio value at risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-portfolio-var-gradient%22%20in%3Abody) |
| `thm:gaussian-tail-independence` The Gaussian copula has no tail dependence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-tail-independence%22%20in%3Abody) |
| `thm:glosten-milgrom-quote` Glosten–Milgrom bid and ask quotes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglosten-milgrom-quote%22%20in%3Abody) |
| `thm:hedged-coherent-risk-duality` Coherent risk after hedging is a supremum over pricing scenarios | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahedged-coherent-risk-duality%22%20in%3Abody) |
| `thm:hedged-position-risk` Risk of a hedged position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahedged-position-risk%22%20in%3Abody) |
| `thm:hoeffding-covariance-copula` The covariance as an integral of the copula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahoeffding-covariance-copula%22%20in%3Abody) |
| `thm:hull-white-bond-option` Hull–White bond options and caplets | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahull-white-bond-option%22%20in%3Abody) |
| `thm:impermanent-loss` Impermanent loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimpermanent-loss%22%20in%3Abody) |
| `thm:integrable-superhedging` Finite superhedging cost for claims bounded below | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintegrable-superhedging%22%20in%3Abody) |
| `thm:ito-formula-jumps` Itô's formula for processes with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-jumps%22%20in%3Abody) |
| `thm:ito-integral-martingale` General-integrand Itô process is a martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-integral-martingale%22%20in%3Abody) |
| `thm:joint-cva-grid` Default-loss valuation on exact default dates | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajoint-cva-grid%22%20in%3Abody) |
| `thm:jump-diffusion-fourier-price` The jump-diffusion series and the Fourier price agree | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-fourier-price%22%20in%3Abody) |
| `thm:key-rate-market-price` Key-rate durations for market prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akey-rate-market-price%22%20in%3Abody) |
| `thm:kyle-equilibrium-unique` Uniqueness of the Kyle equilibrium | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-equilibrium-unique%22%20in%3Abody) |
| `thm:kyle-permanent-impact-no-manipulation` Kyle's equilibrium slope, as a constant propagator, admits no price manipulation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-permanent-impact-no-manipulation%22%20in%3Abody) |
| `thm:local-martingale-integral` The stochastic integral against a continuous local martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alocal-martingale-integral%22%20in%3Abody) |
| `thm:log-optimal-numeraire-one-period` A stationary log portfolio is the numéraire portfolio, one period | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-optimal-numeraire-one-period%22%20in%3Abody) |
| `thm:lower-bounded-price-interval` Price intervals for claims bounded below | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alower-bounded-price-interval%22%20in%3Abody) |
| `thm:margrabe-numeraire` Margrabe's formula under the $S^2$-numéraire measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amargrabe-numeraire%22%20in%3Abody) |
| `thm:market-continuous-ftap` Pricing measures for a continuous market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-continuous-ftap%22%20in%3Abody) |
| `thm:market-of-law` Integrable laws on the nonnegative reals with unbounded support are terminal laws | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-of-law%22%20in%3Abody) |
| `thm:market-upper-price-coherent` The upper market price is a coherent risk measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-upper-price-coherent%22%20in%3Abody) |
| `thm:martingale-transport-stability` Stability of martingale optimal transport on the line | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-transport-stability%22%20in%3Abody) |
| `thm:no-arbitrage-jumps` A local pricing law excludes arbitrage when prices jump | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ano-arbitrage-jumps%22%20in%3Abody) |
| `thm:one-date-market` The one-date market and its pricing measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-date-market%22%20in%3Abody) |
| `thm:one-law-replication` Testing exact admissible replication at a single price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aone-law-replication%22%20in%3Abody) |
| `thm:perron-frobenius-markov` Ergodicity of a finite irreducible Markov chain | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aperron-frobenius-markov%22%20in%3Abody) |
| `thm:poisson-ruin` Lundberg's inequality from Poisson arrivals | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apoisson-ruin%22%20in%3Abody) |
| `thm:potentials-optimal-exponential-hedge` Schrödinger potentials are the optimal portfolio for exponential utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apotentials-optimal-exponential-hedge%22%20in%3Abody) |
| `thm:quantile-elicitability` Elicitability of the quantile | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-elicitability%22%20in%3Abody) |
| `thm:robust-snell-aggregation` Aggregation of Snell envelopes over a nondominated family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-snell-aggregation%22%20in%3Abody) |
| `thm:rockafellar-uryasev` Rockafellar–Uryasev formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arockafellar-uryasev%22%20in%3Abody) |
| `thm:schwartz-commodity-futures` Schwartz commodity futures price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aschwartz-commodity-futures%22%20in%3Abody) |
| `thm:spectral-step-coherence` Coherence of finite mixtures of expected-shortfall spectra | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspectral-step-coherence%22%20in%3Abody) |
| `thm:student-t-expected-shortfall` Expected shortfall of a Student-t loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astudent-t-expected-shortfall%22%20in%3Abody) |
| `thm:student-t-tail-dependence` The Student-t copula has tail dependence | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astudent-t-tail-dependence%22%20in%3Abody) |
| `thm:superhedging-duality` Superhedging duality, one period and finitely many states | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-duality%22%20in%3Abody) |
| `thm:svi-sigma-zero-certificate` Convexity of the SVI call including the zero-scale slice | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-sigma-zero-certificate%22%20in%3Abody) |
| `thm:unattainable-price-interval` Open price interval of an unattainable claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aunattainable-price-interval%22%20in%3Abody) |
| `thm:valuation-equivalence` Termwise equivalence of subjective and risk-neutral valuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avaluation-equivalence%22%20in%3Abody) |
| `thm:weak-transport-duality` Existence and duality for weak optimal transport | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aweak-transport-duality%22%20in%3Abody) |
| `thm:worst-case-var-complete-mixability` The worst-case value at risk of a sum with completely mixable tails | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aworst-case-var-complete-mixability%22%20in%3Abody) |
| `def:local-ito-pathwise-square-integrable` Predictable Brownian integral by energy localization | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alocal-ito-pathwise-square-integrable%22%20in%3Abody) |
| `def:spx-vix-calibrating-weights` A test on the smiles of SPX and VIX | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aspx-vix-calibrating-weights%22%20in%3Abody) |
| `thm:adapted-wasserstein-hedging` The adapted Wasserstein distance and the stability of hedging | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aadapted-wasserstein-hedging%22%20in%3Abody) |
| `thm:admissible-replication` The value process of an integrable contract bounded below | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aadmissible-replication%22%20in%3Abody) |
| `thm:american-put-dominates-european` The American put value dominates the Black–Scholes European price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-dominates-european%22%20in%3Abody) |
| `thm:ansel-stricker` Admissible gains are supermartingales (Ansel–Stricker) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aansel-stricker%22%20in%3Abody) |
| `thm:bracket-compensator` Bracket of the Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abracket-compensator%22%20in%3Abody) |
| `thm:brownian-unhedgeable-claim` One bounded claim witnesses both failures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-unhedgeable-claim%22%20in%3Abody) |
| `thm:calibration-integrable-potentials` Integrable potentials for three marginals and a conditional mean | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acalibration-integrable-potentials%22%20in%3Abody) |
| `thm:cashflow-cutoff-recursion` Cutoff valuation of a dated claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-cutoff-recursion%22%20in%3Abody) |
| `thm:comonotone-worst-case` The comonotone coupling is the worst case for expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomonotone-worst-case%22%20in%3Abody) |
| `thm:contract-exposure-scenario-version` Scenario exposure is invariant across conditional pricing versions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontract-exposure-scenario-version%22%20in%3Abody) |
| `thm:dcf-fundamental-continuation` The residual is the limit of expected continuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-continuation%22%20in%3Abody) |
| `thm:dcf-fundamental-recursion` Fundamental value satisfies the deflated pricing recursion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-recursion%22%20in%3Abody) |
| `thm:dcf-schedule-ex-dividend` A DCF schedule with continuation as a market claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-schedule-ex-dividend%22%20in%3Abody) |
| `thm:delta-hedge-jumps` The gain of a delta-hedged option when the price jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelta-hedge-jumps%22%20in%3Abody) |
| `thm:dynamic-market-grid-superhedging` Dynamic superhedging in the sampled market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-market-grid-superhedging%22%20in%3Abody) |
| `thm:dynamic-superhedge-attainment` Attainment of the dynamic hedging cost | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-superhedge-attainment%22%20in%3Abody) |
| `thm:es-continuity-from-below` Expected shortfall is continuous along increasing losses | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aes-continuity-from-below%22%20in%3Abody) |
| `thm:expected-shortfall-perfect-hedge` A perfect hedge uniquely minimizes expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-perfect-hedge%22%20in%3Abody) |
| `thm:exponential-hedge-attained` Finitely many hedging instruments: the optimal exponential hedge exists | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-hedge-attained%22%20in%3Abody) |
| `thm:extreme-law-uniqueness` One extreme local martingale law implies uniqueness | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aextreme-law-uniqueness%22%20in%3Abody) |
| `thm:finite-complete-superhedging` Superhedging at the unique price in a finite complete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-complete-superhedging%22%20in%3Abody) |
| `thm:finite-dynamic-log-numeraire` The dynamic log optimum is a numéraire under the physical law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-dynamic-log-numeraire%22%20in%3Abody) |
| `thm:finite-semistatic-superhedging` Least finite semistatic hedge capital | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-semistatic-superhedging%22%20in%3Abody) |
| `thm:fissler-ziegel` A strictly consistent score for value at risk and expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afissler-ziegel%22%20in%3Abody) |
| `thm:funded-hedge-grid` The funded hedge on a complete grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afunded-hedge-grid%22%20in%3Abody) |
| `thm:gaussian-expected-shortfall` Expected shortfall of a Gaussian loss | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-expected-shortfall%22%20in%3Abody) |
| `thm:girsanov-brownian-characterisation` Girsanov's theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agirsanov-brownian-characterisation%22%20in%3Abody) |
| `thm:girsanov-continuous-emm` Girsanov EMM from the Itô tower | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agirsanov-continuous-emm%22%20in%3Abody) |
| `thm:hedged-expected-shortfall` Hedged expected shortfall is a good-deal price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahedged-expected-shortfall%22%20in%3Abody) |
| `thm:hjm-affine-models` HJM with exponential volatility gives the Hull–White bond | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-affine-models%22%20in%3Abody) |
| `thm:ho-lee-hjm` The Ho–Lee model in HJM form | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aho-lee-hjm%22%20in%3Abody) |
| `thm:insured-market` The insured market and its Esscher pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainsured-market%22%20in%3Abody) |
| `thm:integral-gains-no-arbitrage` No arbitrage for predictable integral gains | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintegral-gains-no-arbitrage%22%20in%3Abody) |
| `thm:ito-formula-continuous-semimartingales` Itô's formula for continuous semimartingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-continuous-semimartingales%22%20in%3Abody) |
| `thm:ito-formula-family-random-start` Itô's formula from a random start on a Brownian family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-family-random-start%22%20in%3Abody) |
| `thm:jamshidian-swaption` Jamshidian: a Hull--White swaption is a portfolio of bond puts | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajamshidian-swaption%22%20in%3Abody) |
| `thm:jump-diffusion-market` The jump-diffusion market at one date | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-market%22%20in%3Abody) |
| `thm:kelly-is-log-optimal` The Kelly wealth is the numéraire portfolio of the betting market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-is-log-optimal%22%20in%3Abody) |
| `thm:kelly-position-pricing-probability` The physical and pricing probabilities determine the Kelly position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akelly-position-pricing-probability%22%20in%3Abody) |
| `thm:kyle-sequential` Kyle's sequential auctions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-sequential%22%20in%3Abody) |
| `thm:large-portfolio-limit` Vasicek's large-portfolio limit | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-portfolio-limit%22%20in%3Abody) |
| `thm:lundberg-ruin-bound` Lundberg ruin bound | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alundberg-ruin-bound%22%20in%3Abody) |
| `thm:malliavin-ito-duality` Duality of the Malliavin derivative and the Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amalliavin-ito-duality%22%20in%3Abody) |
| `thm:market-continuous-second-ftap` Completeness and the pricing law at maturity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-continuous-second-ftap%22%20in%3Abody) |
| `thm:market-grid-superhedging` Superhedging duality on a one-period market grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-grid-superhedging%22%20in%3Abody) |
| `thm:netted-first-to-default-closeout` First-to-default CVA and DVA from a cashflow book | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anetted-first-to-default-closeout%22%20in%3Abody) |
| `thm:netting-exposure` Netting does not raise expected exposure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anetting-exposure%22%20in%3Abody) |
| `thm:physical-measure-pricing` Black–Scholes pricing under the physical measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aphysical-measure-pricing%22%20in%3Abody) |
| `thm:piterbarg-counterexample` A law and a continuous scale for which formula (55) fails | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apiterbarg-counterexample%22%20in%3Abody) |
| `thm:piterbarg-criterion` Piterbarg's formula in Gulisashvili's class: exactly the scales with no sharp rises | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apiterbarg-criterion%22%20in%3Abody) |
| `thm:reflected-ou-half-normal` Reflected Ornstein–Uhlenbeck law at a fixed time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflected-ou-half-normal%22%20in%3Abody) |
| `thm:robust-american-price` The American prices over a nondominated family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-american-price%22%20in%3Abody) |
| `thm:semimartingale-integral` The stochastic integral against a continuous semimartingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemimartingale-integral%22%20in%3Abody) |
| `thm:semimartingale-smooth-image` Smooth functions of semimartingales are semimartingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemimartingale-smooth-image%22%20in%3Abody) |
| `thm:smile-no-arbitrage` Roper's converse: every normalised call price function is a market's | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmile-no-arbitrage%22%20in%3Abody) |
| `thm:spx-vix-potentials-characterisation` When joint SPX/VIX calibration has Schrödinger potentials | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspx-vix-potentials-characterisation%22%20in%3Abody) |
| `thm:stochastic-exponential-equation` The stochastic exponential solves dZ = Z₋ dX, and nothing else does | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-exponential-equation%22%20in%3Abody) |
| `thm:stochastic-fubini` Stochastic Fubini theorem for the Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini%22%20in%3Abody) |
| `thm:stochastic-fubini-process` Stochastic Fubini for the integral process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini-process%22%20in%3Abody) |
| `thm:svi-tail-condition` The tail condition for raw SVI and butterfly-free slices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-tail-condition%22%20in%3Abody) |
| `thm:trinomial-moment-matching` Trinomial lattice step as a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atrinomial-moment-matching%22%20in%3Abody) |
| `thm:vasicek-integrated-rate` The integral of the Gaussian short rate | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avasicek-integrated-rate%22%20in%3Abody) |
| `thm:vector-integral-closed` The integrals against a vector of semimartingales are closed (Mémin, Jacod) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avector-integral-closed%22%20in%3Abody) |
| `thm:weak-transport-monotonicity` Optimal plans of weak transport are monotone, and the converse | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aweak-transport-monotonicity%22%20in%3Abody) |
| `thm:wealth-processes-emery` Wealth processes with a maximal limit converge in the semimartingale topology | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awealth-processes-emery%22%20in%3Abody) |
| `thm:wrong-way-grid-cva` Wrong-way risk correction on a default grid | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awrong-way-grid-cva%22%20in%3Abody) |
| `def:ito-differential` Itô process: $dX = a\,dt + \sum_j \sigma_j\,dB^j$ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aito-differential%22%20in%3Abody) |
| `def:sabr-model` The SABR model absorbed at zero | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asabr-model%22%20in%3Abody) |
| `def:sde-pathwise-uniqueness` Pathwise uniqueness | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asde-pathwise-uniqueness%22%20in%3Abody) |
| `def:sde-weak-solution` Weak solutions of a stochastic differential equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asde-weak-solution%22%20in%3Abody) |
| `def:stochastic-volterra-equation` Stochastic Volterra equations | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astochastic-volterra-equation%22%20in%3Abody) |
| `def:zakai-equation-singular-control` Solutions of the Zakai equation with a singular control | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Azakai-equation-singular-control%22%20in%3Abody) |
| `thm:adapted-wasserstein-semimartingale` The adapted Wasserstein distance between continuous semimartingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aadapted-wasserstein-semimartingale%22%20in%3Abody) |
| `thm:barrier-image-payoff` The image formula for a knocked-out payoff | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abarrier-image-payoff%22%20in%3Abody) |
| `thm:bichteler-dellacherie` Bichteler–Dellacherie: integrators are semimartingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abichteler-dellacherie%22%20in%3Abody) |
| `thm:black-scholes-market` Black–Scholes is a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-scholes-market%22%20in%3Abody) |
| `thm:bracket-quadratic-variation` The bracket is the quadratic variation of an Itô integral | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abracket-quadratic-variation%22%20in%3Abody) |
| `thm:brackets-iff-ito-integrals` Brackets $\int\sigma\sigma^\top ds$ and Itô integrals of $\sigma$ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrackets-iff-ito-integrals%22%20in%3Abody) |
| `thm:brenier-strassen` The Brenier–Strassen theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrenier-strassen%22%20in%3Abody) |
| `thm:bs-call` The Black–Scholes price of a call in the Black–Scholes market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-call%22%20in%3Abody) |
| `thm:cashflow-stopping-cutoff-recursion` Dated cashflow valuation through a stopping time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acashflow-stopping-cutoff-recursion%22%20in%3Abody) |
| `thm:cds-spread-exposure-correction` One-period CDS spread and the dependence correction | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acds-spread-exposure-correction%22%20in%3Abody) |
| `thm:compensator` Existence of the predictable compensator | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acompensator%22%20in%3Abody) |
| `thm:counterparty-collateral-monotone` Collateral raises the signed counterparty adjustment | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acounterparty-collateral-monotone%22%20in%3Abody) |
| `thm:dcf-adjusted-continuation` Value as a price-dividend ratio plus the discounted continuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-adjusted-continuation%22%20in%3Abody) |
| `thm:dcf-fundamental-residual` The residual of a deflated firm value is a nonnegative martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-residual%22%20in%3Abody) |
| `thm:dcf-fundamental-transversality` Transversality selects the fundamental value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-fundamental-transversality%22%20in%3Abody) |
| `thm:dcf-hedge-account` The DCF value is what the hedge account holds | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-hedge-account%22%20in%3Abody) |
| `thm:delbaen-schachermayer` Delbaen–Schachermayer: no free lunch with vanishing risk | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelbaen-schachermayer%22%20in%3Abody) |
| `thm:doob-representation` Doob's representation of continuous local martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adoob-representation%22%20in%3Abody) |
| `thm:equicorrelated-gaussian-es-minimum` Equal weights minimize expected shortfall under equicorrelation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aequicorrelated-gaussian-es-minimum%22%20in%3Abody) |
| `thm:exponential-indifference-low-aversion` The common indifference price at vanishing risk aversion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-indifference-low-aversion%22%20in%3Abody) |
| `thm:exponential-indifference-superhedging-limit` The seller's high-risk-aversion limit is superhedging | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-indifference-superhedging-limit%22%20in%3Abody) |
| `thm:finite-exponential-wealth` Unique optimal terminal wealth for exponential utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-exponential-wealth%22%20in%3Abody) |
| `thm:finite-semistatic-exponential-duality` Finite semistatic exponential hedge duality | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-semistatic-exponential-duality%22%20in%3Abody) |
| `thm:forward-start-call` The forward-start call in the Black–Scholes market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aforward-start-call%22%20in%3Abody) |
| `thm:funded-hedge-cashflows` The funded hedge is the cashflow process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afunded-hedge-cashflows%22%20in%3Abody) |
| `thm:integrability-continuous-semimartingale` Integrability against a continuous semimartingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintegrability-continuous-semimartingale%22%20in%3Abody) |
| `thm:irb-value-at-risk` The large-portfolio value at risk (Vasicek–Gordy) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Airb-value-at-risk%22%20in%3Abody) |
| `thm:ito-formula-family-local-energy` Itô's formula for continuous unbounded coefficients on a Brownian family | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-family-local-energy%22%20in%3Abody) |
| `thm:ito-integral-is-semimartingale-integral` The Itô integral is the integral against a semimartingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-integral-is-semimartingale-integral%22%20in%3Abody) |
| `thm:ito-levy-formula` Itô–Lévy formula for jumps of finite variation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-levy-formula%22%20in%3Abody) |
| `thm:ito-process-by-parts-finite-variation` Integration by parts for an Itô process and a path of finite variation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-process-by-parts-finite-variation%22%20in%3Abody) |
| `thm:jump-diffusion-market-incomplete` The jump-diffusion market has two pricing measures | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-market-incomplete%22%20in%3Abody) |
| `thm:jump-diffusion-mixing` Merton's formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-mixing%22%20in%3Abody) |
| `thm:jump-diffusion-price-equation` The price of a jump-diffusion solves dS = S₋ dX | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-diffusion-price-equation%22%20in%3Abody) |
| `thm:jump-ruin-probability` The probability that no jump ruins a position | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-ruin-probability%22%20in%3Abody) |
| `thm:kazamaki-bmo` Exponentials of BMO martingales are martingales (Kazamaki) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akazamaki-bmo%22%20in%3Abody) |
| `thm:local-time-exists` Existence of the local time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alocal-time-exists%22%20in%3Abody) |
| `thm:martingale-integrals-closed` Integrals which are martingales are closed in $L^1$ | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-integrals-closed%22%20in%3Abody) |
| `thm:quotes-market-realisation` Arbitrage-free call quotes are the prices of a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquotes-market-realisation%22%20in%3Abody) |
| `thm:running-minimum-drift` Running minimum of a Brownian motion with drift | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arunning-minimum-drift%22%20in%3Abody) |
| `thm:schrodinger-spx-vix` Schrödinger calibration of SPX/VIX: integrable potentials | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aschrodinger-spx-vix%22%20in%3Abody) |
| `thm:second-ftap-integral` Completeness through integrals against the price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-ftap-integral%22%20in%3Abody) |
| `thm:spx-vix-no-potentials` Smiles of SPX and VIX without Schrödinger potentials | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspx-vix-no-potentials%22%20in%3Abody) |
| `thm:spx-vix-potentials-not-integrable` SPX/VIX potentials where h is not integrable | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspx-vix-potentials-not-integrable%22%20in%3Abody) |
| `thm:spx-vix-small-spread` Smiles of SPX and VIX with a small spread pass the test | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspx-vix-small-spread%22%20in%3Abody) |
| `thm:standard-deviation-gaussian-shortfall` On normal losses the standard-deviation principle is expected shortfall | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astandard-deviation-gaussian-shortfall%22%20in%3Abody) |
| `thm:stochastic-logarithm` The stochastic logarithm | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-logarithm%22%20in%3Abody) |
| `thm:stopped-local-ito-energy` Energy stops give true Brownian integral martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astopped-local-ito-energy%22%20in%3Abody) |
| `thm:svi-market-realisation` A butterfly-free SVI slice is a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-market-realisation%22%20in%3Abody) |
| `thm:unit-integrand-brownian` A unit integrand gives a Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aunit-integrand-brownian%22%20in%3Abody) |
| `thm:variance-swap-jump-bias` The variance swap strip and the jump bias | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-swap-jump-bias%22%20in%3Abody) |
| `def:predictable-bracket` The predictable bracket | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apredictable-bracket%22%20in%3Abody) |
| `def:sde-uniqueness-in-law` Uniqueness in law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asde-uniqueness-in-law%22%20in%3Abody) |
| `def:self-financing-portfolio` Self-financing holdings in finitely many Itô prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aself-financing-portfolio%22%20in%3Abody) |
| `thm:asian-one-fixing` One fixing gives the forward-start price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-one-fixing%22%20in%3Abody) |
| `thm:black-cox-default` Black–Cox first-passage default | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-cox-default%22%20in%3Abody) |
| `thm:cev-call` CEV European call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acev-call%22%20in%3Abody) |
| `thm:continuous-down-out-value` Reflection and the continuously monitored cashflow | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-down-out-value%22%20in%3Abody) |
| `thm:covariance-rate-driven-by-brownian` Prices given by their covariance rates are driven by Brownian motions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acovariance-rate-driven-by-brownian%22%20in%3Abody) |
| `thm:dcf-miles-ezzell-continuation` The Miles–Ezzell correction on the discounted continuation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adcf-miles-ezzell-continuation%22%20in%3Abody) |
| `thm:finite-semistatic-indifference-price` Finite calibrated exponential indifference price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-semistatic-indifference-price%22%20in%3Abody) |
| `thm:girsanov-semimartingale` The theorem of Girsanov and Meyer | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agirsanov-semimartingale%22%20in%3Abody) |
| `thm:heston-bs-market-limit` As vol-of-vol vanishes the Heston transform is a Black–Scholes price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-bs-market-limit%22%20in%3Abody) |
| `thm:heynen-kat-independent` Heynen–Kat two-asset options with independent drivers | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheynen-kat-independent%22%20in%3Abody) |
| `thm:hjm-log-bond-dynamics` HJM log-bond dynamics | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-log-bond-dynamics%22%20in%3Abody) |
| `thm:ito-formula-local-contdiff` Itô's formula for spatially twice continuously differentiable functions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-local-contdiff%22%20in%3Abody) |
| `thm:ito-process-local-martingale-iff-zero-drift` An Itô process is a local martingale iff its drift vanishes | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-process-local-martingale-iff-zero-drift%22%20in%3Abody) |
| `thm:ito-process-semimartingale` An Itô process is a continuous semimartingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-process-semimartingale%22%20in%3Abody) |
| `thm:ito-tanaka-meyer` The Itô–Tanaka–Meyer formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-tanaka-meyer%22%20in%3Abody) |
| `thm:jump-superhedging` Superhedging duality for prices with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-superhedging%22%20in%3Abody) |
| `thm:merton-calibration` Unique Merton calibration from equity value and volatility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-calibration%22%20in%3Abody) |
| `thm:merton-credit-spread` Merton's credit spread | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-credit-spread%22%20in%3Abody) |
| `thm:minimal-entropy-martingale-measure` The local martingale law of least entropy | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aminimal-entropy-martingale-measure%22%20in%3Abody) |
| `thm:optional-decomposition-continuous` Optional decomposition in continuous time | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptional-decomposition-continuous%22%20in%3Abody) |
| `thm:predictable-density` The predictable density of a process of finite variation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apredictable-density%22%20in%3Abody) |
| `thm:predictable-projection` The predictable projection | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apredictable-projection%22%20in%3Abody) |
| `thm:special-semimartingale` Special semimartingales and their canonical decomposition | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aspecial-semimartingale%22%20in%3Abody) |
| `thm:state-equation-comparison` Sub- and supersolutions bound the law of a diffusion in an open set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astate-equation-comparison%22%20in%3Abody) |
| `thm:time-dependent-vol-market` Black–Scholes with a deterministic volatility clock is a market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-dependent-vol-market%22%20in%3Abody) |
| `thm:yamada-watanabe-strong` Pathwise uniqueness makes every solution a strong one | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ayamada-watanabe-strong%22%20in%3Abody) |
| `thm:zakai-density-bound` Solutions of the Zakai equation have a density in L² | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Azakai-density-bound%22%20in%3Abody) |
| `thm:zakai-uniqueness-singular-control` Zakai uniqueness under singular control | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Azakai-uniqueness-singular-control%22%20in%3Abody) |
| `def:continuous-self-financing` Self-financing trading in a market with a numéraire | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontinuous-self-financing%22%20in%3Abody) |
| `thm:basket-call-from-covariance` A basket call priced from the covariance matrix | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abasket-call-from-covariance%22%20in%3Abody) |
| `thm:continuous-down-out-call` The continuously monitored down-and-out Black–Scholes call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-down-out-call%22%20in%3Abody) |
| `thm:delbaen-schachermayer-sigma` Delbaen–Schachermayer for prices with unbounded jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelbaen-schachermayer-sigma%22%20in%3Abody) |
| `thm:diffusion-price-invariance` The price depends on the equation and not on the driver | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiffusion-price-invariance%22%20in%3Abody) |
| `thm:dividend-down-out-call` Barrier reflection with a continuous dividend yield | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-down-out-call%22%20in%3Abody) |
| `thm:exponential-entropy-duality` Exponential hedging and the minimal entropy martingale measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-entropy-duality%22%20in%3Abody) |
| `thm:girsanov-canonical-decomposition` The canonical decomposition after a change of measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agirsanov-canonical-decomposition%22%20in%3Abody) |
| `thm:ito-formula-family-c12` Itô's formula for $C^{1,2}$ functions of a family state | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-family-c12%22%20in%3Abody) |
| `thm:liquidation-first-passage` Liquidation before maturity as first passage | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aliquidation-first-passage%22%20in%3Abody) |
| `thm:occupation-times` The occupation times formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoccupation-times%22%20in%3Abody) |
| `thm:optional-decomposition-jumps` Optional decomposition for prices with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptional-decomposition-jumps%22%20in%3Abody) |
| `thm:predictable-bracket-isometry` Square-integrable integrals against a local martingale with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apredictable-bracket-isometry%22%20in%3Abody) |
| `thm:sabr-right-tail-correction` SABR right tail: the $k^{3/2}$ correction | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-right-tail-correction%22%20in%3Abody) |
| `thm:semimartingale-equation` Stochastic differential equations driven by semimartingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemimartingale-equation%22%20in%3Abody) |
| `thm:superhedging-polar` Superhedged claims and pricing densities are polar to each other | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-polar%22%20in%3Abody) |
| `thm:yamada-watanabe` Pathwise uniqueness implies uniqueness in law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ayamada-watanabe%22%20in%3Abody) |
| `thm:indifference-price-superhedging-limit` The indifference price for large risk aversion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aindifference-price-superhedging-limit%22%20in%3Abody) |
| `thm:ito-formula-predictable-coefficients` Itô's formula for predictable coefficients on an open set | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-predictable-coefficients%22%20in%3Abody) |
| `thm:jump-risk-premium` The premium for jump risk in a jump-diffusion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajump-risk-premium%22%20in%3Abody) |
| `thm:kramkov-schachermayer` Kramkov–Schachermayer: utility maximisation in an incomplete market | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akramkov-schachermayer%22%20in%3Abody) |
| `thm:kunita-watanabe-decomposition` The decomposition of Galtchouk, Kunita and Watanabe | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akunita-watanabe-decomposition%22%20in%3Abody) |
| `thm:lmm-construction` Existence of a LIBOR market model | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Almm-construction%22%20in%3Abody) |
| `thm:market-price-of-risk-jumps` The market price of risk with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-price-of-risk-jumps%22%20in%3Abody) |
| `thm:robust-utility-duality` Robust utility maximisation by duality (Schied–Wu) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-utility-duality%22%20in%3Abody) |
| `thm:sabr-far-digital` The price of a far digital call under absorbed SABR | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-far-digital%22%20in%3Abody) |
| `thm:second-ftap-jumps` The second fundamental theorem for prices with jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asecond-ftap-jumps%22%20in%3Abody) |
| `thm:semimartingale-equation-stability` Stability of equations driven by semimartingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemimartingale-equation-stability%22%20in%3Abody) |
| `thm:unbounded-jump-superhedging` Superhedging duality for prices with unbounded jumps | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aunbounded-jump-superhedging%22%20in%3Abody) |
| `thm:american-put-boundary-continuous` The American put exercise boundary is continuous and strictly decreasing | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-continuous%22%20in%3Abody) |
| `thm:american-put-classical-verification` A classical solution of the free-boundary problem is the American put value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-classical-verification%22%20in%3Abody) |
| `thm:american-put-premium-integral` The early-exercise premium of the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-premium-integral%22%20in%3Abody) |
| `thm:american-put-smooth-fit` Smooth fit for the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-smooth-fit%22%20in%3Abody) |
| `thm:dupire-zero-rates` Dupire's formula at zero rates, from the conditional local variance | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adupire-zero-rates%22%20in%3Abody) |
| `thm:dynkin-formula-bounded-ito-process` Dynkin's formula for a bounded Itô process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynkin-formula-bounded-ito-process%22%20in%3Abody) |
| `thm:gyongy-mimicking` Gyöngy mimicking, given uniqueness of the forward flow | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agyongy-mimicking%22%20in%3Abody) |
| `thm:hjb-verification` Verification for the Hamilton–Jacobi–Bellman equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjb-verification%22%20in%3Abody) |
| `thm:hjm-bond-dynamics` HJM bond-price dynamics | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-bond-dynamics%22%20in%3Abody) |
| `thm:ito-formula-c2` Itô's formula for Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-formula-c2%22%20in%3Abody) |
| `thm:ito-product-rule` Itô's product rule | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-product-rule%22%20in%3Abody) |
| `thm:perpetual-american` Perpetual American option | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aperpetual-american%22%20in%3Abody) |
| `thm:sabr-absorbed-existence` Existence of the absorbed SABR process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-absorbed-existence%22%20in%3Abody) |
| `thm:sabr-absorbed-uniqueness` Pathwise uniqueness of the absorbed SABR process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-absorbed-uniqueness%22%20in%3Abody) |
| `thm:seller-price-process` The seller's price process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aseller-price-process%22%20in%3Abody) |
| `thm:variance-optimal-hedge-jumps` The variance-optimal hedge when prices jump | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-optimal-hedge-jumps%22%20in%3Abody) |
| `thm:american-put-boundary-convex` Convexity of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-convex%22%20in%3Abody) |
| `thm:american-put-boundary-hypertranscendental` Hypertranscendence of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-hypertranscendental%22%20in%3Abody) |
| `thm:american-put-boundary-integral-equation` The integral equation of the American put exercise boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-integral-equation%22%20in%3Abody) |
| `thm:american-put-smooth-boundary` The American put price solves the free-boundary problem with a smooth boundary | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-smooth-boundary%22%20in%3Abody) |
| `thm:discounted-pricing-equation` A solution of the pricing equation discounts to a local martingale | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscounted-pricing-equation%22%20in%3Abody) |
| `thm:gbm-sde-solution` Geometric Brownian motion is the solution of its equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agbm-sde-solution%22%20in%3Abody) |
| `thm:hjb-verification-infinite-horizon` Verification for a discounted problem on an infinite horizon | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjb-verification-infinite-horizon%22%20in%3Abody) |
| `thm:hjm-bond-market` The HJM bond market has a pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-bond-market%22%20in%3Abody) |
| `thm:hjm-drift-condition` HJM drift condition | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-drift-condition%22%20in%3Abody) |
| `thm:ito-integral-moments` Moments of Itô integrals and true martingales | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-integral-moments%22%20in%3Abody) |
| `thm:market-dupire` Dupire's formula for a market's call prices, at zero rates | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-dupire%22%20in%3Abody) |
| `thm:martingale-representation-vector` Martingale representation for several Brownian motions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-representation-vector%22%20in%3Abody) |
| `thm:merton-adapted-strategies` Merton's portfolio problem over adapted strategies | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-adapted-strategies%22%20in%3Abody) |
| `thm:merton-exponential-constraints` Merton's problem with exponential utility and trading constraints | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-exponential-constraints%22%20in%3Abody) |
| `thm:sde-lipschitz-solution` Existence and uniqueness for Lipschitz coefficients on a filtered space | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-lipschitz-solution%22%20in%3Abody) |
| `thm:self-financing-numeraire-invariance` Self-financing does not depend on the numéraire | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aself-financing-numeraire-invariance%22%20in%3Abody) |
| `thm:stochastic-volterra-lipschitz` Lipschitz stochastic Volterra equations with a singular kernel | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-volterra-lipschitz%22%20in%3Abody) |
| `thm:unit-ball-pathwise-uniqueness` Pathwise uniqueness for a diffusion in the unit ball | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aunit-ball-pathwise-uniqueness%22%20in%3Abody) |
| `thm:brownian-variance-optimal-hedge` Variance-optimal hedging with Brownian price portfolios | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-variance-optimal-hedge%22%20in%3Abody) |
| `thm:bs-discounted-stock` Discounted Black–Scholes stock | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-discounted-stock%22%20in%3Abody) |
| `thm:bsde-lipschitz` Lipschitz backward stochastic differential equations: existence and uniqueness | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Absde-lipschitz%22%20in%3Abody) |
| `thm:discounted-pricing-equation-martingale` The Feynman–Kac formula along an Itô process | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscounted-pricing-equation-martingale%22%20in%3Abody) |
| `thm:discrete-hedge-expected-shortfall` Expected shortfall of a discretely rebalanced delta hedge | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-hedge-expected-shortfall%22%20in%3Abody) |
| `thm:hjb-stationary-viscosity` The value of a discounted problem is the only bounded viscosity solution | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjb-stationary-viscosity%22%20in%3Abody) |
| `thm:martingale-representation` Martingale representation theorem | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-representation%22%20in%3Abody) |
| `thm:martingale-representation-l1` Martingale representation without a second moment | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-representation-l1%22%20in%3Abody) |
| `thm:sde-flow-derivative` The solution of an SDE is differentiable in its starting point | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-flow-derivative%22%20in%3Abody) |
| `thm:sde-holder-solution` Existence and uniqueness for a Hölder diffusion coefficient in dimension one | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-holder-solution%22%20in%3Abody) |
| `thm:sde-lipschitz-unique-law` One law of the solution for Lipschitz coefficients | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-lipschitz-unique-law%22%20in%3Abody) |
| `thm:sde-solution-map` One solution map for all starts of a Lipschitz equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-solution-map%22%20in%3Abody) |
| `thm:vector-brownian-market-completeness` Completeness of a market driven by several Brownian motions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avector-brownian-market-completeness%22%20in%3Abody) |
| `thm:vector-martingale-law-unique` Martingales that span the drivers have one law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avector-martingale-law-unique%22%20in%3Abody) |
| `def:sde-transition-kernel` The transition kernel of a Lipschitz equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asde-transition-kernel%22%20in%3Abody) |
| `thm:bachelier-pricing-law` Uniqueness of the terminal pricing law in Bachelier | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abachelier-pricing-law%22%20in%3Abody) |
| `thm:bass-martingale` The Bass martingale: the greatest mean exposure between two given marginals | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abass-martingale%22%20in%3Abody) |
| `thm:brownian-claim-disagreement` Two prices for a given unspanned Brownian claim | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-claim-disagreement%22%20in%3Abody) |
| `thm:brownian-price-sensitivity` Minimum hedging error as a sharp bound on changes of price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-price-sensitivity%22%20in%3Abody) |
| `thm:brownian-second-ftap` Second fundamental theorem for prices driven by one Brownian motion | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-second-ftap%22%20in%3Abody) |
| `thm:brownian-stock-pricing-law` A Brownian stock determines the terminal law | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-stock-pricing-law%22%20in%3Abody) |
| `thm:bs-delta-hedge` Black–Scholes delta hedging | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-delta-hedge%22%20in%3Abody) |
| `thm:bs-pricing-measure-unique-general` Black–Scholes uniqueness for every pricing measure | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-pricing-measure-unique-general%22%20in%3Abody) |
| `thm:bsde-comparison` Comparison of backward stochastic differential equations | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Absde-comparison%22%20in%3Abody) |
| `thm:bsde-quadratic` Backward equations with quadratic growth and bounded terminal value | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Absde-quadratic%22%20in%3Abody) |
| `thm:cir-bond-expectation` The CIR bond formula is a discounted expectation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acir-bond-expectation%22%20in%3Abody) |
| `thm:heston-cf` Heston log-price characteristic function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-cf%22%20in%3Abody) |
| `thm:heston-law` The Heston equation has one law for each start | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-law%22%20in%3Abody) |
| `thm:market-completeness` Brownian market: the superreplication price is the market price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-completeness%22%20in%3Abody) |
| `thm:vector-market-pricing-law` One pricing law in a market driven by several Brownian motions | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avector-market-pricing-law%22%20in%3Abody) |
| `def:stochastic-differential-utility` Stochastic differential utility | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astochastic-differential-utility%22%20in%3Abody) |
| `thm:bates-terminal-cf` Bates terminal log-price characteristic function | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abates-terminal-cf%22%20in%3Abody) |
| `thm:binary-barrier-prices` The Rubinstein–Reiner binary barrier formulas are prices | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinary-barrier-prices%22%20in%3Abody) |
| `thm:black-scholes-funded-call-strip` The funded hedge of a strip of Black-Scholes calls | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablack-scholes-funded-call-strip%22%20in%3Abody) |
| `thm:brownian-claim-replication` Replication at a proposed price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-claim-replication%22%20in%3Abody) |
| `thm:bs-american-market` The Black–Scholes market's American put is the canonical American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-american-market%22%20in%3Abody) |
| `thm:bs-arbitrage-free-price` The Black–Scholes call price and its stock hedge | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-arbitrage-free-price%22%20in%3Abody) |
| `thm:bs-call-wealth` The admissible wealth process for a Black–Scholes call | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abs-call-wealth%22%20in%3Abody) |
| `thm:cir-intensity-survival` A CIR intensity survives with the CIR bond formula | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acir-intensity-survival%22%20in%3Abody) |
| `thm:crr-one-touch-limit` The tree prices of a one-touch converge to its Black–Scholes price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-one-touch-limit%22%20in%3Abody) |
| `thm:exponential-utility-constraints` Exponential utility with trading constraints (Hu-Imkeller-Müller) | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-utility-constraints%22%20in%3Abody) |
| `thm:feynman-kac-variable-coefficient` Feynman–Kac: the expectation solves the equation | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afeynman-kac-variable-coefficient%22%20in%3Abody) |
| `thm:partial-barrier-call-price` The Heynen–Kat partial-time barrier formula is a price | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apartial-barrier-call-price%22%20in%3Abody) |
| `thm:sde-markov` Solutions of a Lipschitz equation are Markov | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-markov%22%20in%3Abody) |
| `thm:american-put-late-maturity-convexity` Strict convexity of the American put boundary beyond an explicit maturity | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-late-maturity-convexity%22%20in%3Abody) |
| `thm:crr-american-put-limit` The binomial American put converges to the American put | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acrr-american-put-limit%22%20in%3Abody) |
| `thm:markov-state-price` The price is a function of the state | ✅ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkov-state-price%22%20in%3Abody) |
| `def:adaptive-brownian-approximation` Adaptive methods for strong approximation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aadaptive-brownian-approximation%22%20in%3Abody) |
| `def:advance-information-filtration` The filtration of progressive advance information | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aadvance-information-filtration%22%20in%3Abody) |
| `def:aggregation-set` Aggregation set | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aaggregation-set%22%20in%3Abody) |
| `def:american-floating-asian-value` American floating-strike Asian call | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aamerican-floating-asian-value%22%20in%3Abody) |
| `def:annuity-purchase-problem` The annuity purchase timing problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aannuity-purchase-problem%22%20in%3Abody) |
| `def:asymptotic-independence` Asymptotic independence of maxima | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aasymptotic-independence%22%20in%3Abody) |
| `def:bailout-particle-system` Contagion particle system with bailout | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abailout-particle-system%22%20in%3Abody) |
| `def:bass-functional` The Bass functional of two marginals | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abass-functional%22%20in%3Abody) |
| `def:bid-ask-market` Bid-ask markets and solvency cones | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abid-ask-market%22%20in%3Abody) |
| `def:branching-density-spde` Density equation of one-dimensional super-Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abranching-density-spde%22%20in%3Abody) |
| `def:brownian-bridge` The Brownian bridge to a normal endpoint is a Brownian motion in its own filtration | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-bridge%22%20in%3Abody) |
| `def:brownian-signature` Signature of Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Abrownian-signature%22%20in%3Abody) |
| `def:calibrated-lsv-solution` Weak solutions of the calibrated local-stochastic volatility equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acalibrated-lsv-solution%22%20in%3Abody) |
| `def:capital-requirement` Capital requirements with eligible assets | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acapital-requirement%22%20in%3Abody) |
| `def:common-noise-stefan-solution` Physical solutions with common noise | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acommon-noise-stefan-solution%22%20in%3Abody) |
| `def:comonotonic-annuity-bounds` Comonotonic bounds of a lognormal annuity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acomonotonic-annuity-bounds%22%20in%3Abody) |
| `def:conditional-full-support` Sticky processes and conditional full support | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconditional-full-support%22%20in%3Abody) |
| `def:consistent-quotes-with-spread` ε-consistent call quotes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconsistent-quotes-with-spread%22%20in%3Abody) |
| `def:continuously-affine-transition` Continuously affine transition functions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontinuously-affine-transition%22%20in%3Abody) |
| `def:controlled-intensity` Counting processes with a predictable controlled intensity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acontrolled-intensity%22%20in%3Abody) |
| `def:convex-trading-costs` Markets with convex trading costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aconvex-trading-costs%22%20in%3Abody) |
| `def:credit-network` Credit network | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Acredit-network%22%20in%3Abody) |
| `def:distortion-riskmetric` Distortion riskmetrics (signed Choquet integrals) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adistortion-riskmetric%22%20in%3Abody) |
| `def:drift-controlled-stefan-solution` Drift-controlled supercooled Stefan solutions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adrift-controlled-stefan-solution%22%20in%3Abody) |
| `def:dual-dividend-problem` The dividend problem in the dual risk model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Adual-dividend-problem%22%20in%3Abody) |
| `def:equilibrium-control` Equilibrium controls of a time-inconsistent problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aequilibrium-control%22%20in%3Abody) |
| `def:feller-random-measure` Feller random measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afeller-random-measure%22%20in%3Abody) |
| `def:finite-horizon-consumption-with-costs` Finite-horizon consumption with proportional costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afinite-horizon-consumption-with-costs%22%20in%3Abody) |
| `def:fork-convex-wealth-family` Fork-convex wealth families and their deflators | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afork-convex-wealth-family%22%20in%3Abody) |
| `def:forward-performance` Forward performance processes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aforward-performance%22%20in%3Abody) |
| `def:four-factor-pdv` The four-factor path-dependent volatility model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afour-factor-pdv%22%20in%3Abody) |
| `def:fractional-brownian-motion` Fractional Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Afractional-brownian-motion%22%20in%3Abody) |
| `def:game-option-shortfall` Shortfall risk of a game option | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agame-option-shortfall%22%20in%3Abody) |
| `def:gaussian-volterra-process` Gaussian Volterra processes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Agaussian-volterra-process%22%20in%3Abody) |
| `def:generic-short-rate-model` Generic short rate models and their Lie algebra | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ageneric-short-rate-model%22%20in%3Abody) |
| `def:glosten-insider-equilibrium` Order-book equilibrium with informed traders | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aglosten-insider-equilibrium%22%20in%3Abody) |
| `def:haezendonck-goovaerts-premium` Haezendonck–Goovaerts premium on an Orlicz space | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahaezendonck-goovaerts-premium%22%20in%3Abody) |
| `def:hawkes-process` Hawkes processes: existence, uniqueness and mean intensity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahawkes-process%22%20in%3Abody) |
| `def:homothetic-density` Homothetic density | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ahomothetic-density%22%20in%3Abody) |
| `def:irreversible-investment-problem` Irreversible investment: capacity that can only be added | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Airreversible-investment-problem%22%20in%3Abody) |
| `def:jacobi-volatility` The Jacobi stochastic volatility variance process | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ajacobi-volatility%22%20in%3Abody) |
| `def:joint-mix` Joint mix | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ajoint-mix%22%20in%3Abody) |
| `def:kyle-depth-dual` The depth problem of Kyle with stochastic liquidity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Akyle-depth-dual%22%20in%3Abody) |
| `def:large-deviation-principle` Large deviation principle | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alarge-deviation-principle%22%20in%3Abody) |
| `def:law-determined-norm` Law-determined norm | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Alaw-determined-norm%22%20in%3Abody) |
| `def:liquidation-game` The n-trader liquidation game | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aliquidation-game%22%20in%3Abody) |
| `def:martingale-schrodinger-bridge` Martingale Schrödinger bridge | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amartingale-schrodinger-bridge%22%20in%3Abody) |
| `def:mean-field-sde` Mean-field stochastic differential equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amean-field-sde%22%20in%3Abody) |
| `def:mixed-cohort-tontine` Mixed-cohort tontines and equitable prices | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amixed-cohort-tontine%22%20in%3Abody) |
| `def:multivariate-hawkes-process` Multivariate Hawkes processes and their stationary version | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Amultivariate-hawkes-process%22%20in%3Abody) |
| `def:negative-association` Negative association | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anegative-association%22%20in%3Abody) |
| `def:no-arbitrage-first-kind` No arbitrage of the first kind and bounded profits | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ano-arbitrage-first-kind%22%20in%3Abody) |
| `def:nondominated-model` Nondominated models | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anondominated-model%22%20in%3Abody) |
| `def:nonlinear-propagator-cost` Cost in the nonlinear propagator model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Anonlinear-propagator-cost%22%20in%3Abody) |
| `def:path-signature` Signature of a path of bounded variation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apath-signature%22%20in%3Abody) |
| `def:pelve` Probability equivalent level of VaR and ES | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Apelve%22%20in%3Abody) |
| `def:prospect-theory-value` The value of a payoff under cumulative prospect theory | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aprospect-theory-value%22%20in%3Abody) |
| `def:quasi-ou-process` Quasi Ornstein–Uhlenbeck process | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aquasi-ou-process%22%20in%3Abody) |
| `def:radner-equilibrium` Radner equilibrium in a continuous-time market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aradner-equilibrium%22%20in%3Abody) |
| `def:random-forest-connectivity` Random-forest connectivity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arandom-forest-connectivity%22%20in%3Abody) |
| `def:rank-based-diffusion` Rank-based and hybrid Atlas diffusions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arank-based-diffusion%22%20in%3Abody) |
| `def:refracted-swing-value` Swing put with a refraction period | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arefracted-swing-value%22%20in%3Abody) |
| `def:regular-variation` Regular variation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aregular-variation%22%20in%3Abody) |
| `def:relaxed-controlled-diffusion` Relaxed controlled diffusions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arelaxed-controlled-diffusion%22%20in%3Abody) |
| `def:representable-american-payoff` Representable American payoff | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arepresentable-american-payoff%22%20in%3Abody) |
| `def:risk-measure-for-processes` Convex risk measures for bounded càdlàg processes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-measure-for-processes%22%20in%3Abody) |
| `def:risk-sharing-game` The risk-sharing game | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-sharing-game%22%20in%3Abody) |
| `def:risk-taking-contest` Rank-rewarded stopping contests | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arisk-taking-contest%22%20in%3Abody) |
| `def:rough-bergomi-model` The rough Bergomi model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arough-bergomi-model%22%20in%3Abody) |
| `def:rough-lognormal-sv` Rough log-normal volatility with quadratic drift | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Arough-lognormal-sv%22%20in%3Abody) |
| `def:scale-function` The scale functions of a Lévy process without positive jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ascale-function%22%20in%3Abody) |
| `def:set-valued-risk-measure` Set-valued risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aset-valued-risk-measure%22%20in%3Abody) |
| `def:shout-put-value` The shout put value | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ashout-put-value%22%20in%3Abody) |
| `def:stable-law` Stable law | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astable-law%22%20in%3Abody) |
| `def:stigler-luckock-model` The Stigler–Luckock order book | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astigler-luckock-model%22%20in%3Abody) |
| `def:stopping-equilibria` Mild, optimal and strong stopping equilibria | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Astopping-equilibria%22%20in%3Abody) |
| `def:super-cauchy` Super-Cauchy law | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asuper-cauchy%22%20in%3Abody) |
| `def:supercooled-stefan-solution` Physical solutions of the supercooled Stefan problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asupercooled-stefan-solution%22%20in%3Abody) |
| `def:superlinear-friction-market` Markets with superlinear frictions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Asuperlinear-friction-market%22%20in%3Abody) |
| `def:transient-impact-game` The discrete-time market impact game | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Atransient-impact-game%22%20in%3Abody) |
| `def:truncation-invariant-copula` Copula invariant under lower-tail conditioning | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Atruncation-invariant-copula%22%20in%3Abody) |
| `def:two-asset-american-value` Two-asset American value | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Atwo-asset-american-value%22%20in%3Abody) |
| `def:two-date-american-transport-value` Robust value of a two-date American option | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Atwo-date-american-transport-value%22%20in%3Abody) |
| `def:usual-stochastic-order` Usual stochastic order | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Ausual-stochastic-order%22%20in%3Abody) |
| `def:utility-shortfall-risk` Utility-based shortfall risk | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Autility-shortfall-risk%22%20in%3Abody) |
| `def:weak-transport-c-monotone` Weak transport and C-monotonicity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Aweak-transport-c-monotone%22%20in%3Abody) |
| `def:zakai-equation` The Zakai equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22def%3Azakai-equation%22%20in%3Abody) |
| `thm:absolute-one-stable-diversification` Diversification order for absolute skewed one-stable risks | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aabsolute-one-stable-diversification%22%20in%3Abody) |
| `thm:absolutely-continuous-change-arbitrage` An absolutely continuous change of measure keeps NUPBR and can create arbitrage | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aabsolutely-continuous-change-arbitrage%22%20in%3Abody) |
| `thm:acceptability-index-representation` Coherent acceptability indices are increasing families of coherent risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aacceptability-index-representation%22%20in%3Abody) |
| `thm:adaptive-sobolev-drift-lower-bound` Lower bounds for adaptive strong approximation of SDEs with fractional Sobolev drift | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aadaptive-sobolev-drift-lower-bound%22%20in%3Abody) |
| `thm:additive-premium-principles` Monotone premium principles additive for independent risks are mixtures of entropic ones | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aadditive-premium-principles%22%20in%3Abody) |
| `thm:affine-diffusion-canonical` Affine diffusions on the canonical state space (Duffie-Filipović-Schachermayer) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-diffusion-canonical%22%20in%3Abody) |
| `thm:affine-sv-moment-explosion` Martingale property and moment explosion in affine stochastic volatility models (Keller-Ressel) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-sv-moment-explosion%22%20in%3Abody) |
| `thm:affine-term-structure` Affine term structure: bond prices as expectations | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-term-structure%22%20in%3Abody) |
| `thm:affine-term-structure-necessary` An affine term structure forces an affine short rate (Duffie-Kan) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aaffine-term-structure-necessary%22%20in%3Abody) |
| `thm:ambiguity-optimal-equilibrium-strong` Optimal stopping equilibria under ambiguity and the strong property | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aambiguity-optimal-equilibrium-strong%22%20in%3Abody) |
| `thm:american-asian-boundary-ordering` Ordering of American Asian exercise boundaries | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-asian-boundary-ordering%22%20in%3Abody) |
| `thm:american-bid-ask-price` Ask price of an American option under a bid-ask spread | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-bid-ask-price%22%20in%3Abody) |
| `thm:american-boundary-picard-convergence` Picard iteration for the American put boundary | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-boundary-picard-convergence%22%20in%3Abody) |
| `thm:american-call-strict-local-martingale` The American call when the price is a strict local martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-call-strict-local-martingale%22%20in%3Abody) |
| `thm:american-exercise-measure-uniqueness` Uniqueness of the worst-case exercise measure | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-exercise-measure-uniqueness%22%20in%3Abody) |
| `thm:american-obstacle-viscosity` The American value is the viscosity solution of the obstacle problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-obstacle-viscosity%22%20in%3Abody) |
| `thm:american-premium-diffusion` The early-exercise premium of an American put on a diffusion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-premium-diffusion%22%20in%3Abody) |
| `thm:american-put-boundary-at-expiry` Where the exercise boundary of the American put starts, with dividends and jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-boundary-at-expiry%22%20in%3Abody) |
| `thm:american-put-call-symmetry` American put-call symmetry | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-call-symmetry%22%20in%3Abody) |
| `thm:american-put-penalisation` Exercise at the jumps of a clock: the penalised American put with its error | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-penalisation%22%20in%3Abody) |
| `thm:american-put-quote-conditions` What European puts say about American puts | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-quote-conditions%22%20in%3Abody) |
| `thm:american-put-representable` Representability of the American put | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-representable%22%20in%3Abody) |
| `thm:american-put-superhedging-price` The American put value is the superhedging price | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-put-superhedging-price%22%20in%3Abody) |
| `thm:american-rainbow-correlation-monotone` Correlation monotonicity of American rainbow options | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-rainbow-correlation-monotone%22%20in%3Abody) |
| `thm:american-semistatic-superhedging` Superhedging an American claim with static options | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-semistatic-superhedging%22%20in%3Abody) |
| `thm:american-superhedging-duality` Superhedging an American claim (Kramkov) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamerican-superhedging-duality%22%20in%3Abody) |
| `thm:amm-arbitrage-with-fees` Arbitrage against a market maker with fees and discrete blocks | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aamm-arbitrage-with-fees%22%20in%3Abody) |
| `thm:annuity-bounds-single-crossing` Crossing of the comonotonic annuity bounds | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aannuity-bounds-single-crossing%22%20in%3Abody) |
| `thm:annuity-stopping-region-shape` Shape of the annuity-purchase stopping region before the sign change | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aannuity-stopping-region-shape%22%20in%3Abody) |
| `thm:arbitrage-horizon-three-assets` Sharp horizon for relative arbitrage with three stocks | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aarbitrage-horizon-three-assets%22%20in%3Abody) |
| `thm:arrow-debreu-equilibrium` Existence and uniqueness of an Arrow–Debreu equilibrium with additive utilities | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aarrow-debreu-equilibrium%22%20in%3Abody) |
| `thm:asian-conditioning-bound` Conditional variance of the average-strike payoff difference | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-conditioning-bound%22%20in%3Abody) |
| `thm:asian-short-maturity` Short-maturity Asian options in local volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-short-maturity%22%20in%3Abody) |
| `thm:asian-two-date-optimiser-dominates` The two-date Asian optimiser and earlier averaging dates | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasian-two-date-optimiser-dominates%22%20in%3Abody) |
| `thm:asymptotic-exponential-arbitrage` A large mean-variance trade-off gives asymptotic exponential arbitrage | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasymptotic-exponential-arbitrage%22%20in%3Abody) |
| `thm:asymptotic-mixability` Every law with finite mean is asymptotically mixable | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aasymptotic-mixability%22%20in%3Abody) |
| `thm:attainment-lebesgue-property` A risk measure whose dual supremum is always attained has the Lebesgue property | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aattainment-lebesgue-property%22%20in%3Abody) |
| `thm:avellaneda-stoikov-solution` Avellaneda-Stoikov market making solved by a linear system | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aavellaneda-stoikov-solution%22%20in%3Abody) |
| `thm:azema-yor-lookback-bound` The sharp bound on the maximum given the law at maturity (Azéma-Yor, Hobson) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aazema-yor-lookback-bound%22%20in%3Abody) |
| `thm:back-equilibrium` Back's theorem: the continuous-time Kyle equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aback-equilibrium%22%20in%3Abody) |
| `thm:bailout-negligible-with-contagion` A bounded bailout budget in an interconnected economy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abailout-negligible-with-contagion%22%20in%3Abody) |
| `thm:barrier-lookback-closed-forms` The floating-strike lookback call in closed form | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abarrier-lookback-closed-forms%22%20in%3Abody) |
| `thm:bass-flow-exponential-rate` Exponential rate of the Bass gradient flow | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abass-flow-exponential-rate%22%20in%3Abody) |
| `thm:bates-cf` Bates European call pricing | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abates-cf%22%20in%3Abody) |
| `thm:bayesian-dividend-threshold` Optimality of belief-dependent dividend thresholds | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abayesian-dividend-threshold%22%20in%3Abody) |
| `thm:bid-ask-ftap` No arbitrage with bid and ask prices: consistent price systems | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abid-ask-ftap%22%20in%3Abody) |
| `thm:bid-ask-liquidation-closedness` Closedness of bid-ask liquidation values | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abid-ask-liquidation-closedness%22%20in%3Abody) |
| `thm:bid-ask-second-kind` No arbitrage of the second kind: every price in the spread extends | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abid-ask-second-kind%22%20in%3Abody) |
| `thm:bid-ask-surface-consistency` Consistency of call quotes under bid-ask spreads | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abid-ask-surface-consistency%22%20in%3Abody) |
| `thm:binomial-american-put-rate` The error of the binomial American put (Lamberton) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-american-put-rate%22%20in%3Abody) |
| `thm:binomial-game-option` The price of a game option in the binomial market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abinomial-game-option%22%20in%3Abody) |
| `thm:bismut-elworthy-li` Greeks as weighted expectations (Bismut-Elworthy-Li) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abismut-elworthy-li%22%20in%3Abody) |
| `thm:block-trade-liquidation-premium` The risk premium of a block trade with no deadline | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ablock-trade-liquidation-premium%22%20in%3Abody) |
| `thm:bns-characteristic-function` The Barndorff-Nielsen-Shephard model: characteristic function and martingale condition | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abns-characteristic-function%22%20in%3Abody) |
| `thm:bowley-reinsurance` The Bowley solution of the reinsurance game | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abowley-reinsurance%22%20in%3Abody) |
| `thm:brownian-superreplication-duality` One superhedging duality for the Brownian market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Abrownian-superreplication-duality%22%20in%3Abody) |
| `thm:bsde-l1-logarithmic-growth` Integrable solutions of BSDEs with logarithmically sublinear growth | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Absde-l1-logarithmic-growth%22%20in%3Abody) |
| `thm:c-monotone-implies-optimal-usc` C-monotonicity for upper semicontinuous weak costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ac-monotone-implies-optimal-usc%22%20in%3Abody) |
| `thm:cadlag-sticky-approximation` Martingale approximation of càdlàg sticky processes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acadlag-sticky-approximation%22%20in%3Abody) |
| `thm:capital-requirement-duality` Capital requirements with several eligible assets: the dual representation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acapital-requirement-duality%22%20in%3Abody) |
| `thm:capital-requirement-finiteness` When a capital requirement with a risky eligible asset is finite | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acapital-requirement-finiteness%22%20in%3Abody) |
| `thm:cara-liquidation-deterministic` The optimal liquidation of a CARA investor is deterministic | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acara-liquidation-deterministic%22%20in%3Abody) |
| `thm:cara-liquidation-game-uniqueness` Uniqueness of the exponential-utility liquidation equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acara-liquidation-game-uniqueness%22%20in%3Abody) |
| `thm:cash-subadditive-representation` Cash-subadditive convex risk measures carry discounting uncertainty | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acash-subadditive-representation%22%20in%3Abody) |
| `thm:chain-ladder-poisson-likelihood` Chain ladder is maximum likelihood in the Poisson model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Achain-ladder-poisson-likelihood%22%20in%3Abody) |
| `thm:clark-ocone` Clark–Ocone | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aclark-ocone%22%20in%3Abody) |
| `thm:coherent-elicitable-expectile` The only coherent elicitable law-invariant risk measures are expectiles | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acoherent-elicitable-expectile%22%20in%3Abody) |
| `thm:common-noise-stefan-uniqueness` Uniqueness with common noise | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acommon-noise-stefan-uniqueness%22%20in%3Abody) |
| `thm:comonotone-additive-coherent-risk` Comonotone additive law-invariant coherent risk measures are mixtures of expected shortfall | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomonotone-additive-coherent-risk%22%20in%3Abody) |
| `thm:comonotone-improvement` Every split of a risk is improved by a comonotone one | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomonotone-improvement%22%20in%3Abody) |
| `thm:complete-market-optimal-wealth` The martingale method: optimal terminal wealth in a complete market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acomplete-market-optimal-wealth%22%20in%3Abody) |
| `thm:concave-gamma-covariation` The drift of a concave generating function as a covariation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconcave-gamma-covariation%22%20in%3Abody) |
| `thm:conditional-elicitability-component` Conditional elicitability and joint elicitability | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconditional-elicitability-component%22%20in%3Abody) |
| `thm:conditional-expectation-order-approximation` Finite partitions approximate in order | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconditional-expectation-order-approximation%22%20in%3Abody) |
| `thm:conditional-mean-sharing` Conditional mean risk sharing of log-concave losses is comonotone | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconditional-mean-sharing%22%20in%3Abody) |
| `thm:conditional-risk-representation` Robust representation of conditional convex risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconditional-risk-representation%22%20in%3Abody) |
| `thm:constrained-auxiliary-market` Portfolio constraints through auxiliary markets (Cvitanić-Karatzas) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconstrained-auxiliary-market%22%20in%3Abody) |
| `thm:consumption-investment-duality` Utility duality for consumption with a stochastic clock | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconsumption-investment-duality%22%20in%3Abody) |
| `thm:contest-cutoff-above-rank` Number of prizes and target rank in drifted contests | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontest-cutoff-above-rank%22%20in%3Abody) |
| `thm:continuous-convolution-meager` Category of the functions with a continuous stochastic convolution | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-convolution-meager%22%20in%3Abody) |
| `thm:continuous-cost-ftap` Fundamental theorem under small proportional costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuous-cost-ftap%22%20in%3Abody) |
| `thm:continuously-affine-finite-variation` Finite variation of continuously affine transform coefficients | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontinuously-affine-finite-variation%22%20in%3Abody) |
| `thm:controlled-stefan-minimal-stability` Stability of minimal solutions under drift control | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acontrolled-stefan-minimal-stability%22%20in%3Abody) |
| `thm:convex-cost-ftap` No marginal arbitrage with convex trading costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-cost-ftap%22%20in%3Abody) |
| `thm:convex-cost-superhedging` Superhedging with convex trading costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-cost-superhedging%22%20in%3Abody) |
| `thm:convex-decay-no-manipulation` Convex decay kernels admit no transaction-triggered manipulation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-decay-no-manipulation%22%20in%3Abody) |
| `thm:convex-level-sets-shortfall` Law-invariant convex risk measures with convex level sets are shortfall risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-level-sets-shortfall%22%20in%3Abody) |
| `thm:convex-order-minimal-sum` Convex-order minimal sums | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-order-minimal-sum%22%20in%3Abody) |
| `thm:convex-stopping-value-volatility` Convex stopping values increase with volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvex-stopping-value-volatility%22%20in%3Abody) |
| `thm:convolution-continuity-finite-variation` Continuity of all stochastic convolutions and finite variation of the integrator | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aconvolution-continuity-finite-variation%22%20in%3Abody) |
| `thm:correlated-queue-up-probability` The probability of an up move for correlated bid and ask queues | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acorrelated-queue-up-probability%22%20in%3Abody) |
| `thm:credit-network-liquidity` Liquidity of credit networks through random forests | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Acredit-network-liquidity%22%20in%3Abody) |
| `thm:dark-pool-liquidation` Liquidation with a dark pool: offer the whole position there | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adark-pool-liquidation%22%20in%3Abody) |
| `thm:davis-norman` Davis-Norman: the no-transaction wedge | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adavis-norman%22%20in%3Abody) |
| `thm:de-vylder-goovaerts` Equalised claims and the finite-time ruin probability | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ade-vylder-goovaerts%22%20in%3Abody) |
| `thm:deductible-optimal` Arrow's theorem: a deductible is the best contract for its price | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adeductible-optimal%22%20in%3Abody) |
| `thm:default-clustering-limit` Law of large numbers for defaults with contagion (Giesecke-Spiliopoulos-Sowers) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adefault-clustering-limit%22%20in%3Abody) |
| `thm:default-density` The conditional density approach: before and after default | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adefault-density%22%20in%3Abody) |
| `thm:deflator-without-numeraire` Supermartingale deflators without a numéraire | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adeflator-without-numeraire%22%20in%3Abody) |
| `thm:delayed-feedback-positivity` Positivity of delayed linear-feedback trading | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelayed-feedback-positivity%22%20in%3Abody) |
| `thm:delbaen-haezendonck` The equivalent measures that keep a compound Poisson process (Delbaen–Haezendonck) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adelbaen-haezendonck%22%20in%3Abody) |
| `thm:differential-rates-pricing` Pricing when the borrowing rate exceeds the lending rate | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adifferential-rates-pricing%22%20in%3Abody) |
| `thm:diffusion-stopping-concave-majorant` Discounted stopping of a diffusion: the smallest concave majorant | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiffusion-stopping-concave-majorant%22%20in%3Abody) |
| `thm:discounted-square-root-pathwise-uniqueness` Pathwise uniqueness for Filipović's discounted square-root model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscounted-square-root-pathwise-uniqueness%22%20in%3Abody) |
| `thm:discrete-hedging-error-rate` The exact rate of the discrete hedging error: calls and digitals | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-hedging-error-rate%22%20in%3Abody) |
| `thm:discrete-utility-maximisation` Utility maximisation in discrete time on any probability space | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-utility-maximisation%22%20in%3Abody) |
| `thm:discrete-variance-swap-strike` The strike of a discretely sampled variance swap | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adiscrete-variance-swap-strike%22%20in%3Abody) |
| `thm:dividend-barrier-brownian` De Finetti's problem for a Brownian surplus: a barrier is optimal | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-barrier-brownian%22%20in%3Abody) |
| `thm:dividend-barrier-levy` When a barrier is optimal for a surplus with claims | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-barrier-levy%22%20in%3Abody) |
| `thm:dividend-capital-injection` When it pays to save the company: dividends with capital injections | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-capital-injection%22%20in%3Abody) |
| `thm:dividend-finite-horizon` Dividends over a finite horizon: the barrier moves and the derivative of the value is a stopping value | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-finite-horizon%22%20in%3Abody) |
| `thm:dividend-ratcheting` Dividends that may never be cut | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-ratcheting%22%20in%3Abody) |
| `thm:dividend-value-viscosity` The value of the dividend problem as the smallest supersolution | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adividend-value-viscosity%22%20in%3Abody) |
| `thm:drawdown-constraint` Long-run growth under a drawdown constraint (Grossman-Zhou) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adrawdown-constraint%22%20in%3Abody) |
| `thm:dual-dividend-barrier-optimality` Barrier strategies with a surplus-dependent cost in the dual model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adual-dividend-barrier-optimality%22%20in%3Abody) |
| `thm:dupire-local-vol` Dupire local volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adupire-local-vol%22%20in%3Abody) |
| `thm:dynamic-programming-measurable-selection` The dynamic programming principle by measurable selection | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-programming-measurable-selection%22%20in%3Abody) |
| `thm:dynamic-risk-consistency` Time consistency of dynamic convex risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynamic-risk-consistency%22%20in%3Abody) |
| `thm:dynkin-game-value` The Dynkin stopping game has a value and a saddle point | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Adynkin-game-value%22%20in%3Abody) |
| `thm:efficient-coupling-gbm` Efficient couplings of geometric Brownian motions with positive relative drift | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aefficient-coupling-gbm%22%20in%3Abody) |
| `thm:eigen-measure-robust-class` The eigenfunction measure and the robust class | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aeigen-measure-robust-class%22%20in%3Abody) |
| `thm:eisenberg-noe-clearing` Clearing payments in a network of liabilities (Eisenberg-Noe, Rogers-Veraart) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aeisenberg-noe-clearing%22%20in%3Abody) |
| `thm:elliptic-planar-martingale-hits-points` A uniformly elliptic planar martingale can hit a given point | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aelliptic-planar-martingale-hits-points%22%20in%3Abody) |
| `thm:entropic-risk-sharing` Entropic agents share risk in proportion to their tolerance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropic-risk-sharing%22%20in%3Abody) |
| `thm:entropy-ball-worst-case` The worst expected loss over a relative-entropy ball | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropy-ball-worst-case%22%20in%3Abody) |
| `thm:entropy-volatile-arbitrage-horizon` Critical horizon in entropy-volatile markets | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aentropy-volatile-arbitrage-horizon%22%20in%3Abody) |
| `thm:epstein-zin-merton` Merton's problem with Epstein–Zin utility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aepstein-zin-merton%22%20in%3Abody) |
| `thm:epstein-zin-utility` Existence and uniqueness of Epstein–Zin utility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aepstein-zin-utility%22%20in%3Abody) |
| `thm:euler-maruyama-rates` Strong and weak rates of the Euler-Maruyama scheme | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aeuler-maruyama-rates%22%20in%3Abody) |
| `thm:exact-credibility` Exact credibility for exponential families (Jewell) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexact-credibility%22%20in%3Abody) |
| `thm:exact-ruin-probability` The exact ruin probability, and when ruin is certain | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexact-ruin-probability%22%20in%3Abody) |
| `thm:excess-of-loss-optimal` Excess of loss is the optimal dynamic reinsurance for exponential utility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexcess-of-loss-optimal%22%20in%3Abody) |
| `thm:exchangeable-na-joint-mix` Exchangeable negatively associated joint mixes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexchangeable-na-joint-mix%22%20in%3Abody) |
| `thm:execution-general-book-shape` Optimal execution in a resilient order book of any shape | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexecution-general-book-shape%22%20in%3Abody) |
| `thm:execution-nonlinear-impact` Existence and uniqueness of the optimal trajectory under nonlinear temporary impact | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexecution-nonlinear-impact%22%20in%3Abody) |
| `thm:execution-time-varying-depth` Block-shaped book with depth and resilience that vary from date to date | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexecution-time-varying-depth%22%20in%3Abody) |
| `thm:execution-time-varying-resilience` Optimal execution when price impact and resilience vary in time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexecution-time-varying-resilience%22%20in%3Abody) |
| `thm:execution-with-price-drift` Almgren-Chriss execution when the price has a drift or carries a signal | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexecution-with-price-drift%22%20in%3Abody) |
| `thm:exogenous-flow-no-manipulation` With other people's order flow, no manipulation means the price is a martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexogenous-flow-no-manipulation%22%20in%3Abody) |
| `thm:expected-shortfall-contributions` The gradient of expected shortfall is the tail mean | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-shortfall-contributions%22%20in%3Abody) |
| `thm:expected-signature-moment-problem` Expected signature of stopped Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpected-signature-moment-problem%22%20in%3Abody) |
| `thm:expectile-dual-representation` The scenario densities of an expectile | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexpectile-dual-representation%22%20in%3Abody) |
| `thm:exponential-levy-ftap` No arbitrage in an exponential Lévy market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aexponential-levy-ftap%22%20in%3Abody) |
| `thm:extended-hjb-verification` Verification by the extended Hamilton–Jacobi–Bellman system | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aextended-hjb-verification%22%20in%3Abody) |
| `thm:facelift-superreplication` Superreplication with bounds on the hedge ratio: the facelift | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afacelift-superreplication%22%20in%3Abody) |
| `thm:fast-mean-reversion-price` Option prices under fast mean-reverting volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afast-mean-reversion-price%22%20in%3Abody) |
| `thm:fatou-dual-orlicz` When the Fatou property gives a dual representation on Orlicz spaces | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afatou-dual-orlicz%22%20in%3Abody) |
| `thm:fbm-friction-arbitrage` Arbitrage of the first kind under superlinear frictions | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afbm-friction-arbitrage%22%20in%3Abody) |
| `thm:feller-measure-density` Feller random measures with a density have square-integrable kernels | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afeller-measure-density%22%20in%3Abody) |
| `thm:finite-difference-scheme` Finite-difference schemes for the Black–Scholes equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-difference-scheme%22%20in%3Abody) |
| `thm:finite-horizon-arbitrage-limit` Long-horizon limit of the optimal arbitrage | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afinite-horizon-arbitrage-limit%22%20in%3Abody) |
| `thm:fisher-tippett-gnedenko` Limit laws of maxima and their domains of attraction | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afisher-tippett-gnedenko%22%20in%3Abody) |
| `thm:fixed-cost-buy-and-hold` With fixed transaction costs the cheapest superhedge is buy-and-hold | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afixed-cost-buy-and-hold%22%20in%3Abody) |
| `thm:folding-score-law-invariant` Long and short capital and the absolute value | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afolding-score-law-invariant%22%20in%3Abody) |
| `thm:follmer-measure` The Föllmer measure of a nonnegative local martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afollmer-measure%22%20in%3Abody) |
| `thm:follmer-schweizer-decomposition` The Föllmer–Schweizer decomposition and local risk minimisation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afollmer-schweizer-decomposition%22%20in%3Abody) |
| `thm:forward-mortality-drift` The drift condition of forward mortality | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aforward-mortality-drift%22%20in%3Abody) |
| `thm:fou-volatility-martingale` Martingality and moments under exponential Volterra volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afou-volatility-martingale%22%20in%3Abody) |
| `thm:four-factor-pdv-martingale` The stopped four-factor path-dependent volatility price is a martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afour-factor-pdv-martingale%22%20in%3Abody) |
| `thm:freidlin-wentzell` Freidlin–Wentzell large deviations for small noise | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afreidlin-wentzell%22%20in%3Abody) |
| `thm:functionally-generated-portfolios` Fernholz master formula | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afunctionally-generated-portfolios%22%20in%3Abody) |
| `thm:futures-forward-convexity` Futures–forward convexity adjustment for a term rate | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afutures-forward-convexity%22%20in%3Abody) |
| `thm:futures-price-expectation` The futures price is the pricing-measure expectation, and differs from the forward price by a covariance (Cox-Ingersoll-Ross) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Afutures-price-expectation%22%20in%3Abody) |
| `thm:g-expectation-risk-measure` Backward equations give time-consistent convex risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ag-expectation-risk-measure%22%20in%3Abody) |
| `thm:g-expectation-stopping` Optimal stopping under a nonlinear expectation is a reflected backward equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ag-expectation-stopping%22%20in%3Abody) |
| `thm:game-option-shortfall-hedge` Existence of shortfall-minimising hedges of game options | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agame-option-shortfall-hedge%22%20in%3Abody) |
| `thm:garch-stationarity` When GARCH(1,1) is stationary, and how heavy its tails are | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agarch-stationarity%22%20in%3Abody) |
| `thm:garleanu-pedersen` Dynamic trading with predictable returns: aim in front of the target (Gârleanu-Pedersen) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agarleanu-pedersen%22%20in%3Abody) |
| `thm:gartner-ellis` The Gärtner–Ellis theorem on the line | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agartner-ellis%22%20in%3Abody) |
| `thm:gaussian-mixture-projection-test` Projection test against a mixture of Gaussians | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-mixture-projection-test%22%20in%3Abody) |
| `thm:gaussian-volatility-exponential-moments` Exponential moments of the log price under superlinear Gaussian volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-volatility-exponential-moments%22%20in%3Abody) |
| `thm:gaussian-volatility-wing` Wing slope when the volatility is the modulus of a Gaussian process | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agaussian-volatility-wing%22%20in%3Abody) |
| `thm:generic-short-rate-dimension-two` A random generic short rate model has dimension two | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ageneric-short-rate-dimension-two%22%20in%3Abody) |
| `thm:glosten-milgrom-insider-equilibrium` The equilibrium with an insider in the continuous-time Glosten-Milgrom model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglosten-milgrom-insider-equilibrium%22%20in%3Abody) |
| `thm:glwb-bang-bang` Bang-bang withdrawals in a lifelong withdrawal guarantee (Azimzadeh–Forsyth) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aglwb-bang-bang%22%20in%3Abody) |
| `thm:goldie-implicit-renewal` The power tail of a perpetuity (Kesten-Goldie) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agoldie-implicit-renewal%22%20in%3Abody) |
| `thm:good-deal-bounds` Good-deal bounds with a nontraded factor | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agood-deal-bounds%22%20in%3Abody) |
| `thm:granger-representation` The Granger representation theorem of cointegration | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agranger-representation%22%20in%3Abody) |
| `thm:granular-portfolio` Capital is portfolio-invariant for a fine-grained one-factor portfolio (Gordy) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agranular-portfolio%22%20in%3Abody) |
| `thm:growth-optimal-minimal-time` The numéraire portfolio reaches a level fastest in market time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agrowth-optimal-minimal-time%22%20in%3Abody) |
| `thm:grs-test` The Gibbons-Ross-Shanken test | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Agrs-test%22%20in%3Abody) |
| `thm:habit-formation-reduction` Additive habits reduce to a time-separable problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahabit-formation-reduction%22%20in%3Abody) |
| `thm:haezendonck-goovaerts-distribution-lsc` Haezendonck–Goovaerts premia under convergence in distribution | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahaezendonck-goovaerts-distribution-lsc%22%20in%3Abody) |
| `thm:hawkes-covariance` The covariance of a stationary Hawkes process and the Wiener-Hopf equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahawkes-covariance%22%20in%3Abody) |
| `thm:hawkes-limit-theorems` Law of large numbers and central limit theorem for Hawkes counts | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahawkes-limit-theorems%22%20in%3Abody) |
| `thm:hawkes-nearly-unstable` Nearly unstable Hawkes processes tend to a CIR process (Jaisson-Rosenbaum) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahawkes-nearly-unstable%22%20in%3Abody) |
| `thm:hawkes-rough-heston-limit` Nearly unstable heavy-tailed Hawkes order flow tends to rough Heston | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahawkes-rough-heston-limit%22%20in%3Abody) |
| `thm:hazard-process-pricing` Pricing with a general default time: the hazard process | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahazard-process-pricing%22%20in%3Abody) |
| `thm:heston-market` Heston is a market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-market%22%20in%3Abody) |
| `thm:heston-moment-explosion` Moment explosion in the Heston model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aheston-moment-explosion%22%20in%3Abody) |
| `thm:hill-estimator` Consistency of Hill's estimator | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahill-estimator%22%20in%3Abody) |
| `thm:hjb-value-viscosity` The value function is the viscosity solution of its Hamilton–Jacobi–Bellman equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjb-value-viscosity%22%20in%3Abody) |
| `thm:hjm-musiela` HJM Musiela parametrization | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-musiela%22%20in%3Abody) |
| `thm:hjm-short-rate` HJM induces a short-rate model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjm-short-rate%22%20in%3Abody) |
| `thm:hjmm-existence` Existence of forward-rate models with state-dependent volatility (HJMM equation) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahjmm-existence%22%20in%3Abody) |
| `thm:holmstrom-milgrom-linear-contract` The optimal contract is linear (Holmström–Milgrom) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aholmstrom-milgrom-linear-contract%22%20in%3Abody) |
| `thm:homothetic-asymptotic-independence` Asymptotic independence of a shape set and its homothetic density | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahomothetic-asymptotic-independence%22%20in%3Abody) |
| `thm:honest-time-arbitrage` An insider who knows an honest time has arbitrage at it | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ahonest-time-arbitrage%22%20in%3Abody) |
| `thm:ibnr-marked-poisson` Incurred but not reported claims in a marked Poisson model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aibnr-marked-poisson%22%20in%3Abody) |
| `thm:immersion-hypothesis` Immersion: the three forms of the (H)-hypothesis | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimmersion-hypothesis%22%20in%3Abody) |
| `thm:impact-game-continuous-time` In continuous time the impact game has an equilibrium only at one level of the transaction cost | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimpact-game-continuous-time%22%20in%3Abody) |
| `thm:impact-game-critical-cost` Critical transaction cost in the two-trader impact game | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimpact-game-critical-cost%22%20in%3Abody) |
| `thm:impact-game-equilibrium` Two traders under the same transient impact: the unique Nash equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimpact-game-equilibrium%22%20in%3Abody) |
| `thm:implied-vol-price-asymptotics` Implied volatility from the decay of the option price | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aimplied-vol-price-asymptotics%22%20in%3Abody) |
| `thm:incomplete-information-intensity` Incomplete information gives a default intensity (Duffie-Lando) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aincomplete-information-intensity%22%20in%3Abody) |
| `thm:increasing-convex-representation` Increasing convex functionals continuous from above are suprema of integrals | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aincreasing-convex-representation%22%20in%3Abody) |
| `thm:indifference-price-independent-risk` Indifference price of a liability with independent insurance risk (Becherer) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aindifference-price-independent-risk%22%20in%3Abody) |
| `thm:indifference-price-nontraded-asset` The exponential indifference price of a claim on a nontraded factor | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aindifference-price-nontraded-asset%22%20in%3Abody) |
| `thm:inf-convolution-penalty` The inf-convolution of convex risk measures adds the penalties | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainf-convolution-penalty%22%20in%3Abody) |
| `thm:infinite-horizon-impact-equilibrium` Infinite-horizon impact equilibria and the critical cost | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainfinite-horizon-impact-equilibrium%22%20in%3Abody) |
| `thm:innovation-brownian-motion` The innovation of a noisy observation is a Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainnovation-brownian-motion%22%20in%3Abody) |
| `thm:insider-competition-necessary` Competition among insiders and existence of an order-book equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainsider-competition-necessary%22%20in%3Abody) |
| `thm:insider-log-utility` An insider with logarithmic utility gains the mutual information | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainsider-log-utility%22%20in%3Abody) |
| `thm:integrable-trade-decomposition` Integrable decomposition of claims under transaction costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aintegrable-trade-decomposition%22%20in%3Abody) |
| `thm:invariant-copula-singular` Singular copulas invariant under lower-tail conditioning | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ainvariant-copula-singular%22%20in%3Abody) |
| `thm:irreversible-investment-base-capacity` Invest just enough to keep capacity above the running maximum of a base capacity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Airreversible-investment-base-capacity%22%20in%3Abody) |
| `thm:irreversible-investment-first-order` First-order conditions for irreversible investment | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Airreversible-investment-first-order%22%20in%3Abody) |
| `thm:iterated-integrals-stochastic-exponential` Iterated integrals of a semimartingale sum to its stochastic exponential | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aiterated-integrals-stochastic-exponential%22%20in%3Abody) |
| `thm:ito-integral-horizon-free` The Itô integral of a continuous integrand on every horizon at once | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-integral-horizon-free%22%20in%3Abody) |
| `thm:ito-market-fundamental-theorems` No arbitrage and completeness of an Itô market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aito-market-fundamental-theorems%22%20in%3Abody) |
| `thm:jacobi-negative-moments` Negative moments in the Jacobi model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajacobi-negative-moments%22%20in%3Abody) |
| `thm:jacod-initial-enlargement` Initial enlargement of a Brownian filtration under Jacod's condition | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajacod-initial-enlargement%22%20in%3Abody) |
| `thm:jarrow-yildirim-index-sde` Jarrow–Yildirim level-index and forward-index dynamics on a common filtration | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajarrow-yildirim-index-sde%22%20in%3Abody) |
| `thm:jeulin-progressive-enlargement` Semimartingales in a progressively enlarged filtration (Jeulin) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ajeulin-progressive-enlargement%22%20in%3Abody) |
| `thm:kalman-bucy-drift-filter` The Kalman–Bucy filter of a Gaussian drift | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akalman-bucy-drift-filter%22%20in%3Abody) |
| `thm:kim-omberg` Portfolio choice with a mean-reverting price of risk (Kim-Omberg) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akim-omberg%22%20in%3Abody) |
| `thm:kou-jump-diffusion` Kou double-exponential jump-diffusion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akou-jump-diffusion%22%20in%3Abody) |
| `thm:kusuoka` Kusuoka representation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akusuoka%22%20in%3Abody) |
| `thm:kyle-continuous-limit` Kyle's sequential auctions tend to the continuous equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-continuous-limit%22%20in%3Abody) |
| `thm:kyle-dynamic-information` Kyle-Back equilibrium with a signal that arrives over time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-dynamic-information%22%20in%3Abody) |
| `thm:kyle-multiasset-depth-martingale` Martingale property of the dual market depth | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-multiasset-depth-martingale%22%20in%3Abody) |
| `thm:kyle-random-horizon` The Kyle model with an announcement at a random time (Back-Baruch) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-random-horizon%22%20in%3Abody) |
| `thm:kyle-several-insiders` Kyle's auction with several informed traders | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Akyle-several-insiders%22%20in%3Abody) |
| `thm:large-market-contiguity` Asymptotic arbitrage in large markets and contiguity (Kabanov–Kramkov) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-market-contiguity%22%20in%3Abody) |
| `thm:large-market-ftap` Fundamental theorem for infinitely many assets (Cuchiero–Klein–Teichmann) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-market-ftap%22%20in%3Abody) |
| `thm:large-position-indifference-price` Large positions when the market becomes complete | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alarge-position-indifference-price%22%20in%3Abody) |
| `thm:law-invariant-fatou` Law-invariant convex risk measures have the Fatou property | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-invariant-fatou%22%20in%3Abody) |
| `thm:law-invariant-fatou-dual` Fatou property and weak lower semicontinuity under law invariance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-invariant-fatou-dual%22%20in%3Abody) |
| `thm:law-invariant-lp-continuity` Law-invariant convex risk measures on L^p are continuous in the Wasserstein sense | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alaw-invariant-lp-continuity%22%20in%3Abody) |
| `thm:least-ruin-diffusion` The least ruin probability of a controlled diffusion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aleast-ruin-diffusion%22%20in%3Abody) |
| `thm:least-ruin-investment` The least ruin probability of an insurer who invests | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aleast-ruin-investment%22%20in%3Abody) |
| `thm:lebesgue-property` The Lebesgue property and uniformly integrable penalty levels | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alebesgue-property%22%20in%3Abody) |
| `thm:levy-perpetual-stopping` Perpetual call under a Lévy process: exercise level from the running maximum | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alevy-perpetual-stopping%22%20in%3Abody) |
| `thm:life-table-fractional-ages` Life tables at fractional ages | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alife-table-fractional-ages%22%20in%3Abody) |
| `thm:lifetime-ruin-investment` The least probability of lifetime ruin (Young) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alifetime-ruin-investment%22%20in%3Abody) |
| `thm:limit-market-order-split` How much to send as a market order: the best split is a quantile | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alimit-market-order-split%22%20in%3Abody) |
| `thm:linear-quadratic-multiplicative-noise` Linear-quadratic control with multiplicative noise | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alinear-quadratic-multiplicative-noise%22%20in%3Abody) |
| `thm:liquidation-limit-orders` Selling a block with limit orders: the value in closed form | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aliquidation-limit-orders%22%20in%3Abody) |
| `thm:liquidation-singular-bsde` Optimal liquidation with random costs: the value is Y x², where Y explodes at the end | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aliquidation-singular-bsde%22%20in%3Abody) |
| `thm:liquidation-unknown-drift` Selling an asset whose drift is unknown | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aliquidation-unknown-drift%22%20in%3Abody) |
| `thm:liquidation-value-decreasing-volatility` Volatility and the value of selling under drift uncertainty | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aliquidation-value-decreasing-volatility%22%20in%3Abody) |
| `thm:log-optimal-numeraire` Log-optimal portfolio is the numéraire in continuous time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-optimal-numeraire%22%20in%3Abody) |
| `thm:log-utility-partial-information` The log-optimal portfolio when the drift is not observed | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alog-utility-partial-information%22%20in%3Abody) |
| `thm:lognormal-mixture-dynamics` A local volatility whose marginals are lognormal mixtures (Brigo-Mercurio) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alognormal-mixture-dynamics%22%20in%3Abody) |
| `thm:long-maturity-smile` The limit of the smile at large maturity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Along-maturity-smile%22%20in%3Abody) |
| `thm:long-only-arbitrage-exclusion` Excluding arbitrage without borrowing or short selling | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Along-only-arbitrage-exclusion%22%20in%3Abody) |
| `thm:long-rates-never-fall` Long zero-coupon rates never fall (Dybvig-Ingersoll-Ross) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Along-rates-never-fall%22%20in%3Abody) |
| `thm:long-run-outperformance` The best probability of beating a growth rate in the long run | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Along-run-outperformance%22%20in%3Abody) |
| `thm:long-run-power-utility` Long-run power utility through the ergodic HJB equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Along-run-power-utility%22%20in%3Abody) |
| `thm:long-term-factorisation` Permanent and transitory parts of a discount factor | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Along-term-factorisation%22%20in%3Abody) |
| `thm:longstaff-schwartz` Longstaff–Schwartz regression for American options | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alongstaff-schwartz%22%20in%3Abody) |
| `thm:lookback-adjuster-superhedging` Model-free price of an American claim on the running maximum | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alookback-adjuster-superhedging%22%20in%3Abody) |
| `thm:lower-snell-envelope` Stopping under ambiguity: the lower Snell envelope | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alower-snell-envelope%22%20in%3Abody) |
| `thm:lq-open-loop-equilibrium` Open-loop equilibria of time-inconsistent linear-quadratic control | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alq-open-loop-equilibrium%22%20in%3Abody) |
| `thm:lsv-calibrated-uniqueness` Uniqueness of the calibrated LSV model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alsv-calibrated-uniqueness%22%20in%3Abody) |
| `thm:lucas-tree` Asset prices in an exchange economy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Alucas-tree%22%20in%3Abody) |
| `thm:m-stable-time-consistency` A coherent risk measure is time consistent exactly when its densities are m-stable | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Am-stable-time-consistency%22%20in%3Abody) |
| `thm:mack-reserve-error` The error of the chain-ladder reserve | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amack-reserve-error%22%20in%3Abody) |
| `thm:marchenko-pastur-limit` The Marchenko-Pastur theorem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarchenko-pastur-limit%22%20in%3Abody) |
| `thm:market-making-general-intensity` The inventory-bounded market maker with general fill intensities | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-making-general-intensity%22%20in%3Abody) |
| `thm:market-making-stationary-quotes` The stationary quotes of the Avellaneda-Stoikov market maker | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarket-making-stationary-quotes%22%20in%3Abody) |
| `thm:markov-risk-dynamic-programming` Dynamic programming for nested Markov risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amarkov-risk-dynamic-programming%22%20in%3Abody) |
| `thm:martingale-schrodinger-potentials` Integrable potentials of the martingale Schrödinger bridge | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amartingale-schrodinger-potentials%22%20in%3Abody) |
| `thm:matrix-reverse-holder-fails` No reverse Hölder inequality for matrix stochastic exponentials with BMO coefficients | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amatrix-reverse-holder-fails%22%20in%3Abody) |
| `thm:maxmin-no-trade` A maxmin investor stays out exactly when a prior prices the asset fairly (Dow–Werlang) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amaxmin-no-trade%22%20in%3Abody) |
| `thm:mean-field-additive-noise` Uniqueness for Brownian mean-field equations with drift E h(X_t) and unbounded h | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amean-field-additive-noise%22%20in%3Abody) |
| `thm:mean-variance-cone` Mean-variance selection with holdings in a cone | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amean-variance-cone%22%20in%3Abody) |
| `thm:mean-variance-continuous` Continuous-time mean-variance selection (Zhou-Li) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amean-variance-continuous%22%20in%3Abody) |
| `thm:mean-variance-equilibrium` The equilibrium mean-variance strategy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amean-variance-equilibrium%22%20in%3Abody) |
| `thm:mean-variance-no-bankruptcy` Mean-variance selection without bankruptcy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amean-variance-no-bankruptcy%22%20in%3Abody) |
| `thm:merton-consumption` Merton's consumption and investment problem on an infinite horizon | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-consumption%22%20in%3Abody) |
| `thm:merton-dual-heat-equation` In a complete market the inverse marginal value solves the heat equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-dual-heat-equation%22%20in%3Abody) |
| `thm:merton-jump-diffusion` Merton's problem with jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-jump-diffusion%22%20in%3Abody) |
| `thm:merton-life-insurance` Optimal consumption, investment and life insurance (Richard, Pliska–Ye) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-life-insurance%22%20in%3Abody) |
| `thm:merton-pide` Merton PIDE | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-pide%22%20in%3Abody) |
| `thm:merton-risk-constraint` A risk constraint scales down the Merton proportion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amerton-risk-constraint%22%20in%3Abody) |
| `thm:monotone-convex-continuity` Monotone convex functionals on Banach lattices are continuous and subdifferentiable | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amonotone-convex-continuity%22%20in%3Abody) |
| `thm:monotone-mean-variance` Monotone mean-variance preferences | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amonotone-mean-variance%22%20in%3Abody) |
| `thm:moving-average-roughness-and-memory` A Gaussian moving average can be rough at short lags and long memory at long lags | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amoving-average-roughness-and-memory%22%20in%3Abody) |
| `thm:multi-curve-drift-condition` Drift and consistency conditions with several curves (multiplicative spreads) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amulti-curve-drift-condition%22%20in%3Abody) |
| `thm:multiasset-breeden-litzenberger` The joint law of several assets from multi-asset option prices | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultiasset-breeden-litzenberger%22%20in%3Abody) |
| `thm:multidimensional-dividend-boundary` Optimal dividends of several insurers on the free boundary | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultidimensional-dividend-boundary%22%20in%3Abody) |
| `thm:multiperiod-crra-consumption` Consumption and investment over several periods with power utility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultiperiod-crra-consumption%22%20in%3Abody) |
| `thm:multiple-stopping-dual` Martingale dual for several exercise rights | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultiple-stopping-dual%22%20in%3Abody) |
| `thm:multiple-stopping-snell` Several exercise rights: iterated Snell envelopes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultiple-stopping-snell%22%20in%3Abody) |
| `thm:multiplicative-impact-liquidation` Liquidation with multiplicative transient impact: the free boundary in closed form | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultiplicative-impact-liquidation%22%20in%3Abody) |
| `thm:multiportfolio-time-consistency` Multi-portfolio time consistency of set-valued risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amultiportfolio-time-consistency%22%20in%3Abody) |
| `thm:mutual-fund-numeraire` A mutual fund theorem: one fund replicates what every investor wants | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Amutual-fund-numeraire%22%20in%3Abody) |
| `thm:natural-tontine-equitable-unique` Uniqueness of the equitable prices of the natural mixed-cohort tontine | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anatural-tontine-equitable-unique%22%20in%3Abody) |
| `thm:nelson-siegel-inconsistent` No arbitrage-free model keeps the curve in the Nelson-Siegel family (Filipović) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anelson-siegel-inconsistent%22%20in%3Abody) |
| `thm:no-arbitrage-before-random-time-discrete` No arbitrage before a random time in discrete time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ano-arbitrage-before-random-time-discrete%22%20in%3Abody) |
| `thm:no-increasing-profit` No increasing profit: the drift lies in the range of the volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ano-increasing-profit%22%20in%3Abody) |
| `thm:no-trade-region-long-run` The no-trade region of long-run growth and its width at small costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ano-trade-region-long-run%22%20in%3Abody) |
| `thm:non-concave-utility-concavification` A non-concave utility and its concave envelope give the same optimal payoff | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anon-concave-utility-concavification%22%20in%3Abody) |
| `thm:non-exponential-discounting-merton` Merton's problem with non-exponential discounting: the equilibrium strategy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anon-exponential-discounting-merton%22%20in%3Abody) |
| `thm:nontradable-numeraire-completeness` Completeness from a non-tradable numéraire | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anontradable-numeraire-completeness%22%20in%3Abody) |
| `thm:norm-inequalities-complete-mixability` Norm inequalities and complete mixability | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anorm-inequalities-complete-mixability%22%20in%3Abody) |
| `thm:novikov-density-martingale` The Novikov density process is a martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anovikov-density-martingale%22%20in%3Abody) |
| `thm:numeraire-portfolio-existence` The numéraire portfolio exists exactly under NUPBR | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anumeraire-portfolio-existence%22%20in%3Abody) |
| `thm:nupbr-before-random-time` NUPBR survives an insider who knows a random time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anupbr-before-random-time%22%20in%3Abody) |
| `thm:nupbr-sigma-martingale-deflator` No arbitrage of the first kind is the existence of a deflator | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Anupbr-sigma-martingale-deflator%22%20in%3Abody) |
| `thm:obizhaeva-wang` Obizhaeva-Wang: the optimal schedule under exponential resilience | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aobizhaeva-wang%22%20in%3Abody) |
| `thm:opportunity-process` The opportunity process of power utility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aopportunity-process%22%20in%3Abody) |
| `thm:optimal-relative-arbitrage` Optimal relative arbitrage against the market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptimal-relative-arbitrage%22%20in%3Abody) |
| `thm:optimal-relative-arbitrage-eigenvalue-bound` The eigenvalue ceiling in the relative arbitrage problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptimal-relative-arbitrage-eigenvalue-bound%22%20in%3Abody) |
| `thm:optimal-switching` Optimal switching is a system of reflected backward equations | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptimal-switching%22%20in%3Abody) |
| `thm:optimal-tontine` The optimal annuity is level and the optimal tontine is not (Milevsky–Salisbury) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptimal-tontine%22%20in%3Abody) |
| `thm:optimized-certainty-equivalent` The optimized certainty equivalent and its divergence penalty | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoptimized-certainty-equivalent%22%20in%3Abody) |
| `thm:option-price-decomposition` Decomposition of a stochastic volatility price (Alòs) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aoption-price-decomposition%22%20in%3Abody) |
| `thm:order-book-ergodicity` A limit order book with bounded inflow and draining long queues is ergodic | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aorder-book-ergodicity%22%20in%3Abody) |
| `thm:order-book-price-thresholds` Price thresholds in a random limit order book | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aorder-book-price-thresholds%22%20in%3Abody) |
| `thm:order-book-stationary-depth` The stationary depth of a book with market orders and cancellations | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aorder-book-stationary-depth%22%20in%3Abody) |
| `thm:order-book-up-move` The probability that the next price move is up (Cont-de Larrard) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aorder-book-up-move%22%20in%3Abody) |
| `thm:order-queue-fluid-limit` The fluid limit of the best queues and of the place of an order in its queue | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aorder-queue-fluid-limit%22%20in%3Abody) |
| `thm:osband-principle` Osband's principle for consistent scores | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aosband-principle%22%20in%3Abody) |
| `thm:ou-optimal-entry-exit` When to buy and when to sell a mean-reverting spread | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aou-optimal-entry-exit%22%20in%3Abody) |
| `thm:pareto-risk-sharing` Borch's theorem: efficient risk sharing | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apareto-risk-sharing%22%20in%3Abody) |
| `thm:pareto-var-superadditivity` Value-at-Risk of independent infinite-mean Pareto losses | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apareto-var-superadditivity%22%20in%3Abody) |
| `thm:pareto-weighted-sum-riskmetrics` Pareto allocations and weighted-sum optima | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apareto-weighted-sum-riskmetrics%22%20in%3Abody) |
| `thm:pathwise-superhedging-duality` Pathwise superhedging duality for continuous price paths | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apathwise-superhedging-duality%22%20in%3Abody) |
| `thm:pelve-determines-tail` The PELVE curve and the tail | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apelve-determines-tail%22%20in%3Abody) |
| `thm:permanent-impact-linear` Without price manipulation permanent impact is linear (Huberman-Stanzl) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apermanent-impact-linear%22%20in%3Abody) |
| `thm:perpetual-game-call` The perpetual cancellable call | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aperpetual-game-call%22%20in%3Abody) |
| `thm:pickands-balkema-de-haan` Excesses over high thresholds are generalized Pareto | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apickands-balkema-de-haan%22%20in%3Abody) |
| `thm:plug-in-portfolio-loss` What estimation error costs a mean-variance investor | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aplug-in-portfolio-loss%22%20in%3Abody) |
| `thm:plug-in-rate-q-regular` The optimal rate of the plug-in estimator | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aplug-in-rate-q-regular%22%20in%3Abody) |
| `thm:pointwise-ftap` Model-free fundamental theorem: no one-point arbitrage | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apointwise-ftap%22%20in%3Abody) |
| `thm:pointwise-superhedging-duality` Superhedging duality without a reference measure | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apointwise-superhedging-duality%22%20in%3Abody) |
| `thm:portfolio-turnpike` The portfolio turnpike | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aportfolio-turnpike%22%20in%3Abody) |
| `thm:positive-rates-potential` Non-negative interest rates are potentials (Rogers, Flesaker-Hughston) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apositive-rates-potential%22%20in%3Abody) |
| `thm:positive-stable-super-cauchy` Which positive stable laws are super-Cauchy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apositive-stable-super-cauchy%22%20in%3Abody) |
| `thm:power-law-propagator-manipulation` Price manipulation with power-law impact and decay | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apower-law-propagator-manipulation%22%20in%3Abody) |
| `thm:power-utility-constraints` Power and log utility with trading constraints (Hu-Imkeller-Müller) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apower-utility-constraints%22%20in%3Abody) |
| `thm:power-utility-distortion` Power utility with one stochastic factor: the distortion transformation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apower-utility-distortion%22%20in%3Abody) |
| `thm:power-utility-value-derivative` The derivative of the power utility value in the market price of risk | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apower-utility-value-derivative%22%20in%3Abody) |
| `thm:price-limit-markov-renewal` The price moved by a Markov chain of queue depletions tends to a Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aprice-limit-markov-renewal%22%20in%3Abody) |
| `thm:pricing-equation-uniqueness` The pricing equation has one solution exactly when the price is a true martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apricing-equation-uniqueness%22%20in%3Abody) |
| `thm:process-risk-single-process` Continuity in probability and a single discounting process | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aprocess-risk-single-process%22%20in%3Abody) |
| `thm:progressive-insider-viability` Viability of an insider with progressive advance information | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aprogressive-insider-viability%22%20in%3Abody) |
| `thm:proportional-impact-liquidation` When price impact is proportional to the price, a risk-neutral seller sells at one constant rate | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aproportional-impact-liquidation%22%20in%3Abody) |
| `thm:prospect-theory-discrete-well-posedness` Well-posedness of behavioural portfolio choice in discrete time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aprospect-theory-discrete-well-posedness%22%20in%3Abody) |
| `thm:prospect-theory-optimal-portfolio` The optimal payoff of a prospect-theory investor in a complete market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aprospect-theory-optimal-portfolio%22%20in%3Abody) |
| `thm:prospect-theory-well-posedness` When a prospect-theory portfolio problem has a finite value | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aprospect-theory-well-posedness%22%20in%3Abody) |
| `thm:pure-hybrid-curve-convexity` Convexity of the capital distribution curve in the pure hybrid market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Apure-hybrid-curve-convexity%22%20in%3Abody) |
| `thm:quantile-efficient-hedging` Quantile hedging and efficient hedging in a complete market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-efficient-hedging%22%20in%3Abody) |
| `thm:quantile-formulation` Optimal wealth through quantiles: cheapest payoffs and rank-dependent utility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-formulation%22%20in%3Abody) |
| `thm:quantile-mixture-aggregation` Quantile mixtures and aggregation sets | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-mixture-aggregation%22%20in%3Abody) |
| `thm:quantile-risk-sharing` Risk sharing with range value at risk | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquantile-risk-sharing%22%20in%3Abody) |
| `thm:quasi-ou-log-moment-existence` Stationary solutions of the Langevin equation when the noise has only finite log-moments | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquasi-ou-log-moment-existence%22%20in%3Abody) |
| `thm:quasiconvex-risk-representation` Dual representation of quasiconvex risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aquasiconvex-risk-representation%22%20in%3Abody) |
| `thm:queue-depletion-time` The time until a best quote is exhausted | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aqueue-depletion-time%22%20in%3Abody) |
| `thm:radner-uniqueness-cara` Uniqueness of incomplete exponential-utility equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aradner-uniqueness-cara%22%20in%3Abody) |
| `thm:rank-diffusion-strong-after-triple-collision` Strong solutions after a triple collision | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arank-diffusion-strong-after-triple-collision%22%20in%3Abody) |
| `thm:rank-volatility-stabilized-uniqueness` Uniqueness in law for rank volatility stabilized models | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arank-volatility-stabilized-uniqueness%22%20in%3Abody) |
| `thm:realised-variance-clt` The central limit theorem of realised variance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arealised-variance-clt%22%20in%3Abody) |
| `thm:realised-variance-two-scales` Two time scales under microstructure noise | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arealised-variance-two-scales%22%20in%3Abody) |
| `thm:realized-variance-order-asymmetric` Realized variance order under asymmetric jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arealized-variance-order-asymmetric%22%20in%3Abody) |
| `thm:reflected-bsde` Reflected backward equations: existence, uniqueness and the link with optimal stopping | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflected-bsde%22%20in%3Abody) |
| `thm:reflected-sde-solution` Reflected SDEs: existence and uniqueness | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areflected-sde-solution%22%20in%3Abody) |
| `thm:reinsurance-layers` Optimal reinsurance under distortion risk measures, layer by layer | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areinsurance-layers%22%20in%3Abody) |
| `thm:relative-arbitrage-volatility` Enough volatility beats the market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arelative-arbitrage-volatility%22%20in%3Abody) |
| `thm:relative-performance-equilibrium` Nash equilibrium of investors who care about relative wealth | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arelative-performance-equilibrium%22%20in%3Abody) |
| `thm:replicating-market-makers` Every concave homogeneous payoff is a market maker | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Areplicating-market-makers%22%20in%3Abody) |
| `thm:risk-deviation-correspondence` Averse risk measures and deviation measures are in bijection | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-deviation-correspondence%22%20in%3Abody) |
| `thm:risk-indifference-price-bounds` Risk indifference prices lie between the hedging prices | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-indifference-price-bounds%22%20in%3Abody) |
| `thm:risk-minimising-payment-processes` Risk-minimising hedging of insurance payment processes (Møller) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-minimising-payment-processes%22%20in%3Abody) |
| `thm:risk-sharing-game-uniqueness` Uniqueness of the risk-sharing equilibrium with three or more participants | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arisk-sharing-game-uniqueness%22%20in%3Abody) |
| `thm:robust-american-irregular-duality` Robust American hedging with irregular payoffs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-american-irregular-duality%22%20in%3Abody) |
| `thm:robust-asymptotic-growth` Robust growth-optimal investment through the principal eigenfunction | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-asymptotic-growth%22%20in%3Abody) |
| `thm:robust-discrete-utility-maximisation` An optimal strategy exists for robust utility in discrete time | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-discrete-utility-maximisation%22%20in%3Abody) |
| `thm:robust-ftap-nondominated` Fundamental theorem and superhedging under a set of priors (Bouchard-Nutz) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-ftap-nondominated%22%20in%3Abody) |
| `thm:robust-merton-saddle-point` Merton's problem with uncertain drift and volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arobust-merton-saddle-point%22%20in%3Abody) |
| `thm:root-rost-variance-bound` Root's barrier and the lower bound on variance options (Rost) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aroot-rost-variance-bound%22%20in%3Abody) |
| `thm:rough-bergomi-moments` Moments of the rough Bergomi price under positive correlation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-bergomi-moments%22%20in%3Abody) |
| `thm:rough-heston-cf` The characteristic function of rough Heston | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-heston-cf%22%20in%3Abody) |
| `thm:rough-heston-pathwise-uniqueness` Rough-Heston pathwise uniqueness | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-heston-pathwise-uniqueness%22%20in%3Abody) |
| `thm:rough-lognormal-positivity` Strict positivity of rough log-normal volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-lognormal-positivity%22%20in%3Abody) |
| `thm:rough-lognormal-strict-local` Positive correlation beyond the damping gives a strict local martingale | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-lognormal-strict-local%22%20in%3Abody) |
| `thm:rough-volatility-short-time-ldp` Short-time large deviations for Volterra volatility | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Arough-volatility-short-time-ldp%22%20in%3Abody) |
| `thm:ruin-diffusion-approximation` The diffusion approximation of the ruin probability, with a rate | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aruin-diffusion-approximation%22%20in%3Abody) |
| `thm:ruin-interest-reinsurance` Ruin with interest and reinsurance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aruin-interest-reinsurance%22%20in%3Abody) |
| `thm:ruin-risky-investment` Ruin when the reserve is in a risky asset | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aruin-risky-investment%22%20in%3Abody) |
| `thm:sabr-hagan` SABR at-the-money implied volatility at small maturity | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-hagan%22%20in%3Abody) |
| `thm:sabr-mass-at-zero` The mass at zero of uncorrelated SABR | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asabr-mass-at-zero%22%20in%3Abody) |
| `thm:scale-function-exit` Exit from an interval and ruin through the scale function | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ascale-function-exit%22%20in%3Abody) |
| `thm:scenario-pooling-equivalence` Pooling of the whole asset pool and of its senior tranches | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ascenario-pooling-equivalence%22%20in%3Abody) |
| `thm:schmeidler-representation` Comonotonic additive functionals are Choquet integrals | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aschmeidler-representation%22%20in%3Abody) |
| `thm:sde-lpq-weak-nonuniqueness` Weak uniqueness fails for SDEs with drift in L_{p,q}, d/p + 1/q = 1 | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asde-lpq-weak-nonuniqueness%22%20in%3Abody) |
| `thm:semistatic-ftap` Semistatic FTAP with entropy | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asemistatic-ftap%22%20in%3Abody) |
| `thm:set-valued-risk-duality` Dual representation of set-valued convex risk measures | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aset-valued-risk-duality%22%20in%3Abody) |
| `thm:shadow-price-continuous` Shadow prices for continuous price processes | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashadow-price-continuous%22%20in%3Abody) |
| `thm:shepp-stopping-rule` Shepp's square-root stopping rule | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashepp-stopping-rule%22%20in%3Abody) |
| `thm:short-horizon-relative-arbitrage` One market weight with enough variation gives relative arbitrage over every horizon | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-horizon-relative-arbitrage%22%20in%3Abody) |
| `thm:short-maturity-atm-skew` Short-maturity skew of order t^(H−1/2) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-maturity-atm-skew%22%20in%3Abody) |
| `thm:short-maturity-harmonic-mean` Short-maturity implied volatility in local volatility (Berestycki-Busca-Florent) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-maturity-harmonic-mean%22%20in%3Abody) |
| `thm:short-maturity-levy-jumps` Short-maturity out-of-the-money prices with jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-maturity-levy-jumps%22%20in%3Abody) |
| `thm:short-maturity-stochastic-vol` Short-maturity implied volatility in a stochastic volatility model is a distance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-maturity-stochastic-vol%22%20in%3Abody) |
| `thm:short-sale-ftap` Fundamental theorem and superhedging under a short-sale ban | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-sale-ftap%22%20in%3Abody) |
| `thm:short-sale-ftap-discrete` No arbitrage without short sales, finite states | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashort-sale-ftap-discrete%22%20in%3Abody) |
| `thm:shortfall-risk-penalty` The least penalty of shortfall risk | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashortfall-risk-penalty%22%20in%3Abody) |
| `thm:shout-floor-value` The shout floor is the at-the-money put when r ≤ q | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashout-floor-value%22%20in%3Abody) |
| `thm:shout-put-boundary-monotone` Monotonicity of the shouting boundary of the shout put | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ashout-put-boundary-monotone%22%20in%3Abody) |
| `thm:siegel-paradox` Siegel's paradox | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asiegel-paradox%22%20in%3Abody) |
| `thm:signature-length-conjecture` Signature asymptotics recover the length of a tree-reduced path | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asignature-length-conjecture%22%20in%3Abody) |
| `thm:simple-strategy-arbitrage` No arbitrage with finitely many trades: two-way crossing and no obvious arbitrage | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asimple-strategy-arbitrage%22%20in%3Abody) |
| `thm:singular-control-optimal-stopping` The derivative of a convex singular control problem is an optimal stopping problem | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asingular-control-optimal-stopping%22%20in%3Abody) |
| `thm:singular-tracking-band` Keeping a Brownian deviation small with proportional costs: reflect in a band | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asingular-tracking-band%22%20in%3Abody) |
| `thm:singular-verification` Verification theorem for singular control | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asingular-verification%22%20in%3Abody) |
| `thm:skorokhod-embedding-duality` Duality for the optimal Skorokhod embedding | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Askorokhod-embedding-duality%22%20in%3Abody) |
| `thm:small-cost-cara-ito-price` Small proportional costs for an Itô price and exponential utility: the cube-root band | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmall-cost-cara-ito-price%22%20in%3Abody) |
| `thm:small-cost-consumption-expansion` Small proportional costs: the value of the Merton consumption problem falls like the cost to the power two thirds | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmall-cost-consumption-expansion%22%20in%3Abody) |
| `thm:small-price-impact-tracking` Small quadratic costs: trade towards the frictionless position at a rate of order one over the square root of the cost | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmall-price-impact-tracking%22%20in%3Abody) |
| `thm:smile-tail-limit` Lee's formula is a limit for regularly varying tails (Benaim-Friz) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmile-tail-limit%22%20in%3Abody) |
| `thm:smile-wings-and-calendar` The left wing and calendar spreads of an arbitrage-free smile | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asmile-wings-and-calendar%22%20in%3Abody) |
| `thm:snell-envelope-continuous` The Snell envelope in continuous time and its martingale dual | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asnell-envelope-continuous%22%20in%3Abody) |
| `thm:square-root-impact-law` Unit invariance and leverage neutrality force the square-root impact law | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asquare-root-impact-law%22%20in%3Abody) |
| `thm:st-petersburg-dominance` Which St. Petersburg portfolios dominate one lottery | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Ast-petersburg-dominance%22%20in%3Abody) |
| `thm:stable-branching-spde-threshold` Sharp range of pathwise uniqueness for the stochastic heat equation with stable branching | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astable-branching-spde-threshold%22%20in%3Abody) |
| `thm:stefan-minimal-shift-stability` Minimal Stefan solutions under shifts of the initial law | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astefan-minimal-shift-stability%22%20in%3Abody) |
| `thm:stefan-uniqueness` Stefan uniqueness with accumulating jumps | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astefan-uniqueness%22%20in%3Abody) |
| `thm:sticky-consistent-price-system` Sticky prices have consistent price systems | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asticky-consistent-price-system%22%20in%3Abody) |
| `thm:stigler-luckock-critical-invariant-law` Invariant law of the Stigler–Luckock book on its competitive window | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astigler-luckock-critical-invariant-law%22%20in%3Abody) |
| `thm:stochastic-fubini-levy` Stochastic Fubini for Itô–Lévy integrals | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-fubini-levy%22%20in%3Abody) |
| `thm:stochastic-maximum-principle` Peng's stochastic maximum principle | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-maximum-principle%22%20in%3Abody) |
| `thm:stochastic-maximum-principle-sufficient` Sufficient stochastic maximum principle | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-maximum-principle-sufficient%22%20in%3Abody) |
| `thm:stochastic-vol-martingality` When the price of a stochastic volatility model is a martingale (Sin) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-vol-martingality%22%20in%3Abody) |
| `thm:stochastic-volatility-mixing` Conditioning on the volatility driver: an average of Black-Scholes prices | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-volatility-mixing%22%20in%3Abody) |
| `thm:stochastic-volterra-existence` Nonnegative solutions of stochastic Volterra equations | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Astochastic-volterra-existence%22%20in%3Abody) |
| `thm:subexponential-random-sum` The tail of a random sum of subexponential variables | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asubexponential-random-sum%22%20in%3Abody) |
| `thm:subexponential-ruin` Ruin with subexponential claims | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asubexponential-ruin%22%20in%3Abody) |
| `thm:super-brownian-density-pathwise-uniqueness` Pathwise uniqueness for the density SPDE of one-dimensional super-Brownian motion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuper-brownian-density-pathwise-uniqueness%22%20in%3Abody) |
| `thm:superhedging-without-emm` Replication at the deflated price without a martingale measure | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperhedging-without-emm%22%20in%3Abody) |
| `thm:superreplication-proportional-costs` Superreplication under proportional transaction costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asuperreplication-proportional-costs%22%20in%3Abody) |
| `thm:svi-fukasawa-strict` The Fukasawa threshold is strictly above the positivity boundary | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asvi-fukasawa-strict%22%20in%3Abody) |
| `thm:swing-bang-bang` Swing options with integer volume limits are exercised all or nothing | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aswing-bang-bang%22%20in%3Abody) |
| `thm:swing-put-boundary-monotone` Monotonicity of swing-put exercise boundaries | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aswing-put-boundary-monotone%22%20in%3Abody) |
| `thm:swing-single-martingale-dual` One martingale prices the volume limit of a swing option | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aswing-single-martingale-dual%22%20in%3Abody) |
| `thm:systemic-risk-aggregation` A systemic risk measure that respects states factors through an aggregation function | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asystemic-risk-aggregation%22%20in%3Abody) |
| `thm:systemic-risk-duality` Dual representation of the risk of an aggregated system | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Asystemic-risk-duality%22%20in%3Abody) |
| `thm:tasche-allocation-suitability` Only the gradient allocation gives the right performance signals (Tasche) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atasche-allocation-suitability%22%20in%3Abody) |
| `thm:thin-market-nash-unique` Uniqueness of the equilibrium of the thin risk-sharing market | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Athin-market-nash-unique%22%20in%3Abody) |
| `thm:time-inconsistent-equilibrium` Relaxed equilibria under time inconsistency | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-inconsistent-equilibrium%22%20in%3Abody) |
| `thm:time-inconsistent-stopping` Stopping with decreasing impatience has a best equilibrium | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-inconsistent-stopping%22%20in%3Abody) |
| `thm:time-monotone-forward-performance` Time-monotone forward performance built from a measure | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-monotone-forward-performance%22%20in%3Abody) |
| `thm:time-of-ruin-transform` The Laplace transform and the mean of the time of ruin | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atime-of-ruin-transform%22%20in%3Abody) |
| `thm:trade-crowding-mean-field` A mean field game of liquidation: the equilibrium of a crowd of traders | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atrade-crowding-mean-field%22%20in%3Abody) |
| `thm:transaction-cost-boundary-comparative-statics` Cost monotonicity of trading boundaries with consumption | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atransaction-cost-boundary-comparative-statics%22%20in%3Abody) |
| `thm:transaction-cost-duality` Utility duality under proportional transaction costs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atransaction-cost-duality%22%20in%3Abody) |
| `thm:transient-impact-optimal` Optimal schedules in continuous time: the Fredholm condition (Gatheral-Schied-Slynko) | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atransient-impact-optimal%22%20in%3Abody) |
| `thm:two-asset-option-formulas` Heynen–Kat two-asset barrier option at any correlation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atwo-asset-option-formulas%22%20in%3Abody) |
| `thm:two-regime-lsv-uniqueness` Uniqueness of the two-regime calibrated model | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Atwo-regime-lsv-uniqueness%22%20in%3Abody) |
| `thm:uncertain-volatility-convex-superhedging` Superhedging a convex payoff when only bounds on the volatility are known | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auncertain-volatility-convex-superhedging%22%20in%3Abody) |
| `thm:uncertain-volatility-superhedging` Superhedging under a volatility band: the Black–Scholes–Barenblatt equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auncertain-volatility-superhedging%22%20in%3Abody) |
| `thm:uniform-convex-complete-mixability` Complete mixability of uniform laws on convex bodies | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniform-convex-complete-mixability%22%20in%3Abody) |
| `thm:universal-arbitrage-three-stocks` A common arbitrage strategy for volatile three-stock markets | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniversal-arbitrage-three-stocks%22%20in%3Abody) |
| `thm:universal-portfolio` Universal portfolios | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Auniversal-portfolio%22%20in%3Abody) |
| `thm:utility-duality-bounded-endowment` Utility duality with a bounded random endowment | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Autility-duality-bounded-endowment%22%20in%3Abody) |
| `thm:utility-duality-whole-line` Utility duality for utilities on the whole real line | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Autility-duality-whole-line%22%20in%3Abody) |
| `thm:utility-maximisation-stability` The optimal wealth depends continuously on preferences and beliefs | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Autility-maximisation-stability%22%20in%3Abody) |
| `thm:utility-shortfall-constraint` Optimal terminal wealth under a shortfall constraint | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Autility-shortfall-constraint%22%20in%3Abody) |
| `thm:var-heavy-tail-sum` Value at risk of a heavy-tailed sum at high levels | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avar-heavy-tail-sum%22%20in%3Abody) |
| `thm:varadhan-short-time-density` Varadhan's formula for the short-time density of a diffusion | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avaradhan-short-time-density%22%20in%3Abody) |
| `thm:variance-gamma-call` Variance-gamma European call | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avariance-gamma-call%22%20in%3Abody) |
| `thm:verification-controlled-jumps` Verification for the control of intensities with finitely many states | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Averification-controlled-jumps%22%20in%3Abody) |
| `thm:viability-forces-semimartingale` No arbitrage of the first kind with long-only simple trading forces semimartingale prices | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aviability-forces-semimartingale%22%20in%3Abody) |
| `thm:vix-future-bounds` VIX futures lie between forward volatility and forward variance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avix-future-bounds%22%20in%3Abody) |
| `thm:vwap-optimal-execution` With temporary impact relative to market volume, trading in proportion to volume is optimal | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Avwap-optimal-execution%22%20in%3Abody) |
| `thm:weak-forward-flow-gaussian` A constant-coefficient weak forward flow is the initial law convolved with a Gaussian | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aweak-forward-flow-gaussian%22%20in%3Abody) |
| `thm:widder-backward-heat` Widder's representation of positive solutions of the backward heat equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awidder-backward-heat%22%20in%3Abody) |
| `thm:wing-expansion-density-tail` The wing of the smile from the tail of the density | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awing-expansion-density-tail%22%20in%3Abody) |
| `thm:wishart-laplace-transform` Laplace transform of a Wishart process and its integral | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awishart-laplace-transform%22%20in%3Abody) |
| `thm:wonham-filter` Wonham's filter of a finite-state Markov drift | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Awonham-filter%22%20in%3Abody) |
| `thm:worst-case-spectral-risk` The worst spectral risk given mean and variance | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Aworst-case-spectral-risk%22%20in%3Abody) |
| `thm:xva-bsde` Valuation with default, collateral and funding spreads is a backward equation | ⏳ | [issues](https://github.com/formal-applied-math/mathfinlib/issues?q=%22thm%3Axva-bsde%22%20in%3Abody) |
<!-- END GENERATED SPINE -->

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
