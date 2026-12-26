/-
  MathFinLib (root module)

  Re-exports the submodules so `lake build` (default target) compiles the
  whole library. Benchmark theorems can `import MathFinLib` to pull
  everything in, or `import MathFinLib.<Layer>.<…>.<Module>` for a
  specific submodule.

  Modules are organized in layers, and imports point one way
  (docs/specs/2026-11-07-one-trunk-design.md, §3 I4):
  * `Probability/` — the roots: discrete and continuous martingales, Brownian motion and Itô
    calculus, jumps, Gaussian and other laws.
  * `Contracts/`   — the payoff language: payoffs, contracts, measurability and adaptedness.
  * `Pricing/`     — the trunk: equivalent martingale measures, the FTAPs, state prices, numéraires,
    replication, completeness, superhedging, contract value.
  * `Models/`      — limb: Black–Scholes (and the American put), Bachelier, local and stochastic
    volatility, jumps, rates, credit, binomial, forwards, model-free.
  * `Risk/`        — limb: law functionals (VaR), coherent risk measures and their duals, credit
    portfolio risk, exposure.
  * `Choice/`      — limb: utility, portfolios, performance, equilibrium.
  * `Insurance/`   — limb: survival, premiums, compound losses.
  * `Markets/`     — limb: price formation, execution, AMMs and lending.
-/
module

public import MathFinLib.Init

-- Probability
public import MathFinLib.Probability.Analysis.Pythagoras
public import MathFinLib.Probability.Brownian.BassMartingale
public import MathFinLib.Probability.Gaussian.StandardNormal
public import MathFinLib.Probability.Discrete.DoobDecomposition
public import MathFinLib.Probability.Discrete.SnellAttainment
public import MathFinLib.Probability.Discrete.SnellDoobDecomposition
public import MathFinLib.Probability.Discrete.SnellDuality
public import MathFinLib.Probability.Discrete.SnellEnvelope
public import MathFinLib.Probability.Discrete.WalkStopping
public import MathFinLib.Probability.Discrete.ScheduledSnellContact
public import MathFinLib.Probability.Discrete.LongstaffSchwartz
public import MathFinLib.Probability.Discrete.LongstaffSchwartz.Empirical
public import MathFinLib.Probability.Discrete.OttavianiInequality
public import MathFinLib.Probability.Discrete.L2MartingaleConvergence
public import MathFinLib.Probability.Brownian.BrownianMarkov
public import MathFinLib.Probability.Brownian.BrownianStrongMarkov
public import MathFinLib.Probability.Brownian.Donsker
public import MathFinLib.Probability.Brownian.DonskerMaximum
public import MathFinLib.Probability.Brownian.FirstPassage
public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import MathFinLib.Probability.Laws.CausalCoupling
public import MathFinLib.Probability.Laws.SemimartingaleWasserstein
public import MathFinLib.Probability.Martingales.Immersion
public import MathFinLib.Probability.Martingales.OptionalStopping
public import MathFinLib.Probability.Brownian.ExitInterval
public import MathFinLib.Probability.Brownian.IteratedLogarithm
public import MathFinLib.Probability.Brownian.NowhereDifferentiable
public import MathFinLib.Probability.Brownian.ReflectionPrinciple
public import MathFinLib.Probability.Brownian.TiltedBrownianMaximum
-- Markov-chain path law derived from the pin's Ionescu–Tulcea trajectory
-- kernels (Saporito 1.1.2)
public import MathFinLib.Probability.Discrete.MarkovPathMeasure
public import MathFinLib.Probability.Discrete.ExceptionClustering
public import MathFinLib.Probability.Discrete.FiniteMarkovChain
public import MathFinLib.Probability.Discrete.MarkovPathSpace
-- The filter of a hidden regime is the conditional law of the regime given the observations
public import MathFinLib.Probability.Discrete.RegimeFilter
public import MathFinLib.Probability.Discrete.FiniteMarkovErgodicity
public import MathFinLib.Probability.Discrete.FiniteMarkovPoisson
public import MathFinLib.Probability.Discrete.MarkovAlmostSure
public import MathFinLib.Probability.Discrete.MarkovErgodic
-- renewal theory: convolution powers, the renewal equation, the key renewal theorem
public import MathFinLib.Probability.Analysis.SqrtProductIntegral
public import MathFinLib.Probability.Analysis.TranslationContinuity
public import MathFinLib.Probability.Laws.AbsPotential
public import MathFinLib.Probability.Laws.ChoquetDeny
public import MathFinLib.Probability.Laws.AdaptedWasserstein
public import MathFinLib.Probability.Laws.ClampedKernel
public import MathFinLib.Probability.Laws.ConvolutionPower
public import MathFinLib.Probability.Laws.EquilibriumLaw
public import MathFinLib.Probability.Laws.KeyRenewal
public import MathFinLib.Probability.Laws.LindebergCLT
public import MathFinLib.Probability.Laws.LinearGrowth
public import MathFinLib.Probability.Laws.LinearGrowthApproximation
public import MathFinLib.Probability.Laws.MartingaleCouplingApproximation
public import MathFinLib.Probability.Laws.PathSpaceConvergence
public import MathFinLib.Probability.Laws.ProductShift
public import MathFinLib.Probability.Laws.RenewalEquation
public import MathFinLib.Probability.Laws.ErlangSum
-- Poisson-process theory: marginal-from-arrivals, first-interarrival law, the process from its
-- waiting times, superposition and thinning as processes (Saporito 3.3.5/3.3.6/3.3.9/3.3.10)
public import MathFinLib.Probability.Jumps.PoissonSuperposition
public import MathFinLib.Probability.Jumps.PoissonThinning
public import MathFinLib.Probability.Jumps.PoissonCounting
public import MathFinLib.Probability.Laws.ArrivalCone
public import MathFinLib.Probability.Laws.ExpPartialSums
public import MathFinLib.Probability.Jumps.PoissonArrivals
public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
public import MathFinLib.Probability.Jumps.PoissonMarks
public import MathFinLib.Probability.Jumps.PoissonWaitingTimes
-- Poisson probability generating function E[x^N] = e^{r(x−1)} (absent from
-- Mathlib); the engine behind Merton-mixture compensation identities
public import MathFinLib.Probability.Jumps.PoissonPgf
-- CreditRisk+ sector pgf: Poisson default count mixed over a Gamma sector factor, as an
-- iterated integral
public import MathFinLib.Probability.Laws.GammaPoissonMixturePgf
-- The freezing lemma: E[g(X, Y)] = ∫ x, E[g(x, Y)] d(law X) for independent X, Y
public import MathFinLib.Probability.Analysis.IdentDistribSum
public import MathFinLib.Probability.Dependence.IndepPast
-- The laws of independent increments determine the law of the path
public import MathFinLib.Probability.Dependence.PathLaw
public import MathFinLib.Probability.Dependence.IndependentPairs
public import MathFinLib.Probability.Dependence.IndependentHitting
public import MathFinLib.Probability.Analysis.IndepFreezing
-- The mean and variance of a convolution of laws on ℝ: moments add
public import MathFinLib.Probability.Analysis.ConvolutionMoments
-- Jensen's inequality through a supporting line (no closed domain needed)
public import MathFinLib.Probability.Analysis.AffineMinorant
public import MathFinLib.Probability.Analysis.ConcaveDeriv
-- A convex function has a second-order expansion at almost every point
public import MathFinLib.Probability.Analysis.AlexandrovTheorem
-- Ishii's lemma, viscosity solutions of second-order equations, stability and comparison
public import MathFinLib.Probability.Analysis.Viscosity.JensenMaximum
public import MathFinLib.Probability.Analysis.Viscosity.SupConvolution
public import MathFinLib.Probability.Analysis.Viscosity.TheoremOnSums
public import MathFinLib.Probability.Analysis.Viscosity.ViscositySolution
public import MathFinLib.Probability.Analysis.Viscosity.ViscosityComparison
public import MathFinLib.Probability.Analysis.AeTrim
public import MathFinLib.Probability.Analysis.AtomlessEvents
public import MathFinLib.Probability.Analysis.Sublinear
-- The exponential martingale of a process with independent increments
public import MathFinLib.Probability.Jumps.ExpMartingaleIndepIncrements
-- The Esscher measure of a process with independent increments: up to the horizon the increments
-- stay independent of the past, and the law of each one is tilted
public import MathFinLib.Probability.Jumps.EsscherIncrements
public import MathFinLib.Probability.Jumps.PoissonRandomMeasure
-- Poisson random measures: Laplace functional, existence, and their counts as Poisson processes
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureCounts
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureExistence
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureLaplace
public import MathFinLib.Probability.Jumps.MarkIntegral
public import MathFinLib.Probability.Jumps.PoissonStochasticIntegral
public import MathFinLib.Probability.Jumps.PoissonCompensatedIsometryAdapted
public import MathFinLib.Probability.Jumps.PoissonCompensatedBilinear
public import MathFinLib.Probability.Jumps.PoissonCompensatedIntegralL2
public import MathFinLib.Probability.Jumps.PoissonCompensatedIntegralL2Dense
public import MathFinLib.Probability.Jumps.PoissonCompensatedSimpleIntegrand
public import MathFinLib.Probability.Jumps.PoissonCompensatedIntegralOperator
public import MathFinLib.Probability.Jumps.PoissonCompensatedMartingale
public import MathFinLib.Probability.Jumps.PoissonCompensatedJumpQV
public import MathFinLib.Probability.Jumps.PoissonCompensatedClip
public import MathFinLib.Probability.Jumps.PoissonCompensatedProcess
-- Random measures with a deterministic intensity, measures of jumps, and the Itô–Lévy formula
public import MathFinLib.Probability.Analysis.NatValuedMeasure
public import MathFinLib.Probability.Jumps.JumpIntensity
public import MathFinLib.Probability.Jumps.JumpMeasure
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureAtoms
public import MathFinLib.Probability.Jumps.MarkedPointMeasure
public import MathFinLib.Probability.Jumps.ItoLevyFormula
public import MathFinLib.Probability.Jumps.ItoLevyGenerator
public import MathFinLib.Probability.Jumps.PoissonItoLevy
-- QV of an Itô process: drift contributes nothing (Saporito 7.4.5)
public import MathFinLib.Probability.Brownian.Ito.ItoProcessQV
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Gaussian.PolynomialStein
public import MathFinLib.Probability.Gaussian.GaussianSmallBall
public import MathFinLib.Probability.Gaussian.BivariateGaussian
public import MathFinLib.Probability.Gaussian.BivariateNormalCDF
public import MathFinLib.Probability.Gaussian.GaussianProcess
public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
-- The Esscher transform of a law on ℝ (Mathlib's `Measure.tilted`): tilted moments, a law with
-- every exponential moment is fixed by its MGF, and the Gaussian tilt N(m, v) ↦ N(m + θv, v)
public import MathFinLib.Probability.Laws.Esscher
-- A measure on ℝ, not assumed finite, is fixed by its Laplace transform on (0, 2)
public import MathFinLib.Probability.Laws.LaplaceUniqueness
-- The noncentral chi-squared law: the Poisson mixture of gamma laws, its Laplace transform, and
-- the sum of squares of unit normals, through the MGF of a squared Gaussian
public import MathFinLib.Probability.Gaussian.GaussianSquareMGF
public import MathFinLib.Probability.Laws.NoncentralChiSquared
-- Schroder's identity between the noncentral chi-squared laws with 2 nu + 2 and 2 nu degrees
public import MathFinLib.Probability.Laws.NoncentralChiSquaredDuality
public import MathFinLib.Probability.Laws.ConvolutionSemigroup
public import MathFinLib.Probability.Laws.FiniteWeights
public import MathFinLib.Probability.Gaussian.FeynmanKacHeatEquation
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.BrownianDoobMaximal
-- Bayes change-of-measure engine + Black–Scholes EMM via an explicit Girsanov density
public import MathFinLib.Probability.Martingales.CondExpCallJensen
public import MathFinLib.Probability.Martingales.CondExpSquare
public import MathFinLib.Probability.Martingales.Coordinates
public import MathFinLib.Probability.Martingales.ChangeOfMeasure
public import MathFinLib.Probability.Martingales.CondExpConvergence
public import MathFinLib.Probability.Martingales.StoppedValueMeasurable
public import MathFinLib.Probability.Martingales.ConditionalSpan
public import MathFinLib.Probability.Martingales.DensityConditionalExpectation
public import MathFinLib.Probability.Brownian.ExpMartingaleQBrownian
public import MathFinLib.Probability.Martingales.LevyQuadraticSums
public import MathFinLib.Probability.Martingales.LevyExpMartingale
public import MathFinLib.Probability.Brownian.ExpMartingaleBrownian
public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Martingales.DominatedLimit
public import MathFinLib.Probability.Martingales.BoundedChange
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
public import MathFinLib.Probability.Analysis.FatouLowerBound
public import MathFinLib.Probability.Martingales.AffineChange
public import MathFinLib.Probability.Martingales.Approximable
public import MathFinLib.Probability.Martingales.ContinuousExit
public import MathFinLib.Probability.Martingales.TradingSpan
public import MathFinLib.Probability.Martingales.ElementaryIncrements
public import MathFinLib.Probability.Martingales.StoppedMartingaleTests
public import MathFinLib.Probability.Martingales.MartingaleLawUniqueness
public import MathFinLib.Probability.Martingales.ExtremeMartingaleLaw
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
public import MathFinLib.Probability.Brownian.LevyCharacterization
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovConstantTheta
public import MathFinLib.Probability.Brownian.Girsanov.SimpleDoleansExponential
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovSimpleTheta
-- The uniform partition of [0, T] (and [s, t]): the one equipartition of the Itô stack
public import MathFinLib.Probability.Brownian.UnifPart
public import MathFinLib.Probability.Brownian.QuadraticVariationL2
public import MathFinLib.Probability.Laws.ExpMin
public import MathFinLib.Probability.Laws.ExponentialMGF
public import MathFinLib.Probability.Laws.ExponentialClock
public import MathFinLib.Probability.Martingales.LpContinuousMartingaleConvergence
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import MathFinLib.Probability.Martingales.MartingaleTransport
public import MathFinLib.Probability.Martingales.MartingaleTransportStability
-- The drift of a process from its conditional rate, without Itô's formula
public import MathFinLib.Probability.Martingales.ConditionalRate
public import MathFinLib.Probability.Martingales.DensityIncrements
public import MathFinLib.Probability.Analysis.IndepIsometryKernel
public import MathFinLib.Probability.Discrete.MartingaleTransform
public import MathFinLib.Probability.Discrete.MartingalePerturbation
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.DoobLLogL
public import MathFinLib.Probability.Martingales.SupermartingaleMaximal
public import MathFinLib.Probability.Discrete.DoobLpMaximalInequality
public import MathFinLib.Probability.Discrete.DynkinGame
public import MathFinLib.Probability.Analysis.ExtendOfNormIsometry
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralL2
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralGaussian
public import MathFinLib.Probability.Brownian.Wiener.OUKernel
-- Wiener integral of a step indicator is the increment (∫𝟙_{(s,t]} dB = B_t − B_s)
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIndicator
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFinLib.Probability.Brownian.Wiener.WienerMeasurablePath
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralCut
public import MathFinLib.Probability.Brownian.Wiener.ExponentialWienerIntegral
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralFiltration
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIndep
-- Structural / principle modules:
public import MathFinLib.Probability.Gaussian.StandardGaussianMGF
public import MathFinLib.Probability.Analysis.ExponentialDiscount
-- Jensen for the exponential in ENNReal form, and the running integral of a random family
public import MathFinLib.Probability.Analysis.MixingJensen
public import MathFinLib.Probability.Analysis.Bisection
public import MathFinLib.Probability.Analysis.MeasurableCluster
public import MathFinLib.Probability.Analysis.CondDistribSub
-- The straddle form of the bisection method: a step preserves the straddle, and continuity
-- plus an initial straddle converge the nested endpoints to a root
public import MathFinLib.Probability.Analysis.BisectionStraddle
-- Safeguarded bisection: any proposal point split at, kept inside the bracket, with the
-- enclosure, the halving and the convergence of bisection
public import MathFinLib.Probability.Analysis.RunningSup
public import MathFinLib.Probability.Analysis.Gronwall
public import MathFinLib.Probability.Analysis.SafeguardedBisection
-- The quantile function (generalized inverse CDF): Galois connection, quantile transform,
-- probability integral transform, equivariance; and the standard normal quantile Φ⁻¹
public import MathFinLib.Probability.Laws.Quantile
public import MathFinLib.Probability.Gaussian.ErrorFunction
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Probability.Gaussian.NormalTail
public import MathFinLib.Probability.Gaussian.NormalMillsRatio
-- The Student-t law: density in closed form, the ν = 1 Cauchy anchor, the tail first moment
public import MathFinLib.Probability.Laws.StudentT
public import MathFinLib.Probability.Laws.SymmetricCDF
-- QRM foundations: quantile convergence, copulas and Sklar's theorem, Hoeffding's covariance
-- identity, Marshall–Olkin common shocks, correlation fallacies, extreme value theory (GEV, GPD,
-- maxima of Poisson-many losses)
public import MathFinLib.Probability.Laws.MonteCarlo
public import MathFinLib.Probability.Laws.QuantileConvergence
public import MathFinLib.Probability.Laws.BernoulliCount
public import MathFinLib.Probability.Dependence.Copula
public import MathFinLib.Probability.Dependence.Sklar
public import MathFinLib.Probability.Dependence.CopulaFamilies
public import MathFinLib.Probability.Dependence.ClaytonCopula
public import MathFinLib.Probability.Dependence.GaussianCopula
public import MathFinLib.Probability.Dependence.GaussianCopulaLimits
public import MathFinLib.Probability.Dependence.StudentTCopula
public import MathFinLib.Probability.Dependence.HoeffdingCovariance
public import MathFinLib.Probability.Dependence.MarshallOlkin
public import MathFinLib.Probability.Dependence.CorrelationFallacies
public import MathFinLib.Probability.Dependence.CorrelationTriple
public import MathFinLib.Probability.Dependence.LognormalCorrelation
public import MathFinLib.Probability.Dependence.KendallTau
public import MathFinLib.Probability.Laws.ExtremeValue
public import MathFinLib.Probability.Laws.ConvexOrder
public import MathFinLib.Probability.Laws.ConvexOrderCalls
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Analysis.CylinderApproximation
public import MathFinLib.Probability.Analysis.CylinderEvents
public import MathFinLib.Probability.Laws.Strassen
public import MathFinLib.Probability.Laws.WeakConvergenceBorel
public import MathFinLib.Probability.Laws.WeakTransport.BassPlan
public import MathFinLib.Probability.Laws.WeakTransport.BassPlanShape
public import MathFinLib.Probability.Laws.WeakTransport.BrenierStrassen
public import MathFinLib.Probability.Laws.WeakTransport.Compactness
public import MathFinLib.Probability.Laws.WeakTransport.Coupling
public import MathFinLib.Probability.Laws.WeakTransport.Duality
public import MathFinLib.Probability.Laws.WeakTransport.Monotonicity
public import MathFinLib.Probability.Laws.WeakTransport.Semicontinuity
public import MathFinLib.Probability.Laws.WeakTransport.Tightness
public import MathFinLib.Probability.Laws.WeakTransport.WeightedLaw
public import MathFinLib.Probability.Laws.UniformWeakConvergence
public import MathFinLib.Probability.Martingales.MarkovMartingale
public import MathFinLib.Probability.Martingales.Kellerer.ProcessLaw
public import MathFinLib.Probability.Martingales.Kellerer.Forecast
public import MathFinLib.Probability.Martingales.Kellerer.Pasting
public import MathFinLib.Probability.Martingales.Kellerer.CutMinimiser
public import MathFinLib.Probability.Martingales.Kellerer.Selection
public import MathFinLib.Probability.Martingales.Kellerer.MartingaleLaws
public import MathFinLib.Probability.Martingales.Kellerer.RawFiltration
public import MathFinLib.Probability.Laws.GeneralizedPareto
public import MathFinLib.Probability.Jumps.PoissonMaxima
public import MathFinLib.Probability.Analysis.DerivOfDeriv
public import MathFinLib.Probability.Analysis.DerivativeExtension
public import MathFinLib.Probability.Analysis.InverseSquareTail
-- The discrete Itô formula
public import MathFinLib.Probability.Discrete.DiscreteIto
-- The adapted Itô isometry (increment-independence cornerstone)
public import MathFinLib.Probability.Brownian.Ito.ItoIsometryAdapted
-- Continuous L²-adapted Itô integral (construction, anchored on Degenne SimpleProcess)
public import MathFinLib.Probability.Brownian.Ito.IntegralBase
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Brownian.Ito.UnitIntegrandBrownian
-- 𝓕ᴮ_T is the countable supremum of dyadic cylinder σ-algebras (path continuity)
public import MathFinLib.Probability.Brownian.BrownianCylinderGeneration
-- The Itô integral as a continuous linear isometry `Lp 2 trim_T → Lp 2 μ` on `[0,T]`
public import MathFinLib.Probability.Analysis.LpMulIsometry
public import MathFinLib.Probability.Analysis.CountableSpanning
public import MathFinLib.Probability.Analysis.VarianceRegression
public import MathFinLib.Probability.Brownian.Girsanov.PredictableDensityGeneral
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralAgainstMartingale
-- BrownianMotion's axiomatic characterisation, instantiated: the integral against M = φ●B is an
-- `IsStochasticIntegral` (Riemann–Stieltjes values, dominated convergence, uniqueness)
public import MathFinLib.Probability.Brownian.Ito.StochasticIntegralCharacterisation
public import MathFinLib.Probability.Brownian.Ito.Filtered.ConstantIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification
public import MathFinLib.Probability.Brownian.Ito.Filtered.JointItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
-- Itô's formula for predictable coefficients on an open set of times and states
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
-- Itô differentials: functions, products and quotients of processes, uniqueness of coefficients
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoExpMul
public import MathFinLib.Probability.Brownian.Ito.Filtered.StochasticIntegralIdentification
-- The pointwise bracket: conditional Brownian kernels + single-band generators whose
-- integrals evaluate to explicit increments (the rung toward the conditional second moment)
public import MathFinLib.Probability.Martingales.BoundedIncrementsLLN
public import MathFinLib.Probability.Martingales.BracketCompensator
public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Martingales.ContinuousMartingaleIntegral
public import MathFinLib.Probability.Martingales.ContinuousMartingaleLimit
public import MathFinLib.Probability.Martingales.BurkholderDavisGundy
public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Martingales.PointwiseBracket
-- The unbounded-horizon `[0,∞)` Itô integral CLM `Lp 2 trim_full → Lp 2 μ` (Summit B / B2)
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralL2Dense
-- Covariation of Itô integrals: the bilinear Itô isometry ⟪∫φdB,∫ψdB⟫=⟪φ,ψ⟫ (D1)
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralCovariation
-- The general-integrand Itô integral as an L² martingale on [0,T] (Summit B / B1b)
-- The deferred time-indexed Itô isometry E[(φ●B)_t²] = ∫₀ᵗ E[φ²] ds (B1b refinement)
-- Continuous modification of the general-integrand Itô process on [0,T] (the gate)
-- Predictability of the assembled drift process (SDE-existence keystone II)
-- Cauchy–Schwarz on a finite measure (shared by the drift L² bound and SDE uniqueness)
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Analysis.FiniteSpanning
public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.SeparatingMoments
public import MathFinLib.Probability.Analysis.PositiveL1
public import MathFinLib.Probability.Analysis.Exhaustion
public import MathFinLib.Probability.Analysis.DominatedMeasure
public import MathFinLib.Probability.Analysis.InnerApproximation
public import MathFinLib.Probability.Analysis.IntegrableCombinations
public import MathFinLib.Probability.Analysis.MomentBounds
public import MathFinLib.Probability.Analysis.PosPartPow
public import MathFinLib.Probability.Analysis.RightContinuousModification
public import MathFinLib.Probability.Analysis.L1Dual
public import MathFinLib.Probability.Analysis.KreinSmulianCone
public import MathFinLib.Probability.Analysis.KrepsYan
public import MathFinLib.Probability.Analysis.WeakStarConvergence
public import MathFinLib.Probability.Analysis.BoundedConvergenceCone
public import MathFinLib.Probability.Analysis.BoundedDensity
public import MathFinLib.Probability.Analysis.ConvexCombinationLimit
public import MathFinLib.Probability.Analysis.ClosedOperatorLimits
public import MathFinLib.Probability.Analysis.FatouClosure
public import MathFinLib.Probability.Analysis.MomentPerturbation
public import MathFinLib.Probability.Analysis.MomentDensity
public import MathFinLib.Probability.Analysis.ShortfallBound
public import MathFinLib.Probability.Analysis.StdSimplexMix
public import MathFinLib.Probability.Analysis.StdSimplexProd
public import MathFinLib.Probability.Analysis.SubalgebraWeight
public import MathFinLib.Probability.Analysis.SteklovAverage
public import MathFinLib.Probability.Analysis.JointVersion
-- σ-realization: a bounded adapted continuous process as an Itô-integrand L² class (α4 gap)
public import MathFinLib.Probability.Brownian.Ito.AdaptedProcessToLp
-- Bounded-in-L² ⟹ uniformly-integrable-in-L¹ (Chebyshev truncation; the α4 Vitali producer)
public import MathFinLib.Probability.Martingales.UnifIntegrableL2
-- Solutions of a stochastic equation on a filtered space, weak solutions, the Lipschitz case
public import MathFinLib.Probability.Brownian.SDE.PicardIteration
public import MathFinLib.Probability.Brownian.SDE.PowerDiffusion
public import MathFinLib.Probability.Brownian.SDE.Pasting
public import MathFinLib.Probability.Brownian.SDE.LipschitzSolution
-- The equation with Itô differentials, one real state, a Hölder diffusion coefficient
public import MathFinLib.Probability.Brownian.SDE.ItoSolution
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution
public import MathFinLib.Probability.Brownian.SDE.ScalarComparison
public import MathFinLib.Probability.Brownian.SDE.HolderSolution
-- Linear equations, the square-root diffusion
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Brownian.SDE.SquareRootDiffusion
-- The Feynman–Kac formula, and its solutions that are exponentials of affine functions
public import MathFinLib.Probability.Brownian.SDE.FeynmanKac
public import MathFinLib.Probability.Brownian.SDE.ExponentialAffine
public import MathFinLib.Probability.Brownian.SDE.YamadaWatanabe
public import MathFinLib.Probability.Brownian.SDE.LipschitzMarkov
-- Stochastic Volterra equations
public import MathFinLib.Probability.Brownian.SDE.VolterraEquation
public import MathFinLib.Probability.Brownian.SDE.VolterraExistence
public import MathFinLib.Probability.Brownian.SDE.VolterraGaussian
public import MathFinLib.Probability.Brownian.SDE.VolterraKernel

-- The solution of a Lipschitz equation is differentiable in the point it starts from
public import MathFinLib.Probability.Analysis.FiniteDimensionalCalculus
public import MathFinLib.Probability.Analysis.EveryLp
public import MathFinLib.Probability.Brownian.SDE.LpEstimate
public import MathFinLib.Probability.Brownian.SDE.ContinuousFlow
public import MathFinLib.Probability.Brownian.SDE.FlowDerivative
public import MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative
public import MathFinLib.Probability.Brownian.SDE.ScalarFlow
-- The solution of the Feynman–Kac equation is constructed
public import MathFinLib.Probability.Analysis.EveryLpLimit
public import MathFinLib.Probability.Brownian.SDE.FlowDependence
public import MathFinLib.Probability.Brownian.SDE.SolutionMean
public import MathFinLib.Probability.Brownian.SDE.KolmogorovBackward
public import MathFinLib.Probability.Brownian.SDE.TransitionRegularity
public import MathFinLib.Probability.Brownian.SDE.FeynmanKacConstruction
public import MathFinLib.Probability.Brownian.SDE.ScalarFeynmanKac

-- Pathwise uniqueness for diffusions in the unit ball, with Osgood's lemma and Dynkin's formula
public import MathFinLib.Probability.Analysis.Osgood
public import MathFinLib.Probability.Analysis.YamadaFunction
public import MathFinLib.Probability.Brownian.Ito.Filtered.BoundedDynkin
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianItoLocalMartingale
public import MathFinLib.Probability.Brownian.SDE.UnitBallLyapunov
public import MathFinLib.Probability.Brownian.SDE.UnitBallUniqueness

-- The verification theorem for the Hamilton–Jacobi–Bellman equation of a controlled diffusion
public import MathFinLib.Probability.Brownian.SDE.HJBVerification
-- and on an infinite horizon, for a value in time and state and for a discounted reward
public import MathFinLib.Probability.Brownian.SDE.HJBVerificationInfinite
public import MathFinLib.Probability.Brownian.SDE.HJBVerificationDiscounted
public import MathFinLib.Probability.Brownian.SDE.HJBViscosity
-- backward stochastic differential equations
public import MathFinLib.Probability.Brownian.SDE.ItoExpectation
public import MathFinLib.Probability.Brownian.SDE.BackwardEquation
public import MathFinLib.Probability.Brownian.SDE.BackwardComparison
public import MathFinLib.Choice.Utility.StochasticDifferentialUtility
-- quadratic growth: BMO martingales, existence, exponential utility under constraints
public import MathFinLib.Probability.Martingales.ClassD
public import MathFinLib.Probability.Martingales.BMOMartingale
public import MathFinLib.Probability.Brownian.SDE.QuadraticEstimates
public import MathFinLib.Probability.Brownian.SDE.QuadraticComparison
public import MathFinLib.Probability.Brownian.SDE.QuadraticBackwardEquation
public import MathFinLib.Probability.Brownian.SDE.ItoSubmartingale
public import MathFinLib.Choice.Utility.ConstrainedExponentialUtility
-- The general-integrand Itô process as a continuous local martingale (null-augmented filtration)
-- The unbounded-horizon Itô process: the L² process, horizon consistency (the [0,∞) climb)
-- The [0,∞) crown: the unbounded-horizon Itô integral as a continuous local martingale on ℝ≥0
-- Pathwise discrete Itô identity for `f(x) = x²` (the squaring keystone)
public import MathFinLib.Probability.Brownian.Ito.ItoSquaringIdentity
-- Polynomial Itô remainders (x³, x⁴) + the pathwise discrete cubing identity
public import MathFinLib.Probability.Discrete.DiscreteItoPolynomial
-- Continuous-time L² Itô formula for `f(x) = x²`: `∑ B ΔB → ½(B_T² − B_0² − T)`
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaSquaredL2
-- The Riemann-Itô sum `riemannσ`: the one left-endpoint sum every bridge below is a case of
public import MathFinLib.Probability.Brownian.Ito.ItoRiemannSum
-- Keystone: `∫₀ᵀ B dB = ½(B_T² − B₀² − T)` as a genuine `itoIntegralCLM_T` identity
-- (the continuous Itô integral's first real consumer)
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralBrownian
-- `𝓕_a`-linearity: a bounded `𝓕_a`-measurable factor passes through `∫₀ᵀ · dB`
-- when the integrand lives on `(a,T]` (locality of the stochastic integral)
-- Summit A: bounded-derivative continuous-time Itô formula in L² (CLM-identified)
public import MathFinLib.Probability.Brownian.WeightedQuadraticVariation
-- Riemann↔CLM bridge for a bounded adapted continuous integrand θ (α4 brick b): ∫θdB CLM
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralRiemannBridgeAdapted
-- Step B1 of the adapted-coefficient Itô formula: freezing the integrand on a partition
public import MathFinLib.Probability.Brownian.Ito.AdaptedStochasticIntegralFreezing
-- Step B2: the quadratic variation of an Itô process with adapted σ, ∑ w(ΔX)² → ∫ wσ² ds in L¹
public import MathFinLib.Probability.Brownian.AdaptedQuadraticVariation
-- First-order term of the adapted Itô formula (martingale part): ∑ w(tₖ)ΔMₖ → ∫ w dM in L²
public import MathFinLib.Probability.Brownian.AdaptedRiemannStieltjes
-- The drift of the adapted Itô formula: A = ∫b ds is Lipschitz, predictable, and ∑ g(tₖ)ΔAₖ → ∫ g·b
-- ds
public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
-- Itô's formula for adapted coefficients, localised to every C² f and every t ≤ T
public import MathFinLib.Probability.Martingales.LocalisationInMeasure
-- Deterministic drift Riemann-convergence (α4 brick b-tail): ∑θ(tₖ)²·Δτ → ∫₀ᵀθ²ds
public import MathFinLib.Probability.Brownian.Ito.DriftRiemannConvergence
public import MathFinLib.Probability.Martingales.DriftPath
public import MathFinLib.Probability.Martingales.DriftUniqueness
-- Continuous adapted-θ Girsanov assembly (α4 (c)): convergence core toward
-- Btheta_isBrownianOn_adapted
public import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovAdaptedTheta
-- Rung 1 (bounded predictable θ Girsanov, Route B): marshal a SimpleProcess into single-partition
-- (s,c) form; generic simple-Doléans moment bounds; the predictable distributional Girsanov
-- theorem.
public import MathFinLib.Probability.Brownian.SimpleProcessPartition
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovSimpleDoleansMoments
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovPredictableTheta
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovHorizon
-- Novikov's criterion, analytic core: unit mean of the limit exponential (Hölder + truncation)
public import MathFinLib.Probability.Brownian.Girsanov.NovikovCore
public import MathFinLib.Probability.Brownian.Girsanov.NovikovIto
public import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
-- Summit A′: time-dependent Itô formula in L² — TD Taylor remainder vanishes,
-- TD Riemann↔CLM bridge, and the assembly f(T,B_T) = f(0,B₀) + ∫f_x dB + ∫(f_t+½f_xx)ds
public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import MathFinLib.Probability.Brownian.BrownianLinearFunctionals
-- Cross-horizon consistency of the CLM Itô integral: one pinned `M` (`hMeq`) represents
-- the CLM integral at every horizon `τ ≤ T` (band-transfer kernel + freeze law)
public import MathFinLib.Probability.Brownian.SDE.GyongyMimicry
-- Martingale representation, step 3: the Doléans exponential of a deterministic step
-- integrand is an Itô integral (time locality of `∫·dB` + unbounded `𝓕_a`-scaling)
public import MathFinLib.Probability.Brownian.Ito.DoleansStepRepresentation
-- Martingale representation, step 4: the Wiener exponentials are total in `L²(𝓕ᴮ_T)`
-- (Abel summation + Laplace-transform uniqueness on `ℝⁿ` + Lévy's upward theorem)
-- Martingale representation, step 5: the Itô integral is onto the centered `𝓕ᴮ_T`-measurable
-- part of `L²(μ)` — terminal, submodule and process forms of the representation theorem
public import MathFinLib.Probability.Brownian.MartingaleRepresentation
public import MathFinLib.Probability.Brownian.MartingaleMeasureUniqueness
public import MathFinLib.Probability.Brownian.OrthogonalIncrements
public import MathFinLib.Probability.Brownian.ExitTime
-- The drift coefficient of Itô's formula and geometric Brownian motion
-- Shared change-of-measure helper: a positive normalised density gives an
-- equivalent probability measure (consumed by the one-period FTAP files)
public import MathFinLib.Probability.Martingales.EquivMeasure
public import MathFinLib.Probability.Martingales.FiniteVariationIntegral
public import MathFinLib.Probability.Martingales.ItoBracket
public import MathFinLib.Probability.Martingales.LocalBracket
public import MathFinLib.Probability.Martingales.LocalIntegral
public import MathFinLib.Probability.Martingales.QuadraticSums
public import MathFinLib.Probability.Martingales.StochasticInterval
public import MathFinLib.Probability.Martingales.SemimartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.ElementaryIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralMoments
public import MathFinLib.Probability.Martingales.Semimartingale.Integrator
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralOperator
public import MathFinLib.Probability.Martingales.Semimartingale.SubmartingaleDoleans
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegrator
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
public import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.CadlagGrid
public import MathFinLib.Probability.Martingales.Semimartingale.LeftPointSums
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticFubini
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
public import MathFinLib.Probability.Analysis.PartialDerivatives
public import MathFinLib.Probability.Martingales.Semimartingale.PathCovariation
public import MathFinLib.Probability.Martingales.Semimartingale.PathwiseIto
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormula
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaContinuous
-- local time of a continuous semimartingale: Tanaka's formula, the Itô–Tanaka–Meyer formula and
-- occupation times
public import MathFinLib.Probability.Martingales.LocalTime.Tanaka
public import MathFinLib.Probability.Martingales.LocalTime.ItoTanaka
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.BurkholderInequality
public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.JumpSeries
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential
-- the semimartingale topology and the vector integral of integrands that are not locally bounded
public import MathFinLib.Probability.Analysis.SubsequenceInMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryContinuous
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralRules
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralCriteria
public import MathFinLib.Probability.Analysis.MeasurableSubspaceField
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.MartingaleGains
-- integrators are semimartingales (Bichteler-Dellacherie), quasimartingales (Rao)
public import MathFinLib.Probability.Martingales.Semimartingale.LocalSemimartingale
public import MathFinLib.Probability.Martingales.Semimartingale.BoundedInProbability
public import MathFinLib.Probability.Martingales.Semimartingale.MeanVariation
public import MathFinLib.Probability.Martingales.Semimartingale.QuasimartingaleDecomposition
public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
-- predictable compensators and special semimartingales
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableProcess
public import MathFinLib.Probability.Martingales.Semimartingale.Compensator
public import MathFinLib.Probability.Martingales.Semimartingale.Special
-- predictable sections, brackets, projections; the Galtchouk–Kunita–Watanabe decomposition
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableSection
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracketIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableProjection
public import MathFinLib.Probability.Martingales.Semimartingale.KunitaWatanabe
-- supermartingales under many laws, and the right-continuous version of a filtration
public import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
public import MathFinLib.Probability.Martingales.Semimartingale.MaximalSupermartingale
public import MathFinLib.Probability.Martingales.Semimartingale.RightContinuousFiltration
-- change of measure which weights the big jumps
public import MathFinLib.Probability.Martingales.Semimartingale.ProgressiveDensity
public import MathFinLib.Probability.Martingales.Semimartingale.JumpWeight
-- change of measure for processes with jumps, predictable densities
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableDensity
public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
public import MathFinLib.Probability.Martingales.Semimartingale.OptionalIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovDensityProcess
-- stochastic differential equations driven by semimartingales
public import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleGronwall
public import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleEquation
public import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleEquationStability
-- wealth processes with a maximal final value converge in the semimartingale topology
public import MathFinLib.Probability.Analysis.MaximalInProbability
public import MathFinLib.Probability.Martingales.Semimartingale.WealthProcesses
public import MathFinLib.Probability.Martingales.StochasticIntegral
public import MathFinLib.Probability.Martingales.TimeChange
-- OU generator on polynomials: the Hermite spectral layer of the OU/Vasicek family
public import MathFinLib.Probability.Brownian.SDE.OUSpectral
public import MathFinLib.Probability.Brownian.SDE.OUHermite
-- OU semigroup: the heat flow in moving coordinates
public import MathFinLib.Probability.Brownian.SDE.OUSemigroup
-- its derivatives, the backward equation and the generator on the payoff
public import MathFinLib.Probability.Brownian.SDE.OUSemigroupGenerator
public import MathFinLib.Probability.Brownian.SDE.OUSemigroupForward
public import MathFinLib.Probability.Brownian.SDE.OUDynkin
-- the Skorokhod map and the reflected ODE with a continuous driver
public import MathFinLib.Probability.Brownian.Reflected.Skorokhod
public import MathFinLib.Probability.Brownian.Reflected.ReflectedODE
public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUPath
public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUGaussian
public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUHalfNormal
public import MathFinLib.Probability.Brownian.Reflected.ReflectedProcess
public import MathFinLib.Probability.Brownian.Reflected.ReflectedLipschitzSDE
public import MathFinLib.Probability.Brownian.Reflected.BrownianDrawup
-- Estimation: Gaussian variance-ratio KL, realised-variance noise bias, square-root bias
public import MathFinLib.Probability.Laws.Estimation
-- Phase 13 additions:
-- Compound-Poisson aggregate-loss MGF: iid-sum MGF composed with the Poisson pgf
public import MathFinLib.Probability.Jumps.CompoundSum
public import MathFinLib.Probability.Jumps.CompoundPoissonMGF
public import MathFinLib.Probability.Jumps.CompoundPoissonLaw
public import MathFinLib.Probability.Jumps.CompoundPoissonMoments
public import MathFinLib.Probability.Gaussian.GaussianPairLinearLaw
public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
public import MathFinLib.Probability.Gaussian.GaussianAbsTail
public import MathFinLib.Probability.Gaussian.GaussianExtensionality
-- A one-sided Stein inequality for monotone functions, smoothing by a standard normal, and the
-- regression of a normal signal on a transform of it plus normal noise
public import MathFinLib.Probability.Gaussian.MonotoneStein
public import MathFinLib.Probability.Gaussian.GaussianShift
public import MathFinLib.Probability.Gaussian.NormalRegression
public import MathFinLib.Probability.Gaussian.NormalSmoothing
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralExpMoment
public import MathFinLib.Probability.Brownian.Girsanov.WienerIntegralGirsanov
-- Weak uniqueness for the constant-coefficient integrated weak forward equation, via
-- the characteristic-function/Groenwall method
public import MathFinLib.Probability.Gaussian.WeakForwardUniqueness
-- The Malliavin derivative: isonormal processes, the closed operator, and Brownian paths
public import MathFinLib.Probability.Gaussian.IsonormalProcess
public import MathFinLib.Probability.Gaussian.MalliavinDerivative
public import MathFinLib.Probability.Brownian.Malliavin.BrownianDerivative
-- Stochastic Fubini for a continuous linear L²-integral, and its Itô and Wiener instances
public import MathFinLib.Probability.Brownian.Ito.StochasticFubini
public import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto
public import MathFinLib.Probability.Brownian.Ito.StochasticFubiniProcess
public import MathFinLib.Probability.Brownian.VectorExponentialTotality
public import MathFinLib.Probability.Brownian.VectorMartingaleLaw
public import MathFinLib.Probability.Brownian.VectorMartingaleRepresentation
public import MathFinLib.Probability.Brownian.PredictableRepresentation
-- Local martingales and integrable claims as stochastic integrals
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferentialLocalisation
public import MathFinLib.Probability.Brownian.LocalMartingaleRepresentation
-- `x e^(-b x^p)` is bounded on `x >= 0`
public import MathFinLib.Probability.Analysis.MulExpNegRpow

-- Contracts
public import MathFinLib.Contracts.Instruments.Asian
public import MathFinLib.Contracts.Instruments.CallPayoff
-- Contracts tower: a reified payoff language, model-agnostic until priced
-- (Bilokon, "The Contract Is Not the Model", 9 August 2026)
public import MathFinLib.Contracts.Claim
public import MathFinLib.Contracts.Core
public import MathFinLib.Contracts.Adapted
public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Contracts.StaticHedge
public import MathFinLib.Contracts.Instruments.FixedIncome
public import MathFinLib.Contracts.Instruments.Rates
public import MathFinLib.Contracts.Instruments.Autocall
public import MathFinLib.Contracts.Instruments.ContinuousBarrier
public import MathFinLib.Contracts.Instruments.Credit
public import MathFinLib.Risk.Credit.TrancheLeg

-- Pricing
-- Continuous-time first FTAP: discounted GBM price is a Q-martingale (Wald exponential)
public import MathFinLib.Pricing.FTAP.ContinuousFTAP
-- Model-agnostic continuous-market vocabulary: IsEMM on a process, simple strategies, no-arbitrage
public import MathFinLib.Pricing.ContinuousMarket
public import MathFinLib.Pricing.ContinuousSelfFinancing
-- Self-financing does not depend on the numéraire
public import MathFinLib.Pricing.SelfFinancingNumeraire
public import MathFinLib.Pricing.ContinuousSimpleSelfFinancing
public import MathFinLib.Pricing.Girsanov
public import MathFinLib.Pricing.Numeraire
-- The T-forward measure: the zero-coupon bond as numéraire (change-of-numéraire instance)
public import MathFinLib.Pricing.ForwardMeasure
public import MathFinLib.Pricing.NoArbitrageCore
public import MathFinLib.Pricing.FTAP.FTAP
public import MathFinLib.Pricing.DCF.AdjustedContinuation
public import MathFinLib.Pricing.DCF.DeflatedTransversality
public import MathFinLib.Pricing.ReplicationPricing
-- Phase 13 additions:
public import MathFinLib.Pricing.StatePrices
public import MathFinLib.Pricing.ConvexPricingFunctional
public import MathFinLib.Pricing.Duality.ConvexSeparation
-- Phase 1 (convex-duality unification): cone-separation root generalizing
-- ConvexSeparation from a subspace (two-sided `= 0`) to a closed convex cone (`≤ 0`)
public import MathFinLib.Pricing.Duality.ConvexDuality
-- Martingale representation, step 6: its finance reading — replication, superreplication
-- duality, and uniqueness of the pricing measure on the Brownian filtration
public import MathFinLib.Pricing.MarketCompleteness
public import MathFinLib.Pricing.MarketCompletenessInPrice
public import MathFinLib.Pricing.ContractHedge
public import MathFinLib.Pricing.DiffusionMarket
public import MathFinLib.Pricing.MarkovMarket
public import MathFinLib.Pricing.DynamicValue
public import MathFinLib.Pricing.DynamicValueStopping
public import MathFinLib.Pricing.DynamicValueNumeraire
public import MathFinLib.Pricing.DCF.DynamicValue
-- The price with a drift, S = S₀ + ∫b ds + (σ●B), and the integral against it
public import MathFinLib.Pricing.PricePathDrift
public import MathFinLib.Pricing.PricingMeasureL2Density
-- The market with two states
public import MathFinLib.Pricing.FTAP.FTAPTwoState
-- Phase 53: Pricing kernel from two-state FTAP (state-prices composition)
public import MathFinLib.Pricing.PricingKernel
-- Phase 42: Multi-state FTAP backward (hypothesis-form, forward direction proved)
public import MathFinLib.Pricing.FTAP.FTAPMultiState
public import MathFinLib.Pricing.FTAP.FTAPDiscrete
public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import MathFinLib.Pricing.FTAP.PricingProbVectorsForGains
public import MathFinLib.Pricing.VarianceOptimalHedge
public import MathFinLib.Pricing.AttainableClaims
public import MathFinLib.Pricing.FTAP.FTAPComplete
-- General-Ω one-period FTAP (Föllmer–Schied §1.2 / one-period DMW, scalar)
public import MathFinLib.Pricing.FTAP.FTAPOnePeriod
-- General-Ω one-period FTAP, d assets (Esscher minimal-divergence EMM, full — finite-dim market)
public import MathFinLib.Pricing.FTAP.FTAPOnePeriodVector
-- One period, any probability space: optimal portfolios, no arbitrage and marginal utility
public import MathFinLib.Pricing.FTAP.OnePeriodUtility
-- Multi-period FTAP on a general space: no arbitrage is local, one-period densities paste, and
-- the Dalang–Morton–Willinger theorem: the reduction, pasting and the one-asset theorem
public import MathFinLib.Pricing.FTAP.NoArbitrageLocal
public import MathFinLib.Pricing.FTAP.DensityPasting
public import MathFinLib.Pricing.FTAP.TikhonovPotential
public import MathFinLib.Pricing.FTAP.ConditionalFibre
public import MathFinLib.Pricing.FTAP.ConditionalOnePeriod
public import MathFinLib.Pricing.FTAP.OnePeriodDrift
public import MathFinLib.Pricing.FTAP.DalangMortonWillinger
public import MathFinLib.Pricing.FTAP.PredictableHedge
public import MathFinLib.Pricing.FTAP.GeneralAttainability
public import MathFinLib.Pricing.FTAP.AttainabilityPrices
public import MathFinLib.Pricing.FTAP.GeneralSuperhedging
public import MathFinLib.Pricing.FTAP.MarketFTAP
public import MathFinLib.Pricing.FTAP.MartingaleRepresentation
public import MathFinLib.Pricing.FTAP.GridCompleteness
public import MathFinLib.Pricing.FTAP.TerminalClaim
public import MathFinLib.Pricing.FTAP.MartingaleLawDuality
public import MathFinLib.Pricing.FTAP.FatouSeparation
public import MathFinLib.Pricing.FTAP.ClaimExtension
public import MathFinLib.Pricing.FTAP.Continuous.TightGains
public import MathFinLib.Pricing.FTAP.Continuous.StableGains
public import MathFinLib.Pricing.FTAP.Continuous.TradingTransform
public import MathFinLib.Pricing.FTAP.Continuous.SwitchingCost
public import MathFinLib.Pricing.FTAP.Continuous.SwitchingProbability
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleLimit
public import MathFinLib.Pricing.FTAP.Continuous.StopLoss
public import MathFinLib.Pricing.FTAP.Continuous.TerminalGains
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleValue
public import MathFinLib.Pricing.FTAP.Continuous.SimpleGains
public import MathFinLib.Pricing.FTAP.Continuous.NoFreeLunch
public import MathFinLib.Pricing.FTAP.Continuous.LocalizedGains
public import MathFinLib.Pricing.FTAP.Continuous.BoundedHedge
public import MathFinLib.Pricing.FTAP.Continuous.ExactReplication
public import MathFinLib.Pricing.FTAP.Continuous.ReplicationValue
public import MathFinLib.Pricing.FTAP.Continuous.ExtremePricingLaw
public import MathFinLib.Pricing.FTAP.Continuous.TerminalDuality
public import MathFinLib.Pricing.FTAP.Continuous.LowerBoundedClaims
public import MathFinLib.Pricing.FTAP.Continuous.IntegrableClaims
public import MathFinLib.Pricing.FTAP.Continuous.PriceEndpoints
public import MathFinLib.Pricing.FTAP.Continuous.Market
public import MathFinLib.Pricing.FTAP.Continuous.PriceTransfer
public import MathFinLib.Pricing.FTAP.Continuous.ValuationTest
public import MathFinLib.Pricing.FTAP.Continuous.LawUniqueness
public import MathFinLib.Pricing.FTAP.Continuous.PricingLaw
public import MathFinLib.Pricing.FTAP.Continuous.BrownianPricing
public import MathFinLib.Pricing.FTAP.Continuous.BrownianPortfolio
public import MathFinLib.Pricing.FTAP.Continuous.BrownianHedge
public import MathFinLib.Pricing.FTAP.Continuous.BrownianClaim
public import MathFinLib.Pricing.FTAP.Continuous.BrownianCompleteness
public import MathFinLib.Pricing.FTAP.Continuous.Claims
public import MathFinLib.Pricing.FTAP.Continuous.Calibration
public import MathFinLib.Pricing.FTAP.Continuous.ContractValue
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleHedge
public import MathFinLib.Pricing.FTAP.Continuous.AtomicModel
public import MathFinLib.Pricing.FTAP.Continuous.DensityTest
public import MathFinLib.Pricing.FTAP.Continuous.GridCompleteness
public import MathFinLib.Pricing.FTAP.Continuous.IntegralGains
-- both fundamental theorems, superhedging and the optional decomposition with stochastic integrals
public import MathFinLib.Pricing.FTAP.Continuous.FatouClosed
public import MathFinLib.Pricing.FTAP.Continuous.GeneralGains
public import MathFinLib.Pricing.FTAP.Continuous.WealthClosed
public import MathFinLib.Pricing.FTAP.Continuous.DelbaenSchachermayer
public import MathFinLib.Pricing.FTAP.Continuous.JumpSuperhedging
public import MathFinLib.Pricing.FTAP.Continuous.SigmaMartingaleLaw
public import MathFinLib.Pricing.MarketPriceOfRisk
public import MathFinLib.Pricing.FTAP.Continuous.QuadraticHedge
public import MathFinLib.Pricing.FTAP.Continuous.IntegralCompleteness
public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecomposition
public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecompositionJumps
public import MathFinLib.Pricing.FTAP.Continuous.SellerPriceProcess
public import MathFinLib.Pricing.FTAP.Continuous.CompletenessJumps
public import MathFinLib.Probability.Analysis.BipolarL0
public import MathFinLib.Pricing.FTAP.SuperhedgingPolar
public import MathFinLib.Pricing.FTAP.FiniteMarket
public import MathFinLib.Pricing.FTAP.Semistatic
public import MathFinLib.Pricing.FTAP.QuotedGains
public import MathFinLib.Pricing.FTAP.SemistaticFinite
public import MathFinLib.Pricing.FTAP.SemistaticBounded
-- Phase 20: first-principles core derivations
public import MathFinLib.Pricing.NoArbitrageDerivations
-- Phase 1 (convex-duality unification): fundamental superhedging bound — every EMM prices a claim
-- at most its super-replication cost (the pricing-side companion of the coherent-risk
-- representation)
public import MathFinLib.Pricing.SuperhedgingDuality
public import MathFinLib.Pricing.Value
public import MathFinLib.Pricing.DCF.Corollaries
public import MathFinLib.Pricing.DCF.RiskNeutralValuation
public import MathFinLib.Pricing.DCF.DiscountedGains
public import MathFinLib.Pricing.DCF.FirmIncomeTax
public import MathFinLib.Pricing.DCF.TaxShield
public import MathFinLib.Pricing.DCF.TaxedValuation
public import MathFinLib.Pricing.DCF.AdjustmentFormulas
public import MathFinLib.Pricing.DCF.MarketPricing
public import MathFinLib.Pricing.DCF.MartingaleCashFlows
public import MathFinLib.Pricing.DCF.ProportionalValue
public import MathFinLib.Pricing.DCF.GordonGrowth
public import MathFinLib.Pricing.DCF.CashFlowChangeOfMeasure
public import MathFinLib.Pricing.DCF.ValuationEquivalence
public import MathFinLib.Pricing.DCF.Transversality
public import MathFinLib.Pricing.DCF.TransversalityUI
public import MathFinLib.Pricing.DCF.FundamentalValue
public import MathFinLib.Pricing.DCF.ConstantCostCounterexample
public import MathFinLib.Pricing.DCF.DCFValueUniqueness
public import MathFinLib.Pricing.DCF.MilesEzzellUniqueness
public import MathFinLib.Pricing.DCF.MilesEzzellExistence
public import MathFinLib.Pricing.DCF.MilesEzzellDeterministicExample
public import MathFinLib.Pricing.DCF.PerpetualAdjustmentProof
public import MathFinLib.Pricing.DCF.MilesEzzellResidual
public import MathFinLib.Pricing.DCF.BoundedPriceDividend
public import MathFinLib.Pricing.DCF.ExitLaw
public import MathFinLib.Pricing.DCF.FundedValuation
public import MathFinLib.Pricing.DCF.LaitenbergerLoeffler
public import MathFinLib.Pricing.DCF.TermwiseTransversality
public import MathFinLib.Pricing.DCF.PerpetualEquivalences
public import MathFinLib.Pricing.DCF.PositiveMartingaleExample
public import MathFinLib.Pricing.DCF.ScheduleValue
public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.UpperPrice
public import MathFinLib.Pricing.MonteCarlo
public import MathFinLib.Pricing.BondPrice
public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Pricing.ExerciseSuperhedge
public import MathFinLib.Pricing.OneDateMarket
public import MathFinLib.Pricing.StockPriceModel
public import MathFinLib.Pricing.RevealedMarket
public import MathFinLib.Pricing.RevealedMarketNotIntegrable
public import MathFinLib.Pricing.RevealedMarketGains
public import MathFinLib.Pricing.Parity
public import MathFinLib.Pricing.ParityBounds
public import MathFinLib.Pricing.StaticHedge
public import MathFinLib.Pricing.AutocallValue
public import MathFinLib.Pricing.DiscreteMarket
public import MathFinLib.Pricing.FundedHedge
public import MathFinLib.Pricing.VectorMarketCompleteness
public import MathFinLib.Pricing.IntegrableClaimCompleteness
-- The law of a Wiener-represented rate under the forward measure of a Wiener-represented account
public import MathFinLib.Pricing.WienerIntegralForwardMeasure
-- The change-of-numeraire drift rule for two numeraires whose logarithms are Wiener integrals
public import MathFinLib.Pricing.WienerIntegralNumeraireDrift

-- Models
public import MathFinLib.Models.BlackScholes.GaussianGirsanov
public import MathFinLib.Models.Forwards.TriangleArbitrage
public import MathFinLib.Models.ModelFree.CarrMadan
public import MathFinLib.Models.ModelFree.CarrMadanMarket
public import MathFinLib.Models.ModelFree.HedgingComparison
public import MathFinLib.Models.ModelFree.ModelFreeVariance
public import MathFinLib.Models.ModelFree.CarrMadanLaw
public import MathFinLib.Models.ModelFree.SemimartingaleHedging
public import MathFinLib.Models.ModelFree.SemimartingaleHedgingStability
public import MathFinLib.Models.ModelFree.StrikeStripTail
-- Phase 30 (Bridge A): BSCallHyp / BachelierHyp from IsPreBrownian
public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
-- Phase 31: Pricing entry points from IsPreBrownian (composite corollaries)
public import MathFinLib.Models.BlackScholes.PricingFromBrownian
-- Phase 32/33: Variance-swap equipartition sum of the log-price squared increments
-- Phase 34: Variance-swap QV limit theorem (realised-variance → σ²T as n → ∞)
-- Variance-swap drift immunity: realized variance → σ²T in L² for ANY drift
-- (consumes ItoProcessQV; strengthens phase 34 from expectation-level to L²)
public import MathFinLib.Models.ModelFree.VarianceSwapDriftImmunity
public import MathFinLib.Models.Rates.HullWhiteCalibration
public import MathFinLib.Models.Rates.HullWhiteBondPriceAt
public import MathFinLib.Models.Rates.HoLeeBondPrice
public import MathFinLib.Models.BlackScholes.MonteCarloMarket
public import MathFinLib.Models.BlackScholes.MonteCarloPricer
public import MathFinLib.Models.BlackScholes.MonteCarloGreeks
public import MathFinLib.Models.BlackScholes.MonteCarloVarianceReduction
-- Phase 45: Variance swap log-payoff and QV-limit form equivalence
public import MathFinLib.Models.ModelFree.VarianceSwapEquivalence
public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Models.BlackScholes.CallSpot
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.NormalizedCall
public import MathFinLib.Models.BlackScholes.PutGreeks
public import MathFinLib.Models.BlackScholes.Digital
public import MathFinLib.Models.BlackScholes.DigitalGreeks
public import MathFinLib.Models.BlackScholes.Dividends
public import MathFinLib.Models.BlackScholes.DividendsGreeks
-- Discrete dividends: the adjusted forward, the ex-date strike map, the escrowed forward
public import MathFinLib.Models.BlackScholes.DiscreteDividends
-- The discrete-dividend process layer: the affine recursion, the reinvestment ladder and
-- growth factor, the floor, the bounds and parity, the yield equivalence, the ex-date IV jump
public import MathFinLib.Models.BlackScholes.DividendProcess
public import MathFinLib.Models.BlackScholes.Forward
public import MathFinLib.Models.BlackScholes.ForwardStart
public import MathFinLib.Models.BlackScholes.HigherGreeks
public import MathFinLib.Models.BlackScholes.VolChainRule
-- The closed-form ladder of every k-th spot derivative of the call; the differentiated PDE at
-- the delta and gamma; the same ladder for the call's market price
public import MathFinLib.Models.BlackScholes.SpotDerivativeLadder
public import MathFinLib.Models.BlackScholes.StrikeGreeks
-- The Gocsei-Sahel spot/strike proxy for a discrete dividend: the first dividend
-- sensitivity as the smoothed delta, and the first-order proxy theorem
public import MathFinLib.Models.BlackScholes.SpotStrikeProxy
-- Local-vol skew of a tilted smile surface via Dupire's ratio; the rule of two
public import MathFinLib.Models.LocalVol.ForwardSmile
public import MathFinLib.Models.LocalVol.SVIComparison
public import MathFinLib.Models.LocalVol.MarketCallSurface
-- The time value of a call is half the mean local time of the price at the strike
public import MathFinLib.Models.LocalVol.CallTimeValue
public import MathFinLib.Models.BlackScholes.PutStrikeConvexity
public import MathFinLib.Models.BlackScholes.AsianInequality
public import MathFinLib.Models.BlackScholes.AsianMarket
public import MathFinLib.Models.BlackScholes.AsianArithmeticAverageStrike
-- Geometric-average Asian: two-date log-driver is Gaussian with the covariance-sum variance
public import MathFinLib.Models.BlackScholes.AsianGeometric
-- Geometric-average Asian: n-date driver law + closed-form price via effective-BS reduction
public import MathFinLib.Models.BlackScholes.AsianGeometricN
public import MathFinLib.Models.BlackScholes.ImpliedVolatility
-- Implied volatility for every arbitrage-free price: the sigma -> 0+ limit, existence on
-- the whole no-arbitrage range, the impliedVol function, and bisection at a threshold
public import MathFinLib.Models.BlackScholes.ImpliedVolExistence
-- Bracketed iteration with a Newton proposal for the implied volatility: the proposal kept
-- inside a straddling bracket, with the enclosure, the halving and the convergence of bisection
public import MathFinLib.Models.BlackScholes.ImpliedVolNewton
-- The spot and maturity limits of the call closed form: deep in the money, deep out of the
-- money, and the perpetual limit, completing the volatility limits above
public import MathFinLib.Models.BlackScholes.PriceLimits
-- SABR (Hagan-Kumar-Lesniewski-Woodward 2002) lognormal implied-vol asymptotic
-- approximation: eq. 2.17 -> eq. 2.18 as K -> f, backbone law, ATM Black-76 price
public import MathFinLib.Models.StochVol.SABRImpliedVol
-- Le Floc'h-Kennedy SABR building blocks: y(k) -> -log(F/k) as beta -> 1,
-- Dint -> -y/alpha as nu -> 0 (the removable singularities of the closed forms)
public import MathFinLib.Models.StochVol.SABRFlochKennedyLimits
-- the SABR model absorbed at zero: existence and pathwise uniqueness for beta in [0, 1), and the
-- expansion of -log P(F_T >= f0 e^k) up to o(k^(3/2)) for correlation in (-1, 0]
public import MathFinLib.Models.StochVol.SABR.WellPosedness
public import MathFinLib.Models.StochVol.SABR.RightTail
-- the CEV model absorbed at zero: existence, the law of the price and the European call through
-- the noncentral chi-squared law
public import MathFinLib.Models.LocalVol.CEV.Model
public import MathFinLib.Models.LocalVol.CEV.TransitionLaw
public import MathFinLib.Models.LocalVol.CEV.CallPrice
public import MathFinLib.Models.BlackScholes.LognormalMoments
public import MathFinLib.Models.ModelFree.VarianceSwap
-- gamma swap: replication payoff, its 1/K strip in a market, fair strike
-- (consumes CarrMadanMarket; a sibling of the variance swap's 1/K^2 log strip)
public import MathFinLib.Models.ModelFree.GammaSwap
-- the volatility-swap fair strike under an assumed lognormal law of realized variance
public import MathFinLib.Models.ModelFree.VolatilitySwapLognormal
-- Merton (1976) jump-diffusion: Poisson-mixture price, compensation
-- identity, parity (consumes Probability.Jumps.PoissonPgf + Call/Put formulas)
public import MathFinLib.Models.Jumps.MertonJumpDiffusion
public import MathFinLib.Models.Jumps.MertonPrices
-- Merton dominance (jump risk is never free: vega + gamma/Jensen channels)
-- and the classic Λ′ = Λ(1+k) display (rate-shift identity)
public import MathFinLib.Models.Jumps.MertonDominance
public import MathFinLib.Models.Jumps.MertonClassicDisplay
-- Merton's model derived: the jump-diffusion terminal price (Gaussian diffusion,
-- Poisson count, i.i.d. lognormal jumps) prices to the Poisson mixture
-- Merton Greeks: delta, gamma, vega as Poisson mixtures of Black–Scholes Greeks
public import MathFinLib.Models.Jumps.MertonGreeks
-- Merton's strike derivatives: the digital series and the density series (Poisson mixtures of
-- Black–Scholes digitals and of lognormal density formulas), and Merton's Breeden–Litzenberger
public import MathFinLib.Models.Jumps.MertonStrikeGreeks
-- Jump-diffusions with an arbitrary jump law: the mixing formula, the
-- compound-Poisson compensator, and Merton's formula for a general jump law
public import MathFinLib.Models.Jumps.JumpDiffusionMixing
-- Compensated jumps lift the Black–Scholes implied volatility strictly above σ
public import MathFinLib.Models.Jumps.JumpImpliedVol
-- The Ju-Zhong quadratic approximation's r -> 0 limit: the pre-fix and post-fix
-- closed forms agree for every r != 0, and agree in the limit as r -> 0 too
public import MathFinLib.Models.BlackScholes.American.JuZhongZeroRateLimit
-- The canonical jump-diffusion model: the hypotheses are satisfiable for every
-- expected jump count and jump law, and the call depends only on these two
public import MathFinLib.Models.Jumps.JumpDiffusionCanonical
-- The jump-diffusion price process: discounted, a martingale exactly at the compensated drift
public import MathFinLib.Models.Jumps.JumpDiffusionProcess
public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Models.Jumps.JumpDiffusionPrice
public import MathFinLib.Models.Jumps.JumpDiffusionIto
public import MathFinLib.Models.Jumps.JumpDiffusionMeasureChange
public import MathFinLib.Models.Jumps.KouJumpDiffusion
public import MathFinLib.Models.Jumps.JumpDiffusionCarrMadan
-- Option prices at intermediate dates: a function of the current price and the
-- remaining maturity
public import MathFinLib.Models.Jumps.JumpDiffusionOptionPrices
public import MathFinLib.Models.BlackScholes.GaussianSmoothing
public import MathFinLib.Models.Jumps.JumpDiffusionMerton
-- The call price from the transform of the log price (Carr–Madan), and the inversion behind it
public import MathFinLib.Probability.Fourier.ShiftedKernelInversion
public import MathFinLib.Pricing.Fourier.FourierCallPrice
public import MathFinLib.Models.Jumps.JumpDiffusionBrownian
-- Scaling a jump-diffusion; the exponential martingales e^{θX_t − κ(θ)t} for the Laplace
-- exponent κ (where the jump law has the moment of order θ); power claims at each date
public import MathFinLib.Models.Jumps.JumpDiffusionExponent
-- The Esscher transform of a jump-diffusion log-return law: again a jump-diffusion law when the
-- jump law's moment-generating function is finite at θ; Esscher pricing is Merton's formula for
-- the tilted jumps, and Black–Scholes without jumps
public import MathFinLib.Models.Jumps.JumpDiffusionEsscher
-- When an interest rate has an Esscher parameter, also without a Gaussian part: for every rate
-- exactly one if and only if σ ≠ 0 or there are jumps of both signs
public import MathFinLib.Models.Jumps.JumpDiffusionEsscherParameter
-- The law at one date determines the drift, σ² and the Lévy measure off 0 (Lévy–Khintchine
-- uniqueness for jump laws whose moment-generating function is finite near 0)
public import MathFinLib.Models.Jumps.JumpDiffusionIdentifiability
-- Incompleteness at one date: for σ ≠ 0 the Esscher law and the Merton measure are both
-- equivalent to the physical law (with any drift) and compensated, yet price some call
-- differently when the jumps are nontrivial
public import MathFinLib.Models.Jumps.JumpDiffusionIncompleteness
public import MathFinLib.Models.Jumps.Market
-- The Esscher measure of the process: up to the horizon it is a jump-diffusion with the tilted
-- characteristics, exactly one such measure prices the stock if σ ≠ 0 or there are jumps of both
-- signs, and the market has a pricing measure if and only if one of them is one
public import MathFinLib.Models.Jumps.JumpDiffusionEsscherProcess
public import MathFinLib.Models.Jumps.KouEsscher
-- The log-return law is a Gaussian mixture; with σ ≠ 0 and τ > 0 it has a continuous density, so
-- no atoms, and with σ = 0 it has an atom at bτ; the tail of a law with a density is
-- differentiable where the density is continuous; the law of the price Seʸ has the density
-- f(log(K/S))/K
public import MathFinLib.Models.Jumps.JumpDiffusionDensity
-- Digital options and Breeden–Litzenberger with jumps: for σ ≠ 0 and τ > 0 the strike derivative
-- of the call price is minus the digital price and the second one is the discounted density of the
-- price; without jumps, at the drift r − σ²/2, these are e^{−rτ}Φ(d₂) and lognormalTerminalPDF;
-- with Gaussian log-jumps, Merton's digital and density series; with σ = 0 the call price has a
-- kink at the strike Se^{bτ}; lognormalTerminalPDF and mertonTerminalPDF as densities of the price
public import MathFinLib.Models.Jumps.JumpDiffusionDigital
-- Strict convexity in the strike: the call price is convex under any law, and strictly convex
-- where the law charges every interval; with σ ≠ 0 and τ > 0 the jump-diffusion density is
-- positive, so with S > 0 and a finite forward the call price is strictly convex on (0, ∞) for
-- any jump law, and so are the Black–Scholes price and Merton's series
public import MathFinLib.Models.Jumps.JumpDiffusionStrikeConvexity
-- The mean, variance and second moment of the jump-diffusion log-return, from the first two
-- derivatives at 0 of its cumulant generating function κ(θ)τ
public import MathFinLib.Models.Jumps.JumpDiffusionMoments
-- Variance swaps with jumps: at the compensated drift the log contract has expected payoff
-- σ² + 2ΛE[eᴶ − 1 − J], which differs from the variance per unit time σ² + ΛE[J²] by the jump
-- bias 2ΛE[eᴶ − 1 − J − J²/2], ≤ 0 for jumps ≤ 0 and < 0 if moreover Λ > 0 and the jumps are
-- negative with positive probability. On the process, under a measure that makes the discounted
-- price a martingale, the log contract minus the expected realized variance per unit time along
-- n + 1 equal steps of [0, T] is the jump bias less (b + ΛE[J])²T/(n + 1), at every n, so it tends
-- to the jump bias; Black–Scholes (Brownian motion) is a corollary on the process, and Merton's
-- Gaussian jumps a corollary at the level of the law (log contract against Var[Y]/τ)
public import MathFinLib.Models.Jumps.JumpDiffusionVarianceSwap
public import MathFinLib.Models.Bachelier.Bachelier
public import MathFinLib.Models.Bachelier.BachelierSpread
public import MathFinLib.Models.Bachelier.BachelierGreeks
public import MathFinLib.Models.Bachelier.BachelierMarket
public import MathFinLib.Models.Bachelier.Completeness
public import MathFinLib.Models.Bachelier.CorrelatedProduct
public import MathFinLib.Models.BlackScholes.Chooser
public import MathFinLib.Models.ModelFree.AdaptedHedging
public import MathFinLib.Models.ModelFree.SemistaticDuality
public import MathFinLib.Models.ModelFree.Spreads
-- Call spreads tend to the digital, so call prices at every strike determine the law (the first-
-- order Breeden–Litzenberger, for any law with a finite mean); the call price is differentiable
-- in the strike exactly where the law has no atom, and there its derivative is minus the digital
public import MathFinLib.Models.ModelFree.CallSpreadDigital
public import MathFinLib.Models.BlackScholes.DeltaHedge
public import MathFinLib.Models.LocalVol.Dupire
public import MathFinLib.Models.LocalVol.DupireDiscounted
-- The Heston 2D affine transform at the generator/PDE level: the rho-shifted Riccati
-- closed forms, the pricing PDE, and the gated real-moment profile
public import MathFinLib.Models.StochVol.Heston
-- The Heston transform at vanishing vol-of-vol: the Black-Scholes moment with the integrated
-- deterministic variance
public import MathFinLib.Models.StochVol.HestonSmallVolOfVol
-- The Heston Riccati system at complex u in the little-Heston-trap branch (D, C and the PDE for
-- the characteristic-function transform), and its agreement with the real Möbius closed forms
public import MathFinLib.Models.StochVol.HestonCharacteristic
public import MathFinLib.Models.StochVol.HestonCharacteristicReal
-- The Heston state, its pricing equation and the characteristic function of its log-price
public import MathFinLib.Models.StochVol.Heston.State
public import MathFinLib.Models.StochVol.Heston.PricingEquation
public import MathFinLib.Models.StochVol.Heston.LogSpotCharacteristic
public import MathFinLib.Models.StochVol.Bates
-- The Heston transform at zero maturity: the Riccati flows vanish at τ = 0 and the
-- profile degenerates to the point-mass mgf (the undiscounted-payoff convention)
public import MathFinLib.Models.BlackScholes.Lookback
public import MathFinLib.Models.BlackScholes.BarrierReflection
public import MathFinLib.Models.BlackScholes.BarrierParity
public import MathFinLib.Models.BlackScholes.BinaryBarrierOption
-- Also consumes the bivariate normal CDF (Probability/Gaussian/BivariateNormalCDF),
-- like Stulz/Heynen-Kat below
public import MathFinLib.Models.BlackScholes.PartialTimeBarrierOption
-- Spatial and time-volatility scaling of the Black–Scholes call
public import MathFinLib.Models.BlackScholes.ScalingInvariance
-- Broadie–Glasserman–Kou barrier shift for discretely monitored down-and-out calls
public import MathFinLib.Models.BlackScholes.DiscreteBarrierCorrection
public import MathFinLib.Models.BlackScholes.PowerOption
public import MathFinLib.Models.ModelFree.BreedenLitzenberger
public import MathFinLib.Models.BlackScholes.BisectionIV
-- Structural / principle modules:
public import MathFinLib.Models.BlackScholes.StrikeConvexity
public import MathFinLib.Models.BlackScholes.SpotConvexity
public import MathFinLib.Models.BlackScholes.PayoffFlow
public import MathFinLib.Models.BlackScholes.PathwiseRho
public import MathFinLib.Models.BlackScholes.MalliavinDelta
public import MathFinLib.Models.ModelFree.PriceBounds
public import MathFinLib.Models.ModelFree.CallPriceFunction
public import MathFinLib.Models.ModelFree.MarketCallPrice
public import MathFinLib.Models.ModelFree.StaticHedgeMarket
public import MathFinLib.Models.ModelFree.RoperConverse
-- Phase 13 additions:
-- Quanto correction derived from a joint-Gaussian FX model (Girsanov-grounded)
public import MathFinLib.Models.BlackScholes.QuantoGrounding
public import MathFinLib.Models.BlackScholes.QuantoOption
public import MathFinLib.Models.BlackScholes.NewtonConvergence
public import MathFinLib.Models.Forwards.Black76
public import MathFinLib.Models.Forwards.Black76Greeks
public import MathFinLib.Models.Forwards.SchwartzOneFactor
public import MathFinLib.Models.Forwards.SchwartzSmith
-- Phase 13 additions:
public import MathFinLib.Models.Binomial.Model
public import MathFinLib.Models.Binomial.American
public import MathFinLib.Models.Binomial.AmericanMarket
public import MathFinLib.Models.Binomial.AmericanHedge
public import MathFinLib.Models.Binomial.AmericanPutPremium
public import MathFinLib.Models.Binomial.AmericanLimit
public import MathFinLib.Models.Binomial.CRRConvergence
public import MathFinLib.Models.Binomial.DriftLimit
public import MathFinLib.Models.Binomial.Bermudan
public import MathFinLib.Models.Binomial.MartingaleRepresentation
public import MathFinLib.Models.Binomial.EuropeanReplication
public import MathFinLib.Models.Binomial.FlipPaths
-- The two-asset binomial tree with correlated moves
public import MathFinLib.Models.Binomial.CorrelatedTree
-- Phase 13 additions:
public import MathFinLib.Models.Binomial.Girsanov
-- Phase 14: real new theorems
public import MathFinLib.Models.Binomial.MertonAmericanCallTree
public import MathFinLib.Models.Binomial.AmericanParity
public import MathFinLib.Models.Binomial.ReplicatingUniqueness
public import MathFinLib.Models.BlackScholes.GreekSigns
-- Phase 16: reflection-principle algebraic core (André 1887)
public import MathFinLib.Models.Binomial.PathReflection
-- Barrier-option counting: reflection card identity + maximal-distribution (running-max law)
public import MathFinLib.Models.Binomial.BarrierReflection
public import MathFinLib.Models.Binomial.BarrierMarket
-- Phase 19: Snell envelope characterization of americanPrice
public import MathFinLib.Models.Binomial.SnellEnvelope
-- Phase 43: Binomial up-probability as two-state FTAP EMM
public import MathFinLib.Models.Binomial.BinomialFromFTAP
-- Phase 44: CRR binomial scheme as discrete-Itô process (drift + QV limits)
public import MathFinLib.Models.Binomial.CRRDiscreteIto
-- CRR → BS characteristic-function convergence (the distributional CLT heart)
public import MathFinLib.Models.Binomial.CRRCharFun
-- CRR → BS in literal closed form `S₀Φ(d₁) − Ke^{−rT}Φ(d₂)` (Φ-landing corollary)
public import MathFinLib.Models.Binomial.CRRClosedForm
public import MathFinLib.Models.Binomial.CRRDigital
public import MathFinLib.Models.Binomial.CRRFourierUpper
public import MathFinLib.Models.BlackScholes.RiskNeutralProbabilities
-- Phase 22: delta as stock-numeraire probability (Φ(d_1) = Q^(S)(S_T > K))
public import MathFinLib.Models.BlackScholes.StockNumeraire
public import MathFinLib.Models.BlackScholes.GaussianExerciseTilt
-- Phase 24: powered call closed form via reduction to BS-call (effective spot/vol)
public import MathFinLib.Models.BlackScholes.PowerCall
public import MathFinLib.Models.BlackScholes.PerpetualPowerStream
-- BS-family Garman normal form (`V = A·Φ(d_1) − K·DF·Φ(d_2)`): the single
-- numéraire-parameterised template consumed by ExchangeOption, Black-76, KMVMerton
public import MathFinLib.Models.BlackScholes.GarmanNormalForm
-- Basket option pricing via moment-matching to a single lognormal (approximation)
public import MathFinLib.Models.BlackScholes.BasketMomentMatching
public import MathFinLib.Models.BlackScholes.ExchangeOption
-- Two-asset closed forms (Stulz rainbow, Heynen–Kat barrier) on the bivariate normal CDF
public import MathFinLib.Models.BlackScholes.StulzTwoAssetRainbow
public import MathFinLib.Models.BlackScholes.StulzDerivation
public import MathFinLib.Models.BlackScholes.HeynenKatTwoAssetBarrier
public import MathFinLib.Models.BlackScholes.HeynenKatValuation
-- Margrabe BSCallHyp grounding from a joint two-GBM gaussian model (leap-3 closure)
public import MathFinLib.Models.BlackScholes.MargrabeGrounding
-- Kirk's (1995) approximation for spread options (K ≠ 0), a Garman-normal-form instance
public import MathFinLib.Models.BlackScholes.KirkSpreadApproximation
-- Phase 25: chooser option as call + put portfolio via PCP at chooser date
public import MathFinLib.Models.BlackScholes.ChooserComposition
public import MathFinLib.Models.BlackScholes.ChooserMarkov
-- Phase 46: BS PDE derived from Itô drift + no-arbitrage
public import MathFinLib.Models.BlackScholes.PDEFromIto
-- Feynman–Kac → BS PDE keystone (step 2: the FK price representation)
public import MathFinLib.Models.BlackScholes.PDEFromFeynmanKac
-- Phase 40: Itô lemma L¹-expectation form applied to GBM log (mean + variance)
public import MathFinLib.Models.BlackScholes.GBMLogMoments
public import MathFinLib.Models.Rates.ZCB
public import MathFinLib.Models.Rates.CouponBonds
public import MathFinLib.Models.Rates.Immunization
public import MathFinLib.Models.Rates.ConvexityImmunization
public import MathFinLib.Models.Rates.YieldCurve
public import MathFinLib.Models.Rates.Bootstrapping
public import MathFinLib.Models.Credit.Credit
-- First-to-default: basket intensity = Σ single-name intensities
-- (bridges Probability.Laws.ExpMin into the Credit vocabulary)
public import MathFinLib.Models.Credit.FirstToDefault
public import MathFinLib.Models.Rates.MacaulayModified
public import MathFinLib.Models.Credit.HazardCurve
public import MathFinLib.Models.Rates.ForwardRate
public import MathFinLib.Models.Rates.TimingAdjustment
-- Phase 13 additions:
public import MathFinLib.Models.Credit.KMVMerton
public import MathFinLib.Models.Credit.BlackCox
-- Phase 21: first-principles duration-as-price-sensitivity
public import MathFinLib.Models.Rates.DurationSensitivity
-- Phase 22: first-principles convexity-as-second-derivative
public import MathFinLib.Models.Rates.ConvexitySensitivity
-- Phase 27: KMV-Merton structural derivation (probabilistic content of `kmvPD`)
public import MathFinLib.Models.Credit.KMVMertonStructural
public import MathFinLib.Models.Credit.MertonMarket
-- The two-equation calibration of the Merton model
public import MathFinLib.Models.Credit.MertonCalibration
public import MathFinLib.Models.Credit.MertonCalibrationUniqueness
public import MathFinLib.Models.Credit.MertonEquityDynamics
public import MathFinLib.Models.Credit.MertonSpread
-- Phase 28: CDS fair spread under time-varying hazard (cash-flow balance)
public import MathFinLib.Models.Credit.CDSTimeVarying
public import MathFinLib.Models.Credit.ContinuousPremium
public import MathFinLib.Models.Credit.Cox
-- The default time with a random intensity, and the pricing of claims subject to default
public import MathFinLib.Models.Credit.CoxConstruction
-- Li's Gaussian-copula model of default times
public import MathFinLib.Models.Credit.LiModel
-- Survival with a Cox–Ingersoll–Ross intensity
public import MathFinLib.Models.Credit.CIRIntensity
-- Default-time density of a deterministic hazard curve (law of τ as Lebesgue density)
public import MathFinLib.Models.Credit.DefaultDensity
-- Recovery is not identifiable from the CDS spread; the piecewise-constant hazard bootstrap
public import MathFinLib.Models.Credit.HazardBootstrap
-- Jensen's inequality for the mixed survival: a random intensity survives better than its mean
public import MathFinLib.Models.Credit.MixedHazardJensen
-- Callable convertible bond on the binomial tree with default, as the value of a game
public import MathFinLib.Models.Credit.ConvertibleBond
-- CVA under exposure independent of default (Fubini reduction; Gaussian expected exposure in
-- closed form)
public import MathFinLib.Models.Credit.CVA
public import MathFinLib.Models.Credit.JointCVA
-- DVA from CVA: negate the exposure, swap in the bank's own default time; DVA as the integral
-- of the expected negative exposure
public import MathFinLib.Models.Credit.DVA
-- Deterministic funding discount: the unit-stream integral factors through the risky annuity
-- at the funding rate (uncollateralised, continuous funding, no recursion)
public import MathFinLib.Models.Credit.Funding
-- Phase 41: Vasicek SDE closed-form (full SDE, mean + variance)
public import MathFinLib.Models.Rates.VasicekSDE
-- Itô→pricing bridge: Vasicek terminal law derived (Wiener integral is Gaussian)
public import MathFinLib.Models.Rates.VasicekSDEGaussian
-- Sum of two squared OU fluctuations: mean θ(1 − e^{−kt}) + v₀e^{−kt}, the borderline CIR mean
public import MathFinLib.Models.Rates.CIRSquaredOU
-- Vasicek zero-coupon bond price: the affine term structure (Gaussian Laplace transform)
public import MathFinLib.Models.Rates.VasicekBondPrice
-- Vasicek bond price at t > 0: the conditional discount factor is affine in the short rate
public import MathFinLib.Models.Rates.VasicekBondPriceAt
-- The Vasicek bond market: bank-account numéraire, zero-coupon bond, reference measure prices it
public import MathFinLib.Models.Rates.VasicekMarket
-- Vasicek real-world vs. risk-neutral terminal mean; an Esscher tilt reproducing the
-- risk-neutral terminal law
public import MathFinLib.Models.Rates.VasicekMarketPDE
public import MathFinLib.Models.Rates.VasicekMarketPriceOfRisk
-- The Gaussian short rate solves its SDE, and the bond price satisfies dP/P = r dt - B sigma dB
public import MathFinLib.Models.Rates.GaussianShortRateSDE
-- Vasicek bond price as κ → 0⁺: the three-term cancellation limit to the driftless model
public import MathFinLib.Models.Rates.VasicekZeroMeanReversionLimit
-- The Nelson–Siegel/Svensson zero-rate at vanishing decay: the loading tends
-- to 1, the zero rate to c0 + c1, the Svensson second term to 0 (the guarded-limit values)
-- CIR loadings: B solves the Riccati equation, A solves A' = −κθB
public import MathFinLib.Models.Rates.CIRRiccati
-- The CIR bond formula is the discounted expectation, and a price in the short-rate market
public import MathFinLib.Models.Rates.CIRBondPrice
-- The Black–Scholes forward price under the T-forward measure
public import MathFinLib.Models.Rates.ForwardMeasure
-- Inflation is FX: the zero-coupon inflation swap and the YoY convexity
public import MathFinLib.Models.Rates.Inflation
public import MathFinLib.Models.Rates.OvernightCompounding
public import MathFinLib.Models.Rates.JarrowYildirim
-- Jarrow-Yildirim: the identification and the real-rate drift shift (eq. 17.9)
public import MathFinLib.Models.Rates.JarrowYildirimDynamics
public import MathFinLib.Models.Rates.JarrowYildirimDrift
public import MathFinLib.Models.Rates.JarrowYildirimVariance
public import MathFinLib.Models.Rates.JarrowYildirimCurves
-- ABCD instantaneous volatility: closed-form integrated variance over a window
public import MathFinLib.Models.Rates.ABCDVolatility
-- GSR (Gaussian short rate): two-piece piecewise-constant-volatility bond price
public import MathFinLib.Models.Rates.GSRPiecewiseVol
public import MathFinLib.Models.Rates.GSRBondPriceAt
-- GSR with an n-piece piecewise-constant volatility, its forward-measure law and bond put
public import MathFinLib.Models.Rates.GSRPiecewiseVolN
-- LSV calibration: the leverage-posterior core (L²·E[v | S = K] = σ_loc²)
public import MathFinLib.Models.StochVol.LSVLeverage
-- Upstream (Degenne BrownianMotion) modules consumed ONLY by benchmark
-- wrappers, imported here so `lake build` puts them in the build graph —
-- nothing else in MathFinLib/ imports them, and a snippet import of an unbuilt
-- module fails with a silently-empty environment (found 2026-06-05 via
-- cm-thm-4.3.7; its sibling cm-thm-4.3.9 works only because
-- Probability/Martingales/LpContinuousMartingaleConvergence imports Degenne's DoobLp).
public import MathFinLib.Models.Rates.InterestRateSwap
public import MathFinLib.Models.Rates.CMS
public import MathFinLib.Models.Rates.FRA
public import MathFinLib.Models.Rates.DeterministicCurve
public import MathFinLib.Models.Rates.DeterministicMarket
public import MathFinLib.Models.Rates.NelsonSiegelSvensson
public import MathFinLib.Models.BlackScholes.BlackScholes
public import MathFinLib.Models.BlackScholes.BlackScholesExchange
public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Models.BlackScholes.BlackScholesAsian
-- Barrier claims with a window from the start of the life: the image formula for any payoff, and the
-- market price under every pricing measure
public import MathFinLib.Models.BlackScholes.BarrierClaimPrice
public import MathFinLib.Models.BlackScholes.ContinuousBarrierPrice
public import MathFinLib.Models.BlackScholes.CompoundOption
public import MathFinLib.Models.BlackScholes.GapOption
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Models.BlackScholes.BlackScholesChooser
public import MathFinLib.Models.BlackScholes.BlackScholesHedge
public import MathFinLib.Models.BlackScholes.BlackScholesContractHedge
public import MathFinLib.Models.BlackScholes.BlackScholesTimeValue
public import MathFinLib.Models.BlackScholes.BlackScholesStockHedge
public import MathFinLib.Models.BlackScholes.BlackScholesPhysical
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.GirsanovDriver
public import MathFinLib.Models.BlackScholes.Completeness
public import MathFinLib.Models.BlackScholes.PriceProcess
public import MathFinLib.Models.BlackScholes.RunningMinimumDrift
-- The Black–Scholes delta hedge is self-financing: the product rule with the factor e^{rt}
public import MathFinLib.Models.BlackScholes.BlackScholesSelfFinancing
-- The call hedge settled at expiry, and rebalanced on a finite grid: its error and second moment
public import MathFinLib.Models.BlackScholes.DiscreteHedge
public import MathFinLib.Models.BlackScholes.DiscreteHedgeMoments
public import MathFinLib.Models.BlackScholes.DiscreteHedgeIsometry
public import MathFinLib.Models.BlackScholes.DiscreteHedgeGamma
-- The replicating holding in the stock is the delta
public import MathFinLib.Models.BlackScholes.BlackScholesStockDelta
public import MathFinLib.Models.BlackScholes.PathwiseDeltaFlow
public import MathFinLib.Models.BlackScholes.ArbitrageFreePrice
public import MathFinLib.Models.Binomial.Binomial
public import MathFinLib.Models.Binomial.BinomialCompleteMarket
public import MathFinLib.Models.Binomial.BinomialLimit
public import MathFinLib.Models.Binomial.CRRInvariance
public import MathFinLib.Models.Binomial.Market
public import MathFinLib.Models.LocalVol.TimeDependentVol
public import MathFinLib.Models.Rates.Caplet
public import MathFinLib.Models.Rates.LiborMartingale
public import MathFinLib.Models.Rates.LiborMarketModel
public import MathFinLib.Models.Rates.LiborMarketMeasure
public import MathFinLib.Models.Rates.LiborMarketCaplet
public import MathFinLib.Models.Rates.BermudanClaims
public import MathFinLib.Models.Rates.CMSContract
public import MathFinLib.Models.Rates.CMSAdjustment
public import MathFinLib.Models.Rates.ConvexityAdjustment
public import MathFinLib.Models.Rates.ShortRate
public import MathFinLib.Models.Rates.TwoFactorShortRate
public import MathFinLib.Models.Rates.ShortRateMarket
public import MathFinLib.Models.Rates.VasicekBond
public import MathFinLib.Models.Rates.HullWhiteBond
public import MathFinLib.Models.Rates.GSRBond
public import MathFinLib.Models.Rates.Jamshidian
public import MathFinLib.Models.Credit.DefaultTime
public import MathFinLib.Models.Credit.DefaultTimeMesh
-- The accrual convention on the grid CDS: the risky annuity, CS01, jump to default, and the
-- first-order mesh bounds for the payment-convention cost
public import MathFinLib.Models.Credit.DefaultTimeAccrual
public import MathFinLib.Models.Credit.Recovery
-- Continuous-time American put option exercise-boundary geometry
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PhysicalBoundaryConvexity
public import MathFinLib.Models.BlackScholes.American.Stopping.Verification.PlanePartial
public import MathFinLib.Models.BlackScholes.American.Stopping.Value.AEHorizonValue
public import MathFinLib.Models.BlackScholes.American.Stopping.Perpetual.PerpetualPut
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.AugmentedValue
public import MathFinLib.Models.BlackScholes.American.Stopping.Localization.LocalPriceIto
-- The American put exercise boundary tends to the strike at expiry
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryExpiryLimit
-- Exercise-boundary hypertranscendence and the classical solution in the dividend-put market
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.MarketStatement
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.MarketPriceC1
public import MathFinLib.Models.BlackScholes.American.LateMaturity.PhysicalTailConvexity
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.CompleteMonotonicity
-- The Andersen-Lake-Offengenden QD+ fixed-point quadrature integrand's endpoint
-- limits, and that differentiability of the boundary cannot be weakened to continuity
public import MathFinLib.Models.BlackScholes.American.AmericanQDPlusLimits
-- The SVI no-butterfly certificate (Robert Martin, #174)
public import MathFinLib.Models.ModelFree.SVI.Parametrisation.Admissibility
public import MathFinLib.Models.ModelFree.SVI.Certificate.Assembly
public import MathFinLib.Probability.Analysis.RealRoots.AssociatedTrace
public import MathFinLib.Models.ModelFree.SVI.Durrleman.BlackScholesBridge
public import MathFinLib.Models.ModelFree.SVI.Durrleman.BlackSmile
public import MathFinLib.Models.ModelFree.SVI.Durrleman.CallConvexity
public import MathFinLib.Models.ModelFree.SVI.Certificate.ClearedSignature
public import MathFinLib.Probability.Analysis.RealRoots.Companion
public import MathFinLib.Probability.Analysis.ConvexKink
public import MathFinLib.Probability.Analysis.ConvexSequences
public import MathFinLib.Probability.Analysis.RealRoots.CriticalPoints
public import MathFinLib.Models.ModelFree.SVI.Certificate.DegreeProgram
public import MathFinLib.Models.ModelFree.SVI.Certificate.Denominators
public import MathFinLib.Models.ModelFree.SVI.Parametrisation.Derivatives
public import MathFinLib.Models.ModelFree.SVI.Certificate.DomainFormula
public import MathFinLib.Models.ModelFree.SVI.SigmaZero.ExtendedFormula
public import MathFinLib.Models.ModelFree.SVI.Certificate.FiniteCertificate
public import MathFinLib.Probability.Analysis.RealRoots.HermiteIdentity
public import MathFinLib.Probability.Analysis.RealRoots.ImaginaryTraceSignature
public import MathFinLib.Models.ModelFree.SVI.Market.MarketRealisation
public import MathFinLib.Models.ModelFree.SVI.Market.NaturalJW
public import MathFinLib.Models.ModelFree.SVI.Certificate.Matrices
public import MathFinLib.Models.ModelFree.SVI.Certificate.MatrixCertificate
public import MathFinLib.Probability.Analysis.RealRoots.MatrixSignature
public import MathFinLib.Probability.Analysis.RealRoots.NilpotentSquareRoot
public import MathFinLib.Models.ModelFree.SVI.Certificate.ParameterPolynomials
public import MathFinLib.Models.ModelFree.SVI.Certificate.Polynomial
public import MathFinLib.Models.ModelFree.SVI.Certificate.PolynomialCertificate
public import MathFinLib.Probability.Analysis.RealRoots.ProductSignature
public import MathFinLib.Probability.Analysis.RealRoots.QuadraticRay
public import MathFinLib.Probability.Analysis.RealRoots.QuadraticRootSignature
public import MathFinLib.Probability.Analysis.RealRoots.QuotientProduct
public import MathFinLib.Probability.Analysis.RealRoots.RankOneSignature
public import MathFinLib.Probability.Analysis.RealRoots.RealIrreducibles
public import MathFinLib.Probability.Analysis.RealRoots.RealRootSignature
public import MathFinLib.Probability.Analysis.RealRoots.RealRootTrace
public import MathFinLib.Models.ModelFree.SVI.Parametrisation.Reduction
public import MathFinLib.Models.ModelFree.SVI.SigmaZero.SigmaZeroCertificate
public import MathFinLib.Models.ModelFree.SVI.SigmaZero.SigmaZeroConvexity
public import MathFinLib.Models.ModelFree.SVI.SigmaZero.SigmaZeroDerivatives
public import MathFinLib.Models.ModelFree.SVI.Certificate.SignFormula
public import MathFinLib.Probability.Analysis.RealRoots.SignVariations
public import MathFinLib.Models.ModelFree.SVI.Certificate.SignatureProgram
public import MathFinLib.Probability.Analysis.RealRoots.TraceForm
public import MathFinLib.Probability.Analysis.RealRoots.TraceSignature
-- The SVI tail condition d₊ → −∞ iff b(1+ρ) < 2, and the butterfly-free sign formula
public import MathFinLib.Models.ModelFree.SVI.Market.TailCondition
public import MathFinLib.Models.ModelFree.SVI.Market.SliceShape
public import MathFinLib.Models.ModelFree.SVI.Market.SSVI
-- Calendar-spread arbitrage (Gatheral–Jacquier Lemma 2.1) and its raw-SVI form
public import MathFinLib.Models.ModelFree.CalendarArbitrage
-- The slice-crossing quartic (Gatheral–Jacquier Lemma 3.3) and the realised-market order
public import MathFinLib.Models.ModelFree.SVI.Market.SliceCrossing
-- Fisher/Sraffa own rate: Sraffa's implied own rate from spot, forward and financing rate
public import MathFinLib.Models.Forwards.FisherSraffaOwnRate
-- Theory of storage: convenience yield and the kink point of the storage price curve
public import MathFinLib.Models.Forwards.TheoryOfStorage
-- Two-date competitive storage: the stockout convenience yield, from a nonnegative inventory
public import MathFinLib.Models.Forwards.CompetitiveStorage
-- AR(1) <-> Ornstein-Uhlenbeck parameter inversion for commodity calibration
public import MathFinLib.Models.Forwards.AR1OUCalibration
public import MathFinLib.Models.Binomial.PathMeasure
public import MathFinLib.Models.Binomial.DCFExample
public import MathFinLib.Models.Binomial.DCFCashFlows
public import MathFinLib.Models.Binomial.DCFTrinomialExample
public import MathFinLib.Models.Binomial.MultiPeriodFTAP
public import MathFinLib.Models.Jumps.JumpDiffusionThinning
public import MathFinLib.Models.Rates.ABCDBlack76
public import MathFinLib.Models.BlackScholes.American.AmericanCallDividends
public import MathFinLib.Models.BlackScholes.American.AmericanPutEuropeanBound
public import MathFinLib.Models.BlackScholes.American.PremiumStrict
-- The early-exercise premium of the American put as an integral, the integral equation of the
-- exercise boundary, and when the premium is positive
public import MathFinLib.Models.BlackScholes.American.PremiumIntegral
public import MathFinLib.Models.BlackScholes.American.AmericanMarketPrice
public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.IndependentIncrements
public import MathFinLib.Models.BlackScholes.American.AmericanPutMarketBound
public import MathFinLib.Models.Rates.OUHermiteVasicek
-- the OU semigroup is the Vasicek short rate's transition: variance and expectation
public import MathFinLib.Models.Rates.VasicekOUSemigroup
public import MathFinLib.Models.Rates.AffineTermStructurePDE
public import MathFinLib.Models.Rates.PeriodicCompounding
public import MathFinLib.Models.Rates.VasicekYieldNelsonSiegel
public import MathFinLib.Models.StochVol.LSVPosteriorConditionalExpectation
-- Clean/dirty price and accrued interest; clean price continuous across a coupon date
public import MathFinLib.Models.Rates.CleanPriceAccrued
-- Bond forward price derived from forward_price_from_no_arbitrage
public import MathFinLib.Models.Rates.BondForward
-- Covered and uncovered interest parity, from no-arbitrage and the Garman–Kohlhagen measure
public import MathFinLib.Models.Forwards.FxForwardParity
-- The drift of a lognormal exchange rate in a market is the rate differential
public import MathFinLib.Models.Forwards.FxForwardMarket
-- Currency and equity swaps at inception: the zero-value condition and the two routes
public import MathFinLib.Models.Forwards.CurrencyEquitySwaps
-- Contango, backwardation and basis convergence for the cost-of-carry forward
public import MathFinLib.Models.Forwards.ContangoBackwardation
-- The time-dependent-level log price calibrated to the futures curve
public import MathFinLib.Models.Forwards.LogPriceFuturesCalibration
-- Loan amortization: bullet, equal-principal, and level-payment against annuityValue
public import MathFinLib.Models.Rates.LoanAmortization
-- Key-rate partials sum to the parallel-shift derivative; on a flat curve, to dP/dy
public import MathFinLib.Models.Rates.KeyRateDuration
-- The Heath–Jarrow–Morton model bundle: forward curve, bond, short rate, bank account
public import MathFinLib.Models.Rates.HJM
-- Fixed cash flows in the HJM model: the discount factor, and pricing off the initial bond curve
public import MathFinLib.Models.Rates.HJMBond
public import MathFinLib.Models.Rates.HJMBondDynamics
-- The deterministic core of the HJM drift condition: integrated vs pointwise, Ho–Lee, Vasicek
public import MathFinLib.Models.Rates.HJMDriftCondition
public import MathFinLib.Models.Rates.HJMTrading
public import MathFinLib.Models.Rates.HJMExponential
-- The log-bond identity of the HJM model, pathwise: the short rate from the moving boundary
public import MathFinLib.Models.Rates.HJMLogBond
-- The log-bond dynamics at a fixed time: the stochastic bracket is the Itô integral of sigma*
public import MathFinLib.Models.Rates.HJMLogBondDynamics
-- The expected discount factor of an HJM model with deterministic volatility
public import MathFinLib.Models.Rates.HJMDeterministicVol
public import MathFinLib.Models.Rates.HJMDiscountExpectation
public import MathFinLib.Models.Rates.HJMDiscountedBond
public import MathFinLib.Models.Rates.HJMExpVol
-- Ho–Lee as an HJM model: expected discount, coupon bond and the short-rate seam
public import MathFinLib.Models.Rates.HJMHoLee

-- Risk
public import MathFinLib.Risk.Gaussian
public import MathFinLib.Risk.CoherentAxioms
public import MathFinLib.Risk.RockafellarUryasev
public import MathFinLib.Risk.Spectral
public import MathFinLib.Risk.Concentration
-- Phase 21: first-principles coherent-axiom derivation from concave utility
public import MathFinLib.Risk.UtilityDerivation
-- The one coherence structure: the four ADEH axioms for losses, ρ(0) = 0, convexity, and (finite
-- state) pointwise monotonicity and continuity
public import MathFinLib.Risk.Coherent
-- Convex risk measures on bounded losses with the Fatou property: the least penalty
public import MathFinLib.Risk.ConvexRepresentation
public import MathFinLib.Risk.Delbaen
public import MathFinLib.Risk.DelbaenExpectedShortfall
public import MathFinLib.Risk.DelbaenFinite
public import MathFinLib.Risk.CompleteMixability
public import MathFinLib.Risk.CompleteMixability.Average
public import MathFinLib.Risk.CompleteMixability.LargeN
public import MathFinLib.Risk.CompleteMixability.Parallelotope
public import MathFinLib.Risk.CompleteMixability.Pairing
public import MathFinLib.Risk.CompleteMixability.QuantileGrid
public import MathFinLib.Risk.CompleteMixability.SelfSimilar
public import MathFinLib.Risk.CompleteMixability.Triangle
public import MathFinLib.Risk.CompleteMixability.UniformPiece
public import MathFinLib.Risk.CompleteMixability.WorstValueAtRisk
public import MathFinLib.Risk.ConvexOrderSums
-- The positions convention of the ADEH paper is the loss convention at L ↦ ρ(−L)
public import MathFinLib.Risk.PositionsConvention
-- Phase 1 (convex-duality unification): coherent-risk ADEH representation — acceptance cone
-- separation giving the representing probability measures (risk-side Hahn–Banach)
public import MathFinLib.Risk.AcceptanceSet
-- Subgradients are worst-case scenarios: almost everywhere the Euler contributions are unique
public import MathFinLib.Risk.ScenarioGradient
public import MathFinLib.Risk.Superhedging
public import MathFinLib.Risk.SuperhedgingForGains
public import MathFinLib.Risk.DynamicSuperhedging
public import MathFinLib.Risk.OptionalDecomposition
public import MathFinLib.Risk.SuperhedgingOnGrid
-- Phase 1 (convex-duality unification): worst-case loss — the most conservative coherent risk
-- measure, concrete instance of the ADEH representation (sup over the entire probability simplex)
public import MathFinLib.Risk.WorstCaseRisk
-- Value-at-risk and expected shortfall of a general loss (any law, atoms included), and the
-- Gaussian closed forms identified as the VaR of the law at z = Φ⁻¹(α)
public import MathFinLib.Risk.ValueAtRisk
public import MathFinLib.Risk.GaussianValueAtRisk
public import MathFinLib.Risk.HedgedExpectedShortfall
public import MathFinLib.Risk.HedgedRisk
-- Variance-forecasting recursions (EWMA, GARCH(1,1), ARCH(m)): the deterministic recurrences, their
-- weight-decay and long-run closed forms, the Gaussian value-at-risk at the recursion output, the
-- GARCH(1,1) likelihood and the EWMA covariance matrix
public import MathFinLib.Risk.VolatilityForecasting.GarchEwma
-- Expected negative exposure, potential future exposure (the VaR of V⁺) and netting
-- subadditivity on the CVA expected-exposure substrate; collateralized exposure under a
-- Brownian-driven process, the collateral the same process a lag earlier
public import MathFinLib.Risk.ExposureMeasures
public import MathFinLib.Risk.CollateralizedExposureBrownian
-- Expected shortfall: Rockafellar–Uryasev for every law, coherence, dual representation; the
-- Gaussian ES closed form; VaR by bisection; VaR superadditivity; closed forms and tail ratios;
-- VaR and ES of the Student-t law (McNeil–Frey–Embrechts closed forms); elicitability
-- (VaR elicitable, ES not); Bernoulli mixtures and the Basel IRB limit theorem
public import MathFinLib.Risk.ExpectedShortfall
public import MathFinLib.Risk.CompoundPoissonCVaR
-- The stop-loss transform across a gap in the law: the stop-loss recursion of an arithmetic loss
-- and the Rockafellar–Uryasev objective on its lattice
public import MathFinLib.Risk.StopLossGap
public import MathFinLib.Risk.GaussianExpectedShortfall
public import MathFinLib.Risk.ValueAtRiskBisection
public import MathFinLib.Risk.VaRSuperadditivity
public import MathFinLib.Risk.DependenceUncertainty
public import MathFinLib.Risk.DiscreteVaR
public import MathFinLib.Risk.Backtest
public import MathFinLib.Risk.RiskClosedForms
public import MathFinLib.Risk.StudentTValueAtRisk
public import MathFinLib.Risk.Elicitability
public import MathFinLib.Risk.JointElicitability
-- Systemic risk as a set of capital vectors: the pair of VaR and ES sets, MF-OP-105
public import MathFinLib.Risk.SystemicRiskSets
-- Lambda value at risk, and an inf-convolution that is not one, MF-OP-101
public import MathFinLib.Risk.LambdaValueAtRisk
public import MathFinLib.Risk.Expectile
public import MathFinLib.Probability.Analysis.ConcaveAddLe
public import MathFinLib.Risk.Choquet
public import MathFinLib.Risk.DistortionRisk
public import MathFinLib.Risk.EntropicRisk
public import MathFinLib.Risk.ExponentialHedging
public import MathFinLib.Risk.FiniteExponentialHedging
public import MathFinLib.Risk.DiscreteExponentialHedging
public import MathFinLib.Risk.DiscreteDeltaHedge
public import MathFinLib.Risk.ExponentialIndifference
public import MathFinLib.Risk.SemistaticSuperhedging
public import MathFinLib.Risk.SemistaticExponentialHedging
public import MathFinLib.Risk.LawInvariance
public import MathFinLib.Risk.Credit.BernoulliMixture
public import MathFinLib.Risk.Credit.CreditMetrics
public import MathFinLib.Risk.Credit.VasicekIRB
-- The density and the mode of the large-pool loss
public import MathFinLib.Risk.Credit.VasicekLossDensity
-- The market-value loss of rating migrations at a shorter horizon (Vasicek 2002)
public import MathFinLib.Risk.Credit.MigrationLoss
public import MathFinLib.Risk.Credit.FinitePool
-- LHP tranche expected loss: the Vasicek (2002) stop-loss closed form and the finite-pool limit
public import MathFinLib.Risk.Credit.TrancheLoss
-- Correlation monotonicity of the LHP stop-loss, the base tranche and two tranche regimes,
-- by Plackett's identity
public import MathFinLib.Risk.Credit.CorrelationMonotonicity
-- The loss distribution implied by the tranche strip: equal leg values give one loss law
public import MathFinLib.Risk.Credit.TrancheStrip
public import MathFinLib.Risk.SACCRExposure
-- Balance of signed correlation networks: one factor, and the refuted conjecture MF-OP-119
public import MathFinLib.Risk.SignedNetworkBalance
-- Bridges (certified cross-domain unifications)
public import MathFinLib.Risk.ConcentrationVariance
public import MathFinLib.Risk.ContractRisk
public import MathFinLib.Risk.ContractExposure
public import MathFinLib.Risk.CounterpartyRisk
public import MathFinLib.Risk.GaussianRiskMarkowitz
public import MathFinLib.Risk.PortfolioOptimization
public import MathFinLib.Risk.EquicorrelationConcentration
public import MathFinLib.Risk.SquareRootOfTime
-- Component VaR (the Euler decomposition of portfolio VaR) and the single-index covariance
-- structure with its large-N limit
public import MathFinLib.Risk.ComponentVaR
public import MathFinLib.Risk.Credit.CreditRiskPlus
public import MathFinLib.Risk.Credit.OneFactorCopula
public import MathFinLib.Risk.Credit.OneFactorMerton
-- The ends of the one-factor family and the risk-neutral probability shift
public import MathFinLib.Risk.Credit.OneFactorEnds
public import MathFinLib.Risk.DelbaenFatou

-- Choice
public import MathFinLib.Choice.Portfolio.Markowitz
public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Choice.Portfolio.MarkowitzNAsset
public import MathFinLib.Choice.Portfolio.CAPM
public import MathFinLib.Choice.Portfolio.TwoFundSeparation
public import MathFinLib.Choice.Portfolio.RiskParity
public import MathFinLib.Choice.Portfolio.BlackLitterman
public import MathFinLib.Choice.Portfolio.TangentPortfolio
-- Phase 13 additions:
-- Phase 21: first-principles Sharpe-FOC and CAPM-equilibrium derivations
public import MathFinLib.Choice.Portfolio.SharpeFOCDerivation
public import MathFinLib.Choice.Portfolio.CAPMEquilibrium
public import MathFinLib.Choice.Portfolio.StochasticDiscountFactor
public import MathFinLib.Choice.Portfolio.MarketSDF
-- Ross's exact-factor arbitrage pricing theory: the no-arbitrage condition, the premia
-- decomposition, and the CAPM equilibrium identifying the factor premium
public import MathFinLib.Choice.Portfolio.ArbitragePricingTheory
-- Phase 23: N-asset Markowitz Lagrangian FOC (forward direction)
public import MathFinLib.Choice.Portfolio.MarkowitzLagrangian
-- Phase 26: N-asset risk parity from log-barrier Lagrangian FOC
public import MathFinLib.Choice.Portfolio.RiskParityFOC
-- Phase 29: N-dim Black-Litterman posterior (matrix form)
public import MathFinLib.Choice.Portfolio.BlackLittermanND
-- Convex QP KKT sufficiency/uniqueness and a feasible-ratio-test step bound
public import MathFinLib.Choice.Portfolio.ConvexQPKKT
-- PSD-form Cauchy–Schwarz and the mean–standard-deviation tradeoff at a mean–variance KKT point
public import MathFinLib.Choice.Portfolio.PosSemidefCauchySchwarz
-- Merton's portfolio problem: the constant fraction is optimal among all adapted strategies
public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Choice.Performance.Ratios
public import MathFinLib.Choice.Performance.RatiosExtended
public import MathFinLib.Choice.Performance.BacktestStatistics
public import MathFinLib.Choice.Performance.DownsideMetrics
public import MathFinLib.Choice.Performance.RelativeDrawdown
public import MathFinLib.Choice.Performance.Kelly
public import MathFinLib.Choice.Performance.KellyNumeraire
public import MathFinLib.Choice.Performance.FracDiffWeights
public import MathFinLib.Choice.Performance.LabelUniqueness
public import MathFinLib.Choice.Performance.BetSizeSigmoid
public import MathFinLib.Choice.Performance.PurgedCV
-- The layer beneath UtilityDerivation, which takes the expected-utility form as given:
-- von Neumann-Morgenstern lotteries, the mixture algebra, affinity of expected utility in
-- the mixture, and the vNM axioms verified for the induced preference (the soundness half,
-- plus invariance of the preference under positive affine rescaling of the utility)
public import MathFinLib.Choice.Utility.VonNeumannMorgenstern
public import MathFinLib.Choice.Utility.VonNeumannMorgensternRepresentation
public import MathFinLib.Choice.Utility.RiskAversion
public import MathFinLib.Choice.Utility.CertaintyEquivalent
public import MathFinLib.Choice.Utility.StochasticDominance
public import MathFinLib.Choice.Utility.StatePriceDensity
public import MathFinLib.Choice.Utility.FiniteGainUtility
public import MathFinLib.Choice.Utility.FiniteGainUtilityExistence
public import MathFinLib.Choice.Utility.FiniteLogUtility
public import MathFinLib.Choice.Utility.FinitePortfolioUtility
public import MathFinLib.Choice.Utility.FiniteDynamicUtility
public import MathFinLib.Choice.Utility.MarketMarginalUtility
-- utility maximisation by duality (Kramkov-Schachermayer)
public import MathFinLib.Choice.Utility.InadaUtility
public import MathFinLib.Choice.Utility.UtilityDuality
public import MathFinLib.Choice.Utility.UtilityDualityOptimisers
public import MathFinLib.Choice.Utility.MarketUtilityDuality
-- robust utility maximisation by duality (Schied-Wu)
public import MathFinLib.Choice.Utility.RobustUtilityDuality
public import MathFinLib.Choice.Utility.RobustUtilityMinimax
public import MathFinLib.Choice.Utility.RobustMarketUtility
public import MathFinLib.Choice.Utility.ShadowPrice
public import MathFinLib.Choice.Utility.ShadowPriceCounterexample
-- exponential hedging by duality with relative entropy
public import MathFinLib.Pricing.FTAP.Continuous.MinimalEntropyMeasure
public import MathFinLib.Risk.ExponentialEntropyDuality
-- QRM bridges: equicorrelation, Gaussian VaR/ES-optimal = Markowitz portfolios, the HHI
-- systematic floor, and the square-root-of-time rule for GBM losses
public import MathFinLib.Choice.Portfolio.Equicorrelation
public import MathFinLib.Choice.Portfolio.CorrelationTriple
public import MathFinLib.Choice.Portfolio.Dispersion
public import MathFinLib.Choice.Portfolio.SingleIndexModel
public import MathFinLib.Choice.Portfolio.RegressionBeta
public import MathFinLib.Choice.Portfolio.FuturesHedge

-- Insurance
public import MathFinLib.Insurance.StandardDeviationPrinciple
public import MathFinLib.Insurance.SurvivalUnification
public import MathFinLib.Insurance.Insurance
public import MathFinLib.Insurance.Mortality
-- Survival model (re-formalized from Yosuke Ito's AFP `Survival_Model`, BSD, cited)
public import MathFinLib.Insurance.SurvivalModel
public import MathFinLib.Insurance.SurvivalRelations
public import MathFinLib.Insurance.LifeExpectancy
public import MathFinLib.Insurance.SurvivalForce
public import MathFinLib.Insurance.PolicyReserve
public import MathFinLib.Insurance.PanjerRecursion
public import MathFinLib.Insurance.ActuarialInsurance
public import MathFinLib.Insurance.AnnuityValue
public import MathFinLib.Insurance.BuhlmannCredibility
-- Primary and excess losses given a risk parameter: a correlation that is not monotone, MF-OP-117
public import MathFinLib.Insurance.SplitCredibility
-- The chain ladder and Mack's model: the completion is the prediction by the selected factors,
-- and under Mack's model the predictions of the ultimate are a martingale
public import MathFinLib.Insurance.ChainLadder
public import MathFinLib.Insurance.EsscherPremium
-- Collective risk theory: the exponential ruin bound for any surplus, Lundberg's inequality for a
-- random-walk surplus, and the Cramér–Lundberg adjustment equation of the embedded walk
public import MathFinLib.Insurance.Lundberg
public import MathFinLib.Insurance.CramerLundberg
-- The first two Lundberg moments of the aggregate claims
public import MathFinLib.Insurance.AggregateClaims
-- Ruin of the continuous-time surplus process, the compensated claims process, the Lundberg
-- exponential martingale and the ruin bound for jump-diffusion surpluses
public import MathFinLib.Insurance.CramerLundbergProcess
public import MathFinLib.Insurance.PoissonRuin
public import MathFinLib.Insurance.CramerAsymptotics
public import MathFinLib.Insurance.PollaczekKhinchine
public import MathFinLib.Insurance.RatingSurvival
public import MathFinLib.Insurance.CompensatedClaims
-- Dividends of several insurers until ruin, and a free boundary on which waiting is optimal
public import MathFinLib.Insurance.OptimalDividends.Model
public import MathFinLib.Insurance.OptimalDividends.FirstClaim
public import MathFinLib.Insurance.OptimalDividends.HoldingGain
public import MathFinLib.Insurance.OptimalDividends.WaitingBoundary
public import MathFinLib.Insurance.OptimalDividends.ExponentialClaims

-- Markets
public import MathFinLib.Markets.Execution.AlmgrenChriss
public import MathFinLib.Markets.Execution.PropagatorNoManipulation
public import MathFinLib.Markets.Microstructure.MarketMakingRiccati
public import MathFinLib.Markets.Microstructure.MatrixMarketMakingRiccati
-- Phase 38: Constant-product AMM (adapted from Pusceddu-Bartoletti FMBC 2024)
public import MathFinLib.Markets.DeFi.ConstantProductAMM
-- Constant-mean (Balancer) AMM: the weighted-product invariant generalizing the pool above
public import MathFinLib.Markets.DeFi.ConstantMeanAMM
-- the constant-mean LP position as a payoff, priced (the bridge into the payoff language)
public import MathFinLib.Markets.DeFi.ConstantMeanLPContract
-- Curve StableSwap invariant: the unique positive total, its constant-product bridge and
-- constant-sum limit
public import MathFinLib.Markets.DeFi.StableSwap
-- DeFi/AMM group: Uniswap v2/v3 mechanics (impermanent loss, TWAP, fee invariant, v3 real reserves)
public import MathFinLib.Markets.DeFi.UniswapMechanics
-- DeFi/lending group: Aave kinked-rate + health factor, Compound cToken exchange rate
public import MathFinLib.Markets.DeFi.Aave
public import MathFinLib.Markets.DeFi.Compound
-- Dai stability fee and vault liquidation condition
public import MathFinLib.Markets.DeFi.Dai
-- Execution: market microstructure — the Glosten-Milgrom adverse-selection
-- spread, plus a six-point model witnessing that its hypotheses are satisfiable
public import MathFinLib.Markets.Microstructure.GlostenMilgrom
public import MathFinLib.Markets.Microstructure.GlostenMilgromModel
public import MathFinLib.Markets.Microstructure.RollSpread
public import MathFinLib.Markets.DeFi.ConstantProductLPLognormal
public import MathFinLib.Markets.DeFi.LossVersusRebalancing
public import MathFinLib.Markets.DeFi.LiquidationAsStructuralDefault
public import MathFinLib.Markets.DeFi.LiquidationFirstPassage
public import MathFinLib.Markets.DeFi.UniswapV3CoveredCallPrice
public import MathFinLib.Markets.DeFi.LPContract
-- DeFi/AMM group: Uniswap v3 fee growth — tick-crossing bookkeeping and the priced fee claim
public import MathFinLib.Markets.DeFi.V3FeeGrowth
public import MathFinLib.Markets.Microstructure.GlostenMilgromCondExp
public import MathFinLib.Markets.Microstructure.GlostenMilgromMarket
public import MathFinLib.Markets.Microstructure.GlostenMilgromSequential
public import MathFinLib.Markets.Microstructure.Kyle
-- The one-period Gaussian Kyle equilibrium is unique among Borel strategies and pricing rules
public import MathFinLib.Markets.Microstructure.KyleBestResponse
public import MathFinLib.Markets.Microstructure.KyleUniqueness
-- Kyle's model with several auctions: the difference equations, the model and its equilibrium
public import MathFinLib.Markets.Microstructure.KyleRecursion
public import MathFinLib.Markets.Microstructure.KyleSequentialModel
public import MathFinLib.Markets.Microstructure.KyleSequential
public import MathFinLib.Markets.Microstructure.KylePropagator
-- Contributed 2026-11 (#432–#467): lattices, smile interpolation and quoting, SABR Greeks,
-- lookback and shout options, Marchenko–Pastur edges, concentrated-liquidity VaR
public import MathFinLib.Models.Binomial.TrinomialMomentMatching
public import MathFinLib.Models.Binomial.ExplicitFiniteDifferences
public import MathFinLib.Models.Binomial.WillowTree
public import MathFinLib.Models.Binomial.RobustDuality
public import MathFinLib.Models.ModelFree.Knots
public import MathFinLib.Models.ModelFree.CallPriceInterpolation
public import MathFinLib.Models.ModelFree.CubicSplineSmile
public import MathFinLib.Markets.FxSmileQuotes
public import MathFinLib.Markets.FxVannaVolga
public import MathFinLib.Markets.FxPremiumIncludedDelta
public import MathFinLib.Models.ModelFree.SABRChainRuleGreeks
public import MathFinLib.Models.BlackScholes.ContinuousLookbackPricing
public import MathFinLib.Models.BlackScholes.ShoutFloorMonotonicity
public import MathFinLib.Choice.Performance.MarchenkoPasturEdge
public import MathFinLib.Markets.DeFi.ConcentratedLiquidityVaR
public import MathFinLib.Models.ModelFree.BlackFormTail
-- implied volatility at large strikes, the two exponential-moment indices, Piterbarg's conjecture
public import MathFinLib.Probability.Analysis.LogDominated
public import MathFinLib.Probability.Analysis.CallPayoff
public import MathFinLib.Probability.Analysis.TimeClamp
public import MathFinLib.Probability.Analysis.UniversalCompletion
public import MathFinLib.Probability.Analysis.UniversallyMeasurable
public import MathFinLib.Probability.Laws.CallTransform
public import MathFinLib.Probability.Laws.ExpMoment.Indices
public import MathFinLib.Probability.Laws.ExpMoment.SharpRises
public import MathFinLib.Probability.Laws.ExpMoment.SpreadAtoms
public import MathFinLib.Probability.Laws.NondominatedDuality
public import MathFinLib.Probability.Laws.DonskerVaradhan
public import MathFinLib.Models.BlackScholes.LargeStrikeBounds
public import MathFinLib.Models.BlackScholes.PutValueProcess
public import MathFinLib.Models.ModelFree.LargeStrike.ImpliedVolLargeStrike
public import MathFinLib.Models.ModelFree.LargeStrike.LeeMomentFormula
public import MathFinLib.Models.ModelFree.LargeStrike.LeeMomentMarket
public import MathFinLib.Models.ModelFree.LargeStrike.LeeMomentConverse
public import MathFinLib.Models.ModelFree.LargeStrike.MarketImpliedVol
public import MathFinLib.Models.ModelFree.LargeStrike.PiterbargFormula
public import MathFinLib.Models.ModelFree.LargeStrike.TriplingScale
-- integration by parts for an Itô process and a path of finite variation, jumps included
public import MathFinLib.Probability.Analysis.VectorMeasurePrimitive
public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHalfLine
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoSecondMoment
public import MathFinLib.Probability.Brownian.Ito.Filtered.IntegrationByParts
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoMoments
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess

-- analytic sets, upper semianalytic functions, measurable selection
public import MathFinLib.Probability.Analysis.AnalyticSelection
public import MathFinLib.Probability.Analysis.UpperSemianalytic
public import MathFinLib.Probability.Analysis.LawsStandardBorel
public import MathFinLib.Probability.Analysis.CyclicMonotonicity
public import MathFinLib.Probability.Analysis.SemianalyticIntegral

-- laws of least relative entropy, and moment constraints
public import MathFinLib.Probability.Laws.Entropy.Bounds
public import MathFinLib.Probability.Laws.Entropy.Projection
public import MathFinLib.Probability.Laws.Entropy.MomentConstraints
public import MathFinLib.Probability.Laws.Entropy.LogDensityClosure

-- families of laws, optional sections, robust Snell envelopes, robust American prices
public import MathFinLib.Probability.Martingales.RightContinuousStopping
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.OptionalSection
public import MathFinLib.Probability.Analysis.AtomLaws
public import MathFinLib.Probability.Analysis.CadlagStieltjes
public import MathFinLib.Probability.Analysis.DifferenceQuotients
public import MathFinLib.Probability.Analysis.FiniteCone
public import MathFinLib.Probability.Discrete.FiltrationAtoms
public import MathFinLib.Probability.Martingales.RobustSnell.ConditionalLaws
public import MathFinLib.Probability.Martingales.RobustSnell.ConditionalValue
public import MathFinLib.Probability.Martingales.RobustSnell.Restart
public import MathFinLib.Probability.Martingales.RobustSnell.RightLimit
public import MathFinLib.Probability.Martingales.RobustSnell.Envelope
public import MathFinLib.Probability.Martingales.RobustSnell.Aggregation
public import MathFinLib.Probability.Martingales.RobustSnell.MartingaleLaws
public import MathFinLib.Pricing.RobustAmericanPrice

-- the Zakai equation of a system with a singular control: energy method and uniqueness
public import MathFinLib.Probability.Analysis.FiniteMeasureFamily
public import MathFinLib.Probability.Analysis.MovingFrame
public import MathFinLib.Probability.Gaussian.GaussianKernel
public import MathFinLib.Probability.Filtering.SmoothedEnergy
public import MathFinLib.Probability.Filtering.KernelEstimate
public import MathFinLib.Probability.Filtering.EnergyIdentity
public import MathFinLib.Probability.Filtering.ZakaiEquation
public import MathFinLib.Probability.Filtering.ZakaiUniqueness

-- calibration to three marginals and a conditional mean: the joint SPX/VIX problem
public import MathFinLib.Probability.Analysis.SeparatedLimits
public import MathFinLib.Probability.Analysis.PrescribedMean
public import MathFinLib.Probability.Analysis.SuperlinearWeight
public import MathFinLib.Probability.Analysis.MarginalIntegrals
public import MathFinLib.Pricing.Calibration.Problem
public import MathFinLib.Pricing.Calibration.CalibratedLaws
public import MathFinLib.Pricing.Calibration.Potentials
public import MathFinLib.Models.ModelFree.SpxVix.Potentials
public import MathFinLib.Models.ModelFree.SpxVix.BlockLaws
public import MathFinLib.Models.ModelFree.SpxVix.Counterexamples

-- continuous local martingales given by their brackets, markets given by covariance rates
public import MathFinLib.Probability.Brownian.LevyFamily
public import MathFinLib.Probability.Brownian.Ito.Filtered.MartingaleIsometry
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableFrame
public import MathFinLib.Probability.Brownian.Ito.Filtered.MatrixBracket
public import MathFinLib.Probability.Brownian.Ito.Filtered.EnlargedRepresentation
public import MathFinLib.Pricing.CovarianceMarket
public import MathFinLib.Pricing.Duality.SupportingPrice
public import MathFinLib.Pricing.ProportionalCosts
