/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

import MathFinLib.Models.Credit.ConvertibleBond
import MathFinLib.Probability.Brownian.SDE.HJBViscosity
import MathFinLib.Probability.Discrete.DynkinGame
import MathFinLib.Probability.Discrete.LongstaffSchwartz

import MathFinLib.Probability.Laws.LindebergCLT
import MathFinLib.Probability.Laws.NoncentralChiSquared
import MathFinLib.Probability.Brownian.QuadraticVariationL2
import MathFinLib.Probability.Brownian.Wiener.WienerIntegralL2
import MathFinLib.Probability.Brownian.Malliavin.BrownianDerivative
import MathFinLib.Probability.Brownian.Ito.ItoIsometryAdapted
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoIntegral
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoFormulaStopped
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormula
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
import MathFinLib.Probability.Martingales.BracketCompensator
import MathFinLib.Probability.Brownian.Ito.ItoIntegralBrownian
import MathFinLib.Probability.Discrete.DiscreteIto
import MathFinLib.Probability.Brownian.Ito.ItoFormulaSquaredL2
import MathFinLib.Probability.Brownian.GeometricBrownianMotion
import MathFinLib.Probability.Gaussian.FeynmanKacHeatEquation
import MathFinLib.Models.BlackScholes.GaussianGirsanov
import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
import MathFinLib.Pricing.FTAP.ContinuousFTAP
import MathFinLib.Pricing.MarketCompleteness
import MathFinLib.Models.ModelFree.CarrMadan
import MathFinLib.Models.ModelFree.CarrMadanMarket
import MathFinLib.Models.ModelFree.ModelFreeVariance
import MathFinLib.Models.ModelFree.LargeStrike.LeeMomentConverse
import MathFinLib.Models.BlackScholes.Call
import MathFinLib.Models.Jumps.JumpDiffusionLevy
import MathFinLib.Models.Jumps.JumpDiffusionPrice
import MathFinLib.Insurance.PoissonRuin
import MathFinLib.Insurance.CramerAsymptotics
import MathFinLib.Insurance.OptimalDividends.ExponentialClaims
import MathFinLib.Insurance.CompensatedClaims
import MathFinLib.Models.BlackScholes.PDE
import MathFinLib.Models.BlackScholes.ImpliedVolExistence
import MathFinLib.Models.BlackScholes.ImpliedVolNewton
import MathFinLib.Models.Binomial.WillowTree
import MathFinLib.Models.BlackScholes.PDEFromIto
import MathFinLib.Models.BlackScholes.PDEFromFeynmanKac
import MathFinLib.Models.BlackScholes.MargrabeGrounding
import MathFinLib.Models.Binomial.MartingaleRepresentation
import MathFinLib.Models.Binomial.CRRCharFun
import MathFinLib.Models.Binomial.CRRClosedForm
import MathFinLib.Models.Binomial.CRRFourierUpper
import MathFinLib.Models.Binomial.BinomialLimit
import MathFinLib.Models.Binomial.CRRInvariance
import MathFinLib.Models.Jumps.MertonDominance
import MathFinLib.Probability.Discrete.MarkovPathMeasure
import MathFinLib.Probability.Discrete.FiniteMarkovChain
import MathFinLib.Probability.Martingales.DriftUniqueness
import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoIntegralProcess
import MathFinLib.Models.Forwards.SchwartzOneFactor
import MathFinLib.Models.Credit.CVA
import MathFinLib.Models.Forwards.FxForwardParity
import MathFinLib.Models.Forwards.ContangoBackwardation
import MathFinLib.Models.Jumps.JumpDiffusionProcess
import MathFinLib.Models.Jumps.JumpDiffusionVarianceSwap
import MathFinLib.Pricing.Numeraire
import MathFinLib.Probability.Discrete.SnellEnvelope
import MathFinLib.Probability.Dependence.MarshallOlkin
import MathFinLib.Models.Rates.KeyRateDuration
import MathFinLib.Models.BlackScholes.DeltaHedge
import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
import MathFinLib.Pricing.Girsanov
import MathFinLib.Probability.Brownian.SDE.BackwardComparison
import MathFinLib.Choice.Utility.ShadowPrice
import MathFinLib.Choice.Utility.StochasticDifferentialUtility
import MathFinLib.Probability.Martingales.BMOMartingale
import MathFinLib.Probability.Brownian.SDE.QuadraticBackwardEquation
import MathFinLib.Choice.Utility.ConstrainedExponentialUtility
import MathFinLib.Probability.Brownian.Ito.StochasticFubini
import MathFinLib.Pricing.FTAP.NoArbitrageLocal
import MathFinLib.Pricing.FTAP.PredictableHedge
import MathFinLib.Pricing.FTAP.PricingProbVectorsForGains
import MathFinLib.Pricing.FTAP.QuotedGains
import MathFinLib.Pricing.FTAP.DensityPasting
import MathFinLib.Pricing.FTAP.DalangMortonWillinger
import MathFinLib.Models.BlackScholes.BlackScholesPhysical
import MathFinLib.Models.BlackScholes.BlackScholesSDE
import MathFinLib.Models.BlackScholes.GirsanovDriver
import MathFinLib.Models.BlackScholes.ArbitrageFreePrice
import MathFinLib.Models.BlackScholes.PriceGreeks
import MathFinLib.Models.BlackScholes.Completeness
import MathFinLib.Models.BlackScholes.PriceProcess
import MathFinLib.Models.BlackScholes.RunningMinimumDrift
import MathFinLib.Models.BlackScholes.BarrierClaimPrice
import MathFinLib.Models.BlackScholes.BinaryBarrierOption
import MathFinLib.Models.BlackScholes.ContinuousBarrierPrice
import MathFinLib.Models.BlackScholes.HeynenKatValuation
import MathFinLib.Models.BlackScholes.BlackScholesSelfFinancing
import MathFinLib.Probability.Gaussian.StandardNormal
import MathFinLib.Probability.Laws.MonteCarlo
import MathFinLib.Probability.Laws.Quantile
import MathFinLib.Models.ModelFree.LargeStrike.PiterbargFormula
import MathFinLib.Probability.Laws.QuantileConvergence
import MathFinLib.Probability.Martingales.EquivMeasure
import MathFinLib.Pricing.EquivMartingaleMeasure
import MathFinLib.Pricing.ExerciseSuperhedge
import MathFinLib.Pricing.FTAP.AttainabilityPrices
import MathFinLib.Pricing.FTAP.GeneralSuperhedging
import MathFinLib.Insurance.AggregateClaims
import MathFinLib.Probability.Discrete.MartingaleTransform
import MathFinLib.Probability.Discrete.ScheduledSnellContact
import MathFinLib.Probability.Dependence.GaussianCopula
import MathFinLib.Probability.Martingales.MartingaleTransportStability
import MathFinLib.Risk.ValueAtRisk
import MathFinLib.Risk.Coherent
import MathFinLib.Risk.ConvexRepresentation
import MathFinLib.Risk.ExpectedShortfall
import MathFinLib.Risk.CompoundPoissonCVaR
import MathFinLib.Risk.ContractExposure
import MathFinLib.Contracts.Core
import MathFinLib.Pricing.Value
import MathFinLib.Models.Rates.ZCB
import MathFinLib.Models.Rates.HJM
import MathFinLib.Models.Rates.HJMExponential
import MathFinLib.Models.Rates.Immunization
import MathFinLib.Models.Rates.AffineTermStructurePDE
import MathFinLib.Models.Rates.CIRRiccati
import MathFinLib.Models.Rates.CMSAdjustment
import MathFinLib.Choice.Portfolio.CovariancePSD
import MathFinLib.Choice.Portfolio.Dispersion
import MathFinLib.Choice.Portfolio.Equicorrelation
import MathFinLib.Choice.Portfolio.MarkowitzNAsset
import MathFinLib.Choice.Portfolio.MarkowitzLagrangian
import MathFinLib.Choice.Portfolio.RiskParity
import MathFinLib.Choice.Portfolio.RiskParityFOC
import MathFinLib.Choice.Portfolio.Markowitz
import MathFinLib.Choice.Portfolio.CAPM
import MathFinLib.Insurance.BuhlmannCredibility
import MathFinLib.Insurance.SplitCredibility
import MathFinLib.Insurance.ChainLadder
import MathFinLib.Choice.Utility.StatePriceDensity
import MathFinLib.Choice.Utility.CertaintyEquivalent
import MathFinLib.Choice.Utility.FiniteDynamicUtility
import MathFinLib.Choice.Utility.FinitePortfolioUtility
import MathFinLib.Choice.Utility.StochasticDominance
import MathFinLib.Choice.Portfolio.StochasticDiscountFactor
import MathFinLib.Choice.Portfolio.MarketSDF
import MathFinLib.Choice.Utility.MarketMarginalUtility
import MathFinLib.Probability.Laws.FiniteWeights
import MathFinLib.Choice.Portfolio.TangentPortfolio
import MathFinLib.Choice.Performance.Kelly
import MathFinLib.Choice.Performance.MarchenkoPasturEdge
import MathFinLib.Choice.Performance.PurgedCV
import MathFinLib.Choice.Performance.Ratios
import MathFinLib.Choice.Portfolio.CAPMEquilibrium
import MathFinLib.Choice.Portfolio.BlackLittermanND
import MathFinLib.Choice.Portfolio.SharpeFOCDerivation
import MathFinLib.Choice.Portfolio.SingleIndexModel
import MathFinLib.Choice.Portfolio.TwoFundSeparation
import MathFinLib.Choice.Portfolio.ArbitragePricingTheory
import MathFinLib.Choice.Portfolio.ConvexQPKKT
import MathFinLib.Choice.Portfolio.MertonPortfolio
import MathFinLib.Choice.Utility.VonNeumannMorgenstern
import MathFinLib.Insurance.AnnuityValue
import MathFinLib.Insurance.EsscherPremium
import MathFinLib.Insurance.SurvivalModel
import MathFinLib.Insurance.SurvivalForce
import MathFinLib.Insurance.SurvivalRelations
import MathFinLib.Insurance.LifeExpectancy
import MathFinLib.Insurance.Lundberg
import MathFinLib.Insurance.PolicyReserve
import MathFinLib.Insurance.PanjerRecursion
import MathFinLib.Markets.DeFi.LPContract
import MathFinLib.Markets.DeFi.Compound
import MathFinLib.Markets.DeFi.LiquidationAsStructuralDefault
import MathFinLib.Markets.DeFi.LiquidationFirstPassage
import MathFinLib.Markets.DeFi.ConstantMeanAMM
import MathFinLib.Markets.DeFi.ConstantMeanLPContract
import MathFinLib.Markets.DeFi.UniswapMechanics
import MathFinLib.Markets.Execution.AlmgrenChriss
import MathFinLib.Markets.Execution.PropagatorNoManipulation
import MathFinLib.Markets.Microstructure.GlostenMilgromCondExp
import MathFinLib.Markets.Microstructure.GlostenMilgromMarket
import MathFinLib.Markets.Microstructure.GlostenMilgromSequential
import MathFinLib.Markets.Microstructure.Kyle
import MathFinLib.Markets.Microstructure.KyleUniqueness
import MathFinLib.Markets.Microstructure.KyleSequential
import MathFinLib.Markets.Microstructure.KylePropagator
import MathFinLib.Models.Bachelier.Bachelier
import MathFinLib.Models.Binomial.American
import MathFinLib.Models.Binomial.AmericanHedge
import MathFinLib.Models.Binomial.AmericanLimit
import MathFinLib.Models.Binomial.TrinomialMomentMatching
import MathFinLib.Models.BlackScholes.American.Stopping.Optimality.ContactRuleOptimality
import MathFinLib.Models.BlackScholes.American.Stopping.Perpetual.PerpetualPut
import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PhysicalBoundaryConvexity
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Statement
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.DividendSolution
import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.MarketPriceC1
import MathFinLib.Models.BlackScholes.American.LateMaturity.PhysicalTailConvexity
import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.CompleteMonotonicity
import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice
import MathFinLib.Models.BlackScholes.American.AmericanPutMarketBound
import MathFinLib.Models.BlackScholes.American.PremiumStrict
import MathFinLib.Models.BlackScholes.American.PremiumIntegral
import MathFinLib.Models.BlackScholes.American.AmericanMarketPrice
import MathFinLib.Models.Bachelier.BachelierMarket
import MathFinLib.Models.Bachelier.Completeness
import MathFinLib.Models.BlackScholes.AsianMarket
import MathFinLib.Models.BlackScholes.BlackScholesAsian
import MathFinLib.Models.BlackScholes.ForwardStart
import MathFinLib.Models.BlackScholes.Market
import MathFinLib.Models.ModelFree.CallPriceInterpolation
import MathFinLib.Models.Credit.Cox
import MathFinLib.Models.Credit.KMVMertonStructural
import MathFinLib.Models.Credit.MertonSpread
import MathFinLib.Models.Credit.MertonCalibrationUniqueness
import MathFinLib.Models.Credit.BlackCox
import MathFinLib.Models.Jumps.JumpDiffusionIncompleteness
import MathFinLib.Models.Jumps.JumpDiffusionMixing
import MathFinLib.Models.Jumps.Market
import MathFinLib.Models.LocalVol.CEV.CallPrice
import MathFinLib.Models.LocalVol.Dupire
import MathFinLib.Models.LocalVol.MarketCallSurface
import MathFinLib.Models.LocalVol.CallTimeValue
import MathFinLib.Models.LocalVol.TimeDependentVol
import MathFinLib.Models.ModelFree.MarketCallPrice
import MathFinLib.Models.ModelFree.RoperConverse
import MathFinLib.Models.ModelFree.SVI.Market.MarketRealisation
import MathFinLib.Models.ModelFree.SVI.Parametrisation.Reduction
import MathFinLib.Models.ModelFree.SVI.Parametrisation.Admissibility
import MathFinLib.Models.ModelFree.SVI.Certificate.DomainFormula
import MathFinLib.Models.ModelFree.SVI.Durrleman.CallConvexity
import MathFinLib.Models.ModelFree.SVI.Durrleman.BlackScholesBridge
import MathFinLib.Models.ModelFree.SVI.SigmaZero.ExtendedFormula
import MathFinLib.Models.ModelFree.SVI.Market.TailCondition
import MathFinLib.Models.ModelFree.SVI.Market.SSVI
import MathFinLib.Models.BlackScholes.American.Stopping.Value.AmericanValue
import MathFinLib.Models.BlackScholes.American.Stopping.Value.SpotShape
import MathFinLib.Models.BlackScholes.American.Stopping.Verification.VerificationPrinciple
import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.ClassicalSupermartingale
import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.Price
import MathFinLib.Models.BlackScholes.American.Stopping.HeatPricing.PricingDirichlet
import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.BermudanConvergence
import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.GridBellman
import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.AmericanWaiting
import MathFinLib.Models.BlackScholes.American.Stopping.Optimality.DiscountedSupermartingale
import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.InteriorRegularity
import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.SpatialRegularity
import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryContinuity
import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ContinuousContract
import MathFinLib.Models.BlackScholes.American.Boundary.Problem.ContinuousBoundaryProblem
import MathFinLib.Models.BlackScholes.American.Boundary.Obstacle.ObstacleComparison
import MathFinLib.Models.BlackScholes.American.Boundary.Obstacle.NearExpiry
import MathFinLib.Models.BlackScholes.American.Boundary.Monotonicity.TimeMonotonicity
import MathFinLib.Models.BlackScholes.American.Boundary.Monotonicity.BoundaryMonotonicity
import MathFinLib.Models.BlackScholes.American.Boundary.Comparison.ComparisonConclusion
import MathFinLib.Models.BlackScholes.American.Boundary.Speed.StrictBoundarySpeed
import MathFinLib.Models.BlackScholes.American.Boundary.Speed.StockConclusion
import MathFinLib.Models.Rates.BermudanClaims
import MathFinLib.Models.Rates.Caplet
import MathFinLib.Models.Rates.LiborMartingale
import MathFinLib.Models.Rates.LiborMarketCaplet
import MathFinLib.Models.Rates.DeterministicMarket
import MathFinLib.Models.Rates.VasicekMarket
import MathFinLib.Models.StochVol.Heston
import MathFinLib.Models.StochVol.Heston.LogSpotCharacteristic
import MathFinLib.Models.StochVol.Bates
import MathFinLib.Pricing.ContinuousMarket
import MathFinLib.Pricing.ContinuousSelfFinancing
import MathFinLib.Pricing.SelfFinancingNumeraire
import MathFinLib.Pricing.Duality.ConvexDuality
import MathFinLib.Pricing.DynamicValue
import MathFinLib.Pricing.DynamicValueNumeraire
import MathFinLib.Pricing.DynamicValueStopping
import MathFinLib.Pricing.FTAP.FTAPComplete
import MathFinLib.Pricing.FTAP.FTAPDiscrete
import MathFinLib.Pricing.FTAP.GeneralAttainability
import MathFinLib.Pricing.FTAP.MarketFTAP
import MathFinLib.Pricing.FTAP.GridCompleteness
import MathFinLib.Pricing.FTAP.Continuous.GridCompleteness
import MathFinLib.Pricing.FTAP.Continuous.ContractValue
import MathFinLib.Pricing.FTAP.Continuous.LawUniqueness
import MathFinLib.Pricing.FTAP.Continuous.PricingLaw
import MathFinLib.Pricing.FTAP.Continuous.IntegrableClaims
import MathFinLib.Pricing.FTAP.Continuous.PriceEndpoints
import MathFinLib.Pricing.FTAP.Continuous.BrownianCompleteness
import MathFinLib.Pricing.FTAP.Continuous.BrownianClaim
import MathFinLib.Pricing.FTAP.Continuous.AdmissibleHedge
import MathFinLib.Pricing.FTAP.Continuous.Calibration
import MathFinLib.Pricing.FTAP.Semistatic
import MathFinLib.Pricing.FTAP.SemistaticBounded
import MathFinLib.Pricing.FTAP.SemistaticFinite
import MathFinLib.Pricing.DCF.CostOfCapital
import MathFinLib.Pricing.DCF.MarketValue
import MathFinLib.Pricing.DCF.TransversalityUI
import MathFinLib.Pricing.DCF.GordonGrowth
import MathFinLib.Probability.Discrete.FiniteProductPaths
import MathFinLib.Pricing.DCF.ConstantCostCounterexample
import MathFinLib.Models.Binomial.DCFTrinomialExample
import MathFinLib.Pricing.DCF.ValuationEquivalence
import MathFinLib.Pricing.DCF.DiscountedGains
import MathFinLib.Pricing.DCF.DynamicValue
import MathFinLib.Pricing.DCF.FundamentalValue
import MathFinLib.Pricing.DCF.MarketPricing
import MathFinLib.Pricing.DCF.ContinuationValue
import MathFinLib.Pricing.DCF.DeflatedTransversality
import MathFinLib.Pricing.DCF.AdjustmentFormulas
import MathFinLib.Pricing.ForwardMeasure
import MathFinLib.Pricing.Market
import MathFinLib.Pricing.MonteCarlo
import MathFinLib.Pricing.OneDateMarket
import MathFinLib.Pricing.Parity
import MathFinLib.Pricing.RevealedMarket
import MathFinLib.Pricing.VarianceOptimalHedge
import MathFinLib.Probability.Brownian.Ito.ItoIntegralCovariation
import MathFinLib.Probability.Brownian.LevyCharacterization
import MathFinLib.Probability.Brownian.MartingaleRepresentation
import MathFinLib.Probability.Brownian.SDE.HJBVerification
import MathFinLib.Probability.Brownian.SDE.HJBVerificationDiscounted
import MathFinLib.Probability.Dependence.Copula
import MathFinLib.Probability.Dependence.HoeffdingCovariance
import MathFinLib.Probability.Dependence.GaussianCopulaLimits
import MathFinLib.Probability.Dependence.StudentTCopula
import MathFinLib.Risk.Credit.BernoulliMixture
import MathFinLib.Models.Credit.FirstToDefault
import MathFinLib.Insurance.SurvivalUnification
import MathFinLib.Probability.Dependence.Sklar
import MathFinLib.Probability.Discrete.DoobDecomposition
import MathFinLib.Probability.Discrete.DoobLpMaximalInequality
import MathFinLib.Probability.Discrete.L2MartingaleConvergence
import MathFinLib.Probability.Gaussian.NormalQuantile
import MathFinLib.Probability.Gaussian.ErrorFunction
import MathFinLib.Probability.Discrete.MarkovAlmostSure
import MathFinLib.Probability.Jumps.CompoundPoissonMGF
import MathFinLib.Probability.Jumps.PoissonCompensatedProcess
import MathFinLib.Probability.Jumps.PoissonStochasticIntegral
import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
import MathFinLib.Probability.Jumps.PoissonThinning
import MathFinLib.Probability.Jumps.PoissonRandomMeasureCounts
import MathFinLib.Probability.Jumps.PoissonRandomMeasureExistence
import MathFinLib.Probability.Jumps.PoissonItoLevy
import MathFinLib.Risk.AcceptanceSet
import MathFinLib.Risk.ScenarioGradient
import MathFinLib.Risk.EntropicRisk
import MathFinLib.Risk.DistortionRisk
import MathFinLib.Risk.DynamicSuperhedging
import MathFinLib.Risk.LawInvariance
import MathFinLib.Risk.OptionalDecomposition
import MathFinLib.Risk.ComponentVaR
import MathFinLib.Risk.ContractRisk
import MathFinLib.Risk.Credit.OneFactorCopula
import MathFinLib.Risk.Credit.OneFactorMerton
import MathFinLib.Risk.Credit.TrancheLeg
import MathFinLib.Risk.Credit.VasicekIRB
import MathFinLib.Risk.Delbaen
import MathFinLib.Risk.DelbaenExpectedShortfall
import MathFinLib.Risk.DiscreteDeltaHedge
import MathFinLib.Risk.DiscreteExponentialHedging
import MathFinLib.Risk.Elicitability
import MathFinLib.Risk.Expectile
import MathFinLib.Risk.ExponentialIndifference
import MathFinLib.Risk.Spectral
import MathFinLib.Risk.ExposureMeasures
import MathFinLib.Risk.GaussianExpectedShortfall
import MathFinLib.Risk.PortfolioOptimization
import MathFinLib.Risk.SemistaticExponentialHedging
import MathFinLib.Risk.SemistaticSuperhedging
import MathFinLib.Pricing.StatePrices
import MathFinLib.Risk.GaussianRiskMarkowitz
import MathFinLib.Risk.HedgedExpectedShortfall
import MathFinLib.Risk.HedgedRisk
import MathFinLib.Risk.Superhedging
import MathFinLib.Risk.SuperhedgingOnGrid
import MathFinLib.Risk.UtilityDerivation
import MathFinLib.Risk.VaRSuperadditivity
import Architect
import MathFinLib.Models.Binomial.BarrierReflection
import MathFinLib.Models.Binomial.BarrierMarket
import MathFinLib.Pricing.AmericanPrice
import MathFinLib.Pricing.AttainableClaims
import MathFinLib.Models.Binomial.AmericanMarket
import MathFinLib.Models.Binomial.AmericanPutPremium
import MathFinLib.Models.Rates.VasicekMarketPDE
import MathFinLib.Choice.Performance.KellyNumeraire
import MathFinLib.Risk.JointElicitability
import MathFinLib.Risk.CompleteMixability
import MathFinLib.Risk.CompleteMixability.LargeN
import MathFinLib.Risk.CompleteMixability.WorstValueAtRisk
import MathFinLib.Risk.ConvexOrderSums
import MathFinLib.Probability.Laws.Strassen
import MathFinLib.Probability.Laws.WeakTransport.BrenierStrassen
import MathFinLib.Probability.Martingales.MarkovMartingale
import MathFinLib.Probability.Martingales.Kellerer.RawFiltration
import MathFinLib.Risk.CounterpartyRisk
import MathFinLib.Models.Binomial.PathMeasure
import MathFinLib.Probability.Brownian.BrownianDoobMaximal
import MathFinLib.Probability.Discrete.SnellDoobDecomposition
import MathFinLib.Models.Credit.HazardCurve
import MathFinLib.Models.Credit.JointCVA
import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto
import MathFinLib.Probability.Brownian.Ito.StochasticFubiniProcess
import MathFinLib.Probability.Brownian.Ito.UnitIntegrandBrownian
import MathFinLib.Models.StochVol.HestonSmallVolOfVol
import MathFinLib.Probability.Brownian.ReflectionPrinciple
import MathFinLib.Probability.Brownian.DonskerMaximum
import MathFinLib.Probability.Brownian.FirstPassage
import MathFinLib.Probability.Brownian.TiltedBrownianMaximum
import MathFinLib.Probability.Brownian.NowhereDifferentiable
import MathFinLib.Probability.Brownian.IteratedLogarithm
import MathFinLib.Probability.Brownian.Reflected.ReflectedOUHalfNormal
import MathFinLib.Choice.Utility.VonNeumannMorgensternRepresentation
import MathFinLib.Models.Rates.Jamshidian
import MathFinLib.Models.Rates.CMSContract
import MathFinLib.Models.Credit.DefaultTime
import MathFinLib.Probability.Brownian.SDE.GyongyMimicry
import MathFinLib.Models.ModelFree.StaticHedgeMarket
import MathFinLib.Models.Rates.HJMHoLee
import MathFinLib.Risk.DependenceUncertainty
import MathFinLib.Risk.DelbaenFatou
import MathFinLib.Pricing.DCF.ExitLaw
import MathFinLib.Pricing.DCF.AdjustedContinuation
import MathFinLib.Models.Rates.HJMBondDynamics
import MathFinLib.Models.Rates.HJMDiscountedBond
import MathFinLib.Models.Rates.HJMTrading
import MathFinLib.Probability.Brownian.VectorMartingaleRepresentation
import MathFinLib.Probability.Brownian.LocalMartingaleRepresentation
import MathFinLib.Pricing.VectorMarketCompleteness
import MathFinLib.Pricing.FundedHedge
import MathFinLib.Pricing.DCF.ScheduleValue
import MathFinLib.Pricing.DCF.FundedValuation
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
import MathFinLib.Probability.Martingales.LocalBracket
import MathFinLib.Probability.Martingales.BurkholderDavisGundy
import MathFinLib.Probability.Martingales.ItoBracket
import MathFinLib.Probability.Martingales.SemimartingaleIntegral
import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
import MathFinLib.Probability.Martingales.Semimartingale.Integral
import MathFinLib.Probability.Martingales.Semimartingale.BurkholderInequality
import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
import MathFinLib.Probability.Martingales.Semimartingale.PathwiseIto
import MathFinLib.Probability.Martingales.Semimartingale.ItoFormula
import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaContinuous
import MathFinLib.Probability.Martingales.LocalTime.ItoTanaka
import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential
import MathFinLib.Pricing.FTAP.Continuous.IntegralGains
import MathFinLib.Probability.Martingales.StochasticIntegral
import MathFinLib.Models.Binomial.RobustDuality
import MathFinLib.Models.StochVol.SABR.WellPosedness
import MathFinLib.Models.StochVol.SABR.RightTail
import MathFinLib.Probability.Brownian.SDE.LipschitzSolution
import MathFinLib.Probability.Brownian.SDE.HolderSolution
import MathFinLib.Probability.Brownian.SDE.FeynmanKac
import MathFinLib.Probability.Brownian.SDE.FeynmanKacConstruction
import MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative
import MathFinLib.Probability.Brownian.SDE.UnitBallUniqueness
import MathFinLib.Probability.Brownian.SDE.VolterraEquation
import MathFinLib.Probability.Brownian.SDE.VolterraExistence
import MathFinLib.Pricing.DiffusionMarket
import MathFinLib.Pricing.MarkovMarket
import MathFinLib.Pricing.Fourier.FourierCallPrice
import MathFinLib.Models.Jumps.JumpDiffusionMerton
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
import MathFinLib.Probability.Analysis.AlexandrovTheorem
import MathFinLib.Probability.Analysis.Viscosity.ViscosityComparison
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoMoments
import MathFinLib.Probability.Analysis.SemianalyticIntegral
import MathFinLib.Probability.Laws.Entropy.MomentConstraints
import MathFinLib.Pricing.RobustAmericanPrice
import MathFinLib.Probability.Martingales.RobustSnell.MartingaleLaws
import MathFinLib.Probability.Filtering.ZakaiUniqueness
import MathFinLib.Probability.Analysis.SeparatedLimits
import MathFinLib.Models.ModelFree.AdaptedHedging
import MathFinLib.Models.ModelFree.SemistaticDuality
import MathFinLib.Models.ModelFree.SpxVix.Counterexamples
import MathFinLib.Models.Credit.CIRIntensity
import MathFinLib.Pricing.CovarianceMarket
import MathFinLib.Pricing.ProportionalCosts
import MathFinLib.Probability.Brownian.LevyFamily
import MathFinLib.Pricing.FTAP.FTAPOnePeriodVector
import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology
import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegral
import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralCriteria
import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed
import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
import MathFinLib.Probability.Martingales.Semimartingale.Compensator
import MathFinLib.Probability.Martingales.Semimartingale.Special
import MathFinLib.Probability.Martingales.Semimartingale.PredictableSection
import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracketIntegral
import MathFinLib.Probability.Martingales.Semimartingale.PredictableProjection
import MathFinLib.Probability.Martingales.Semimartingale.KunitaWatanabe
import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleEquation
import MathFinLib.Probability.Martingales.Semimartingale.SemimartingaleEquationStability
import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
import MathFinLib.Probability.Martingales.Semimartingale.WealthProcesses
import MathFinLib.Pricing.FTAP.Continuous.DelbaenSchachermayer
import MathFinLib.Pricing.FTAP.Continuous.JumpSuperhedging
import MathFinLib.Pricing.FTAP.Continuous.SigmaMartingaleLaw
import MathFinLib.Pricing.FTAP.Continuous.QuadraticHedge
import MathFinLib.Probability.Brownian.Girsanov.GirsanovDensityProcess
import MathFinLib.Pricing.MarketPriceOfRisk
import MathFinLib.Probability.Martingales.Semimartingale.PredictableDensity
import MathFinLib.Models.Jumps.JumpDiffusionMeasureChange
import MathFinLib.Models.Jumps.JumpDiffusionEsscherProcess
import MathFinLib.Pricing.FTAP.Continuous.IntegralCompleteness
import MathFinLib.Pricing.FTAP.Continuous.OptionalDecomposition
import MathFinLib.Pricing.FTAP.Continuous.OptionalDecompositionJumps
import MathFinLib.Pricing.FTAP.Continuous.SellerPriceProcess
import MathFinLib.Pricing.FTAP.Continuous.CompletenessJumps
import MathFinLib.Probability.Analysis.BipolarL0
import MathFinLib.Probability.Analysis.KrepsYan
import MathFinLib.Pricing.FTAP.SuperhedgingPolar
import MathFinLib.Choice.Utility.InadaUtility
import MathFinLib.Choice.Utility.UtilityDualityOptimisers
import MathFinLib.Choice.Utility.MarketUtilityDuality
import MathFinLib.Choice.Utility.RobustMarketUtility
import MathFinLib.Probability.Martingales.Semimartingale.MartingaleGains
import MathFinLib.Pricing.FTAP.Continuous.MinimalEntropyMeasure
import MathFinLib.Risk.ExponentialEntropyDuality
import MathFinLib.Choice.Performance.RatiosExtended
import MathFinLib.Insurance.StandardDeviationPrinciple
import MathFinLib.Markets.DeFi.StableSwap
import MathFinLib.Markets.Microstructure.GlostenMilgrom
import MathFinLib.Models.Binomial.Girsanov
import MathFinLib.Models.Binomial.PathReflection
import MathFinLib.Models.BlackScholes.Dividends
import MathFinLib.Models.BlackScholes.QuantoOption
import MathFinLib.Models.Jumps.MertonJumpDiffusion
import MathFinLib.Models.ModelFree.Knots
import MathFinLib.Models.ModelFree.SABRChainRuleGreeks
import MathFinLib.Models.Rates.ConvexityImmunization
import MathFinLib.Models.Rates.CouponBonds
import MathFinLib.Models.Rates.DeterministicCurve
import MathFinLib.Models.Rates.FRA
import MathFinLib.Models.Rates.InterestRateSwap
import MathFinLib.Models.Rates.VasicekBondPrice
import MathFinLib.Models.StochVol.SABRImpliedVol
import MathFinLib.Pricing.FTAP.FTAP
import MathFinLib.Pricing.SuperhedgingDuality
import MathFinLib.Probability.Brownian.BrownianMarkov
import MathFinLib.Probability.Dependence.ClaytonCopula
import MathFinLib.Probability.Dependence.CopulaFamilies
import MathFinLib.Probability.Dependence.CorrelationFallacies
import MathFinLib.Probability.Gaussian.BivariateNormalCDF
import MathFinLib.Probability.Gaussian.WeakForwardUniqueness
import MathFinLib.Probability.Jumps.PoissonCounting
import MathFinLib.Probability.Laws.CallTransform
import MathFinLib.Probability.Laws.ExtremeValue
import MathFinLib.Probability.Laws.GeneralizedPareto
import MathFinLib.Probability.Laws.Rademacher
import MathFinLib.Probability.Laws.StudentT
import MathFinLib.Probability.Martingales.StoppingRule
import MathFinLib.Risk.Credit.CreditMetrics
import MathFinLib.Risk.SACCRExposure
import MathFinLib.Risk.SignedNetworkBalance
import MathFinLib.Risk.StudentTValueAtRisk
import MathFinLib.Risk.SystemicRiskSets
import MathFinLib.Risk.LambdaValueAtRisk
import MathFinLib.Probability.Brownian.BassMartingale
import MathFinLib.Models.ModelFree.SemimartingaleHedgingStability

/-!
# The blueprint: a map of the field's landmarks

Declares the blueprint nodes by tagging existing declarations **post hoc** with LeanArchitect's
`attribute [blueprint …]`. The tags live HERE, in a leaf module nothing imports, so the proof
modules are untouched: their sources keep their verification-ledger hashes (zero restale), and
the dependency edges are *inferred from the proof terms* (`Architect.collectUsed` — a transitive
walk that stops at tagged constants, so edges pass through untagged helpers). The graph in
`docs/blueprint.md` is generated ground truth, never hand-drawn.

A node is one of three things (`docs/specs/2026-11-08-organization-design.md`, §5):

1. a **landmark**: a definition or theorem with a textbook name, stated at the generality the
   library proves;
2. a **joint**: a theorem whose statement involves two of valuation, choice and risk;
3. a **shared definition** that the landmarks of more than one cell use.

A waypoint is not a node: a proof step, a hypothesis bundle, a special case of a landmark that
is already a node, or a bridge between two encodings. Its corpus entries hang on the nearest
landmark, and a label that was folded into a landmark is recorded in
`docs/blueprint_retired.toml`, so old issues and pull requests still resolve. The tags below are
grouped by the cell of `docs/taxonomy.toml` that holds the declaration's module.

Titles are textbook names. Any narrowing — a finite state space, one date, a hypothesis in
place of a derivation — is said in the statement, never in the title: `(statement := …)` is one
honest paragraph of what the Lean declaration proves, with the deferrals named.

Regenerate after touching the nodes:

  `lake build MathFinLib.Blueprint && lake exe blueprint_export MathFinLib.Blueprint`
  then `python3 tools/blueprint_render.py` (see that file's header).
-/

@[expose] public section

-- ===== upstream: the driving noise and the local martingale =====

attribute [blueprint "def:brownian-motion"
  (title := "Brownian motion (Mathlib, upstream)")
  (statement := /-- The driving noise: independent stationary Gaussian increments, $B_t \sim
  N(0,t)$ — `IsPreBrownianReal`, now in Mathlib. Rémy Degenne's `brownian-motion` package, on
  which this library also builds, supplies the continuous modification and the filtered
  versions. -/)]
  ProbabilityTheory.IsPreBrownianReal

attribute [blueprint "def:filtered-brownian-motion"
  (title := "Brownian motion of a filtration (BrownianMotion, upstream)")
  (uses := ["def:brownian-motion"])
  (statement := /-- A Brownian motion $B$ is a Brownian motion of the filtration $\mathcal F$ when
  it is adapted to $\mathcal F$ and $B_t-B_s$ is independent of $\mathcal F_s$ for $s \le t$:
  `IsFilteredPreBrownian`, from Rémy Degenne's `brownian-motion` package. The filtration may carry
  more information than $B$ alone, such as other Brownian motions or a random starting point; every
  measurable Brownian motion is one of its own filtration. -/)]
  ProbabilityTheory.IsFilteredPreBrownian

attribute [blueprint "def:local-martingale"
  (title := "Local martingale (BrownianMotion, upstream)")
  (statement := /-- A process $M$ is a local martingale for a filtration $\mathbb{F}$ when a
  localizing sequence of stopping times $\tau_n$ makes each stopped process $M^{\tau_n}$ a
  càdlàg martingale: `IsLocalMartingale`, from Rémy Degenne's `brownian-motion` package. -/)]
  ProbabilityTheory.IsLocalMartingale

attribute [blueprint "thm:continuous-martingale-bracket"
  (title := "The bracket of a continuous local martingale")
  (uses := ["def:local-martingale"])
  (statement := /-- A continuous adapted local martingale $M$ started at $0$, on a complete
  filtration, has a continuous adapted nondecreasing process $A$ with $M^2-A$ a local martingale
  (`exists_isLocalBracket`). It is unique up to indistinguishability (`IsLocalBracket.ae_eq`), and
  the sums of squared increments of $M$ along the dyadic grids of $[0,T]$ converge to it uniformly
  on $[0,T]$ in probability (`IsLocalBracket.tendsto_measure_sqSum`). -/)]
  MathFinLib.exists_isLocalBracket

attribute [blueprint "thm:burkholder-davis-gundy"
  (title := "The Burkholder–Davis–Gundy inequalities for continuous local martingales")
  (uses := ["def:local-martingale", "thm:continuous-martingale-bracket"])
  (statement := /-- Let $M$ be an adapted continuous local martingale started at $0$ with bracket
  $A$. For every $p>0$ and $T$, $E\sup_{t\le T}|M_t|^p\le C_p\,E A_T^{p/2}$ and
  $E A_T^{p/2}\le C_p\,E\sup_{t\le T}|M_t|^p$ (`IsLocalBracket.lintegral_rpow_le`), with
  $C_p=2^{p(p+5)/2+1}$, which is not the best constant. The same holds over all times
  (`IsLocalBracket.lintegral_iSup_rpow_le_and`). Neither side is assumed to be finite, and the
  filtration need not be complete. Martingales with jumps are not covered. -/)]
  MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le

attribute [blueprint "thm:local-martingale-integral"
  (title := "The stochastic integral against a continuous local martingale")
  (uses := ["thm:continuous-martingale-bracket"])
  (statement := /-- Let $M$ be a continuous adapted local martingale started at $0$ on a complete
  filtration, and $H$ predictable and locally bounded. There is a continuous adapted $N$ which,
  stopped at any time up to which $M$ and $H$ are bounded, is the $L^2$ integral of $H$ against the
  stopped $M$. It is unique (`IsLocalMartingaleIntegral.ae_eq`) and a local martingale
  (`IsLocalMartingaleIntegral.isLocalMartingale`). -/)]
  MathFinLib.IsIntegrandFor.exists_isLocalMartingaleIntegral

-- ===== probability/discrete: Discrete time =====

attribute [blueprint "def:finite-stationary-distribution"
  (title := "Stationary distribution of a finite chain")
  (statement := /-- A probability vector is stationary when multiplication by the transition
  matrix on the right fixes its row of weights. -/)]
  MathFinLib.FiniteMarkov.IsStationary

attribute [blueprint "def:markov-path-measure"
  (title := "The Markov path measure")
  (statement := /-- The law on infinite paths of a countable-state Markov chain, constructed
  from the initial law and the kernel that applies the transition rule to the last state. -/)]
  MathFinLib.markovPathMeasure

attribute [blueprint "thm:markov-path-law"
  (title := "Ionescu–Tulcea theorem: the law of a Markov chain")
  (statement := /-- The law of a countable-state Markov chain, constructed on infinite
  trajectories by Mathlib's Ionescu–Tulcea trajectory kernels from kernels reading only the
  last history coordinate; the finite-path factorization $P(X_0{=}i_0,\dots,X_n{=}i_n) =
  \mathrm{init}(i_0)\prod_k P(i_k,i_{k+1})$ is derived by induction through the comp-product
  recursion of the marginals (Saporito 1.1.2). -/)]
  MathFinLib.markovPathMeasure_cylinder

attribute [blueprint "thm:finite-chain-visit-convergence"
  (title := "Convergence of finite-chain visit probabilities")
  (statement := /-- For a finite irreducible aperiodic chain with stationary distribution $\pi$,
  the probability of visiting state $j$ at step $n$ from state $i$ tends to $\pi_j$. -/)]
  MathFinLib.FiniteMarkov.tendsto_chainLaw_visit

attribute [blueprint "thm:perron-frobenius-markov"
  (title := "Ergodicity of a finite irreducible Markov chain")
  (statement := /-- For a finite Markov chain with irreducible transition matrix $P$: there is a
  unique stationary distribution $\pi$, strictly positive; every state is recurrent; for every
  initial law and every $f$ the time averages $\frac1n\sum_{k<n} f(X_k)$ converge almost surely
  to $\pi f$; and if $P$ is aperiodic the law of $X_n$ converges to $\pi$. The almost-sure
  theorem is proved through the Poisson equation $(I-P)g = f - \pi f$ and a strong law for the
  martingale $\sum_{k<n}(g(X_{k+1}) - Pg(X_k))$, with no excursion theory. -/)]
  MathFinLib.FiniteMarkov.finite_chain_ergodicity

attribute [blueprint "def:snell-envelope"
  (title := "Snell envelope")
  (statement := /-- For an adapted reward $Z$ on a discrete-time filtered probability space, a
  horizon $N$ and a set $X$ of exercise dates, the backward recursion $U_N = Z_N$,
  $U_i = \max(Z_i, E[U_{i+1} \mid \mathcal F_i])$ at $i \in X$ and $U_i = E[U_{i+1} \mid
  \mathcal F_i]$ otherwise, frozen at $Z_N$ after the horizon. -/)]
  MathFinLib.snellEnvelope

attribute [blueprint "thm:snell-doob-decomposition"
  (title := "Doob decomposition of the Snell envelope")
  (statement := /-- For an adapted integrable reward $Z$ with horizon $N$ on a discrete-time
  filtered probability space, the Snell envelope is $U = M + A$ with $M$ a martingale and $A$
  predictable, $A_0 = 0$, unique up to almost-sure equality. The compensator $A$ is almost surely
  nonincreasing and does not move on the continuation region: at a step $i < N$ where $Z_i < U_i$,
  $A_{i+1} = A_i$. With a prescribed set of exercise dates that includes maturity, the predictable
  part is still nonincreasing (`predictablePart_scheduledSnell_antitone`) and stays zero up to and
  including the first eligible contact (`predictablePart_eq_zero_through_snellContactOn`). -/)]
  MathFinLib.snellEnvelope_doob_decomposition

attribute [blueprint "thm:complete-market-scheduled-exercise-hedge"
  (title := "Hedging scheduled exercise in a complete market")
  (statement := /-- Suppose a finite-dimensional complete market has an equivalent martingale
  measure, and take an adapted integrable discounted reward with deterministic initial Snell value.
  Bounded predictable holdings with predictable nondecreasing cumulative consumption reproduce the
  Snell envelope almost surely through maturity, and at the first eligible contact the portfolio
  pays the reward with zero consumption (`IsEMM.exists_snellHedge_of_isCompleteMarket`). If every
  nonempty terminal-information event has positive mass, the hedge holds at every state. -/)]
  MathFinLib.IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket

attribute [blueprint "thm:snell-envelope"
  (title := "Snell's theorem: the envelope is the value of optimal stopping")
  (statement := /-- For an adapted integrable reward $Z$ with horizon $N$ on a discrete-time
  filtered probability space, exercisable at every date, the Snell envelope $U$ is a
  supermartingale, lies almost surely below every supermartingale that dominates $Z$ up to $N$, and
  its expectation at $0$ is the supremum of $E[Z_\tau]$ over the stopping times $\tau \le N$,
  attained by the first time the envelope meets the reward. For stopping times $\sigma \le \tau \le
  N$, $E[Z_\tau \mid \mathcal F_\sigma] \le U_\sigma$ (`condExp_stoppedValue_le_snellEnvelope`). The
  minimality holds more generally for a set of exercise dates (`snellEnvelope_le_supermartingale`).
  -/)]
  MathFinLib.snellEnvelope_optimalStopping

attribute [blueprint "thm:dynkin-game-saddle"
  (title := "A stopping game in discrete time has a saddle point")
  (uses := ["def:snell-envelope"])
  (statement := /-- Two players stop a game with the horizon $N$. If the first stops no later than the
  second, at $\tau\le\sigma$, the payment is $X_\tau$, otherwise it is $Y_\sigma$, for adapted
  integrable $X$ and $Y$ with $X_i\le Y_i$ before $N$. Let $V_N=X_N$ and
  $V_i=\max(X_i,\min(Y_i,E[V_{i+1}\mid\mathcal F_i]))$. Then there are stopping times
  $\tau',\sigma'\le N$ such that $\tau'$ earns at least $E[V_0]$ against every $\sigma$, and
  $\sigma'$ pays at most $E[V_0]$ against every $\tau$. If the second player can never gain by
  stopping, $V$ is the Snell envelope of $X$ (`isDynkinValue_snellEnvelope`). -/)]
  MathFinLib.IsDynkinValue.exists_saddle

attribute [blueprint "thm:convertible-bond-game"
  (title := "A callable convertible bond is a game between holder and issuer")
  (uses := ["thm:dynkin-game-saddle"])
  (statement := /-- On a binomial tree with a constant default intensity $\lambda\ge0$ and
  $0<d<e^{r+\lambda}<u$, take the bond that is worth $\max(\kappa S,F)$ at maturity and
  $\max(\min(Q,C),\kappa S)$ before, with $Q$ the discounted expected value one step later, recovery
  on default included, $C$ the call price and $\kappa S$ the conversion value. This is the value of the
  game in which the holder chooses when to convert and the issuer when to call: converting at the
  first date at which conversion is worth the bond gives at least that value against every call time,
  and calling at the first date at which the call price is at most the bond gives at most that value
  against every conversion time. -/)]
  MathFinLib.convertibleBondPrice_saddle

attribute [blueprint "thm:exponential-martingale-independent-increments"
  (title := "Exponential martingale from independent increments")
  (statement := /-- Let $X$ be adapted with integrable $e^{X_t}$. If each increment $X_t-X_s$
  is independent of the past at $s$ and has exponential mean $e^{\psi(t)-\psi(s)}$, then
  $e^{X_t-\psi(t)}$ is a martingale. -/)]
  MathFinLib.martingale_exp_sub_of_indep_increments

attribute [blueprint "thm:martingale-transform"
  (title := "Martingale transform")
  (statement := /-- For a martingale $M$ and a bounded predictable $A$ on a finite measure
  space, $(A \cdot M)_n = \sum_{k<n} \langle A_{k+1}, M_{k+1} - M_k \rangle$ is a martingale:
  the discrete stochastic integral, and the gains process of a trading strategy. -/)]
  MathFinLib.martingaleTransform_isMartingale

attribute [blueprint "thm:doob-decomposition"
  (title := "Doob decomposition")
  (statement := /-- Every adapted integrable process $f$ with values in a Banach space, over a
  discrete filtration, is $f = M + A$ with $M$ a martingale and $A$ predictable ($A_{n+1}$ is
  $\mathcal{F}_n$-measurable) with $A_0 = 0$; the decomposition is unique up to almost-sure
  equality. It is Mathlib's `martingalePart` and `predictablePart`, packaged as the textbook
  existence-and-uniqueness statement. -/)]
  MathFinLib.doob_decomposition

attribute [blueprint "thm:doob-maximal-inequality"
  (title := "Doob's $L^p$ maximal inequality")
  (statement := /-- For a nonnegative submartingale $Y$ with right-continuous paths on a finite
  measure space, indexed by a second-countable linear order ($\mathbb N$, $\mathbb R_{\ge 0}$,
  $\mathbb R$), $p > 1$ and a time $T$,
  $E\bigl[(\sup_{t \le T} Y_t)^p\bigr] \le \bigl(\tfrac{p}{p-1}\bigr)^p E[Y_T^p]$, in
  $[0, \infty]$. In discrete time this is
  $\|\max_{k \le n} f_k\|_p \le \tfrac{p}{p-1}\|f_n\|_p$. -/)]
  MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le

attribute [blueprint "thm:brownian-doob-maximal"
  (title := "Doob's maximal inequality for Brownian motion")
  (statement := /-- For a filtered pre-Brownian motion $B$ with continuous paths and $t \ge 0$,
  $E\bigl[\sup_{s \le t} |B_s|^2\bigr] \le 4t$: Doob's $L^2$ maximal inequality for the
  martingale $B$, with $E[B_t^2] = t$. -/)]
  ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le

attribute [blueprint "thm:martingale-convergence"
  (title := "Convergence of L²-bounded martingales")
  (statement := /-- A real martingale on a finite measure space with $\sup_n \|f_n\|_{L^2} \le
  R$ converges almost surely and in $L^2$ to its limit process. The $L^2$-bounded case only;
  the $L^1$-bounded theorem by upcrossings is Mathlib's and is not restated. -/)]
  MathFinLib.martingale_ae_tendsto_and_eLpNorm_two_tendsto

-- ===== probability/martingales: Continuous martingales =====

attribute [blueprint "thm:bracket-compensator"
  (title := "Bracket of the Itô integral")
  (statement := /-- $M^2 - \langle M\rangle$ is a martingale: $\mathbb{E}[M_b^2 - \langle
  M\rangle_b \mid \mathcal{F}_a] = M_a^2 - \langle M\rangle_a$ for $a \le b \le T$. Expanding
  $(M_b-M_a)^2$, the cross term collapses by the martingale property of $M$, and the bracket
  increment splits off the conditional expectation because $\langle M\rangle_a$ is adapted —
  which holds because the predictable $\sigma$-algebra, traced onto a band
  $(a,b]\times\Omega$, is $\mathcal{B}(\mathbb{R}_{\ge 0})\otimes \mathcal{F}_b$-measurable.
  The bracket is the pathwise integral $\int\varphi^2\,dt$; that it is the limit of the
  realized quadratic variation is `thm:bracket-quadratic-variation`. -/)]
  MathFinLib.BracketCompensator.condExp_sq_sub_bracket

attribute [blueprint "thm:finite-variation-local-martingale"
  (title := "A continuous local martingale of finite variation vanishes")
  (statement := /-- Let $M$ be an adapted continuous local martingale with $M_0 = 0$ whose
  paths have locally bounded variation. Then, almost surely, $M_t = 0$ for all $t$ at once. The
  proof stops $M$ at the exit times of $|M| + V$ from a ball, $V$ the variation process: the
  stopped process is a bounded martingale of bounded variation, whose second moment is the mean
  sum of squared increments, at most the variation times the mean largest increment, which tends
  to $0$ by dominated convergence. The tagged statement asks every path to be continuous and of
  locally bounded variation and needs nothing of the filtration; its companions in the module, the
  almost-sure-variation version and the uniqueness of the semimartingale decomposition
  `ae_forall_eq_of_decomposition`, assume the filtration $P$-complete. -/)]
  MathFinLib.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation

attribute [blueprint "def:markov-martingale"
  (title := "Markov martingales")
  (statement := /-- A process $X$ is Markov for a filtration $(\mathcal F_t)$ when
  $E[f(X_t) \mid \mathcal F_s] = E[f(X_t) \mid X_s]$ almost surely for $s \le t$ and bounded
  measurable $f$ (`IsMarkovProcess`); a Markov martingale is a martingale that is Markov for the
  same filtration. The filtration is an argument, raw or satisfying the usual conditions. An adapted
  process with increments independent of the past is Markov (`isMarkovProcess_of_indep_sub`), so
  Brownian motion is a Markov martingale for every filtration that makes it a filtered pre-Brownian
  motion (`IsFilteredPreBrownian.isMarkovMartingale`). -/)]
  MathFinLib.IsMarkovMartingale

attribute [blueprint "def:stopping-rule"
  (title := "Bounded stopping rule")
  (statement := /-- A stopping time of a filtration with values in $[0,T]$: the exercise rules over
  which an American claim is maximised. -/)]
  MathFinLib.StoppingRule

-- ===== probability/brownian: Brownian calculus =====

attribute [blueprint "thm:reflection-principle"
  (title := "Reflection principle for Brownian motion")
  (uses := ["def:brownian-motion"])
  (statement := /-- For a Brownian motion $B$, $t \ge 0$ and $a > 0$,
  $P(B_s \ge a \text{ for some } s \le t) = 2P(B_t \ge a)$. Proved without the strong Markov
  property: first passages on finite grids, the Markov property at fixed times and Gaussian
  symmetry bound the grid maxima from both sides, and path continuity passes to the limit. It is
  the case $x = a$ of the joint law of the maximum and the endpoint,
  $P(B_s \ge a \text{ for some } s \le t,\ B_t < x) = P(B_t > 2a - x)$ for $x \le a$
  (`IsBrownianReal.reflection_inter_lt`), which the same grid argument proves. -/)]
  ProbabilityTheory.IsBrownianReal.reflection_principle

attribute [blueprint "thm:donsker-invariance"
  (title := "Donsker's invariance principle")
  (uses := ["def:brownian-motion", "thm:lindeberg-clt"])
  (statement := /-- For each $n$ let $\xi_{n,0}, \dots, \xi_{n,n-1}$ be independent real steps
  with mean $0$ and variance $1$, on a probability space which may change with $n$, and let the
  squares of all steps be uniformly integrable. The random walks of $n$ steps, divided by
  $\sqrt n$ and linearly interpolated, converge in law in $C([0,1])$ to Brownian motion. The steps
  of a row need not have the same law. By the reflection principle
  $P(\max_{k \le n} S_k \ge a\sqrt n) \to 2P(N \ge a)$ for $a > 0$ and $N$ standard normal
  (`tendsto_measure_exists_le_sum`). The general form is for rows of independent steps, real or in
  $\mathbb R^d$, under the condition of Lindeberg, in $C([0,\infty))$ with uniform convergence on
  compact time intervals; the limit is a continuous Gaussian process with independent increments
  (`tendstoInDistribution_interpolatedWalk_of_lindeberg`,
  `tendstoInDistribution_interpolatedWalk_pi_of_lindeberg`). The finite-dimensional laws converge
  by Lindeberg's theorem, and Ottaviani's inequality bounds the oscillation between the points of
  a grid. No rate of convergence is proved. -/)]
  MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval

attribute [blueprint "thm:strong-markov"
  (title := "Strong Markov property of Brownian motion")
  (uses := ["def:brownian-motion"])
  (statement := /-- Let $X$ be a pre-Brownian motion for a filtration $(\mathcal F_t)$, adapted with
  increments $X_v - X_u$ independent of $\mathcal F_u$, whose paths are continuous almost surely.
  For an almost surely finite stopping time $\tau$, the restarted process
  $s \mapsto X_{\tau + s} - X_\tau$ is a Brownian motion independent of $\mathcal F_\tau$. The
  simple Markov property at fixed times passes to stopping times with countably many values, and
  to a general stopping time through its dyadic approximations, by dominated convergence on the
  finite-dimensional marginals. A stopping time and $\mathcal F_\tau$, not an optional time and
  $\mathcal F_{\tau+}$. -/)]
  ProbabilityTheory.IsFilteredPreBrownian.strong_markov

attribute [blueprint "thm:first-passage-increment"
  (title := "First-passage increments of Brownian motion")
  (uses := ["thm:strong-markov", "thm:reflection-principle"])
  (statement := /-- For a Brownian motion $X$ with measurable sections, continuous paths and
  first-passage times
  $\tau_c = \inf\{t : X_t \ge c\}$, levels $a > 0$, $b \ge 0$, an event $A \in \mathcal F_{\tau_a}$
  of the natural filtration and $t \ge 0$,
  $P(A \cap \{\tau_{a+b} \le \tau_a + t\}) = P(A)\,P(\tau_b \le t)$: the time to climb from $a$ to
  $a + b$ is independent of the past and has the law of $\tau_b$. For $u>0$, the reflection
  principle gives $P(\tau_a \le u) = 2\Phi(-a/\sqrt u)$, which tends to one as $u$ grows. The
  strong Markov property restarts the path at $\tau_a$. -/)]
  MathFinLib.measure_inter_hittingAfter_Ici_add_le

attribute [blueprint "thm:reflected-ou-half-normal"
  (title := "Reflected Ornstein–Uhlenbeck law at a fixed time")
  (uses := ["def:brownian-motion", "thm:reflection-principle"])
  (statement := /-- For $\nu, G > 0$ and a Brownian motion $B$ with continuous paths, a path-by-path
  solution on $[0, H]$ of the Ornstein–Uhlenbeck equation $dX = -\nu X\,dt + G\,dB$ reflected at $0$
  by the Skorokhod map and started at $0$ has, at each time $t \le H$, the law of
  $|N(0, G^2(1 - e^{-2\nu t})/(2\nu))|$. The equation is solved path by path with the integrating
  factor: $X_t = e^{-\nu t}\,\Gamma(M)_t$ for the pathwise integral $M$ of $G e^{\nu s}\,dB_s$,
  which is a Brownian motion on the clock $G^2(e^{2\nu t} - 1)/(2\nu)$, and the reflection of a
  Brownian path at a fixed time is the maximum of its time-reversed increments, whose law is given
  by the reflection principle. Reflection at the zero floor and additive noise only; this is not
  an instance of a Lipschitz-diffusion reflected SDE theorem. -/)]
  MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw

attribute [blueprint "thm:running-minimum-drift"
  (title := "Running minimum of a Brownian motion with drift")
  (uses := ["thm:reflection-principle", "def:standard-normal-cdf"])
  (statement := /-- For a Brownian motion $B$, $\sigma > 0$, $b > 0$, $T > 0$ and a drift $m$,
  $P(m s + \sigma B_s \le -b \text{ for some } s \le T) = \Phi\big(\tfrac{-b - mT}{\sigma\sqrt T}\big)
  + e^{-2mb/\sigma^2}\,\Phi\big(\tfrac{-b + mT}{\sigma\sqrt T}\big)$. Girsanov removes the
  drift, and the joint law of the running maximum and the endpoint, tilted by the Girsanov density,
  gives the two terms; the strict inequality has the same probability. -/)]
  MathFinLib.Contracts.BlackScholes.measure_exists_drift_le

attribute [blueprint "thm:brownian-nowhere-differentiable"
  (title := "Brownian paths are nowhere differentiable")
  (uses := ["def:brownian-motion"])
  (statement := /-- Almost surely, a pre-Brownian path has no right derivative at any time $x \ge 0$.
  Three consecutive increments of size at most $c/n$ have probability $O(n^{-3/2})$ at a fixed
  grid position. Summing over the grid on a bounded interval gives $O(n^{-1/2})$. -/)]
  ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici

attribute [blueprint "thm:law-iterated-logarithm"
  (title := "Law of the iterated logarithm")
  (uses := ["def:brownian-motion", "thm:reflection-principle", "def:standard-normal-cdf"])
  (statement := /-- For a Brownian motion $B$, almost surely
  $\limsup_{t \to \infty} B_t / \sqrt{2t \log\log t} = 1$. By the reflection principle and the
  Chernoff bound, $B_t < c\sqrt{2t\log\log t}$ for all large $t$ if $c > 1$. The increments over
  $[q^n, q^{n+1}]$ are independent, and by the lower Mills bound and the second Borel–Cantelli
  lemma they are large infinitely often. With the upper bound for $-B$ at the time $q^n$ this gives
  every $c < 1$. The liminf is $-1$, the set of cluster points is $[-1, 1]$
  (`IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log`), and time inversion gives the same as $t \to 0$ with $\log\log(1/t)$. -/)]
  ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log

attribute [blueprint "thm:quadratic-variation"
  (title := "Quadratic variation of Brownian motion")
  (statement := /-- Along the uniform partition of $[0,T]$ into $n$ pieces, $\sum_k
  (B_{t_{k+1}}-B_{t_k})^2 \to T$ in $L^2$ at rate $2T^2/n$: realized variance accumulates
  linearly in time at unit rate — the root of the "$\sigma^2 \cdot$ time" that pervades
  pricing. -/)]
  MathFinLib.QuadraticVariationL2.tendsto_qv

attribute [blueprint "def:simple-ito-integral"
  (title := "Itô integral of a simple process")
  (uses := ["def:filtered-brownian-motion"])
  (statement := /-- A simple process of the filtration $\mathcal F$ is a finite sum
  $V=\sum_i \xi_i\,1_{(s_i,t_i]}$, with $\xi_i$ bounded and $\mathcal F_{s_i}$-measurable. Its
  integral up to time $t$ is $(V\cdot B)_t=\sum_i \xi_i\,(B_{t_i\wedge t}-B_{s_i\wedge t})$. The
  sum makes sense for any process $B$; when $B$ is a Brownian motion of $\mathcal F$, it is a
  martingale of $\mathcal F$, and the integral of a square-integrable predictable integrand is the
  $L^2$ limit of such sums. -/)]
  MathFinLib.FilteredIto.itoSimpleProcess

attribute [blueprint "def:full-horizon-ito-integral"
  (title := "Itô integral on the half-line")
  (statement := /-- Let $B$ be a Brownian motion relative to a filtration: adapted to it, with
  increments independent of the past. The integral of a simple process is
  $\sum_i \xi_i (B_{t_{i+1}}-B_{t_i})$. It extends by density to a linear isometry from the
  predictable square-integrable integrands on $[0,\infty)$ into $L^2(P)$. -/)]
  MathFinLib.FilteredIto.itoIntegralL2

attribute [blueprint "def:ito-integral-clm"
  (title := "Itô integral and Itô isometry")
  (statement := /-- For a Brownian motion $B$ relative to a filtration and a horizon $T$, the Itô
  integral is a linear isometry from the predictable $L^2(P \otimes dt)$ integrands on $[0,T]$
  into $L^2(P)$: $E[(\int_0^T \varphi\,dB)^2] = E\int_0^T \varphi_t^2\,dt$. It is the integral on
  the half-line of the integrand extended by zero. On simple integrands the cross terms of the
  isometry vanish because the increments of $B$ are independent of the past, and the Wiener
  integral of a deterministic integrand is a special case. -/)]
  MathFinLib.FilteredIto.itoIntegralCLM

attribute [blueprint "thm:ito-formula-c2"
  (title := "Itô's formula for Brownian motion")
  (statement := /-- Let $B$ be a Brownian motion of any filtration with continuous paths, and
  $f(t,x)$ with jointly continuous $f$, $f_t$, $f_x$ and $f_{xx}$, with no bound on any of them.
  Almost surely, for every $t \in [0,T]$ at once,
  $f(t,B_t) = f(0,B_0) + \int_0^t (f_t + \tfrac12 f_{xx})(s,B_s)\,ds + \int_0^t f_x(s,B_s)\,dB_s$,
  the stochastic integral being the local Itô integral. Several states and predictable coefficients
  are `thm:ito-formula-predictable-coefficients`. -/)]
  MathFinLib.FilteredIto.ito_formula_brownian_localItoMod

attribute [blueprint "thm:martingale-representation"
  (title := "Martingale representation theorem")
  (uses := ["thm:martingale-representation-vector"])
  (statement := /-- Let $B$ be a Brownian motion with continuous paths and $\mathbb{F}^B$ its
  natural filtration. Every $F \in L^2(\mathcal{F}^B_T)$ is $F = E[F] + \int_0^T \varphi\,dB$ for a
  unique predictable $L^2$ integrand $\varphi$: the range of the Itô isometry is closed, and
  Wiener-exponential totality kills the orthogonal remainder. In martingale form
  (`martingale_representation`), every square-integrable martingale $M$ of $\mathbb{F}^B$ satisfies
  $M_t = M_0 + (\varphi\cdot B)_t$ almost surely for $t \le T$. One dimension, $L^2$ only; the
  local martingales are in `exists_hasItoDifferential_jointNatFiltration`. -/)]
  MathFinLib.exists_itoIntegral_representation

attribute [blueprint "def:continuous-doleans-exponential"
  (title := "Continuous Doléans exponential")
  (statement := /-- For a supplied terminal stochastic integral $W$ and integrand $\theta$,
  the terminal exponential is $\exp(-W-\tfrac12\int_0^T\theta_s^2\,ds)$. -/)]
  MathFinLib.contDoleansExp

attribute [blueprint "thm:girsanov-brownian-characterisation"
  (title := "Girsanov's theorem")
  (statement := /-- Let $B$ be a Brownian motion relative to a filtration and let $\theta$ be
  predictable for that filtration, with $\mathbb{E}\exp(\tfrac12\int_0^T\theta^2\,ds)<\infty$, $\theta$ in $L^2$ on $[0,T]$.
  Under $Q=Z_T\,\mu$, $Z_T$ the Doléans density of $-\theta$, the drift-corrected process
  $B+\int_0^{\cdot\wedge T}\theta\,ds$ is a pre-Brownian motion relative to the same
  filtration on all of $[0,\infty)$. The measure depends on $T$. Bounded $\theta$ is the special case
  `Btheta_isFilteredPreBrownian_predictable_of_bdd`. -/)]
  MathFinLib.isFilteredPreBrownian_of_novikov

attribute [blueprint "thm:girsanov-continuous-emm"
  (title := "Girsanov EMM from the Itô tower")
  (statement := /-- Let $\theta$ be a market price of risk, predictable for a filtration relative
  to which $B$ is a Brownian motion, with $\mathbb{E}\exp(\tfrac12\int_0^T\theta^2\,ds) < \infty$, and
  $Q = Z_T\,\mu$ for the Doléans density $Z_T$ built from the Itô integral of $\theta$. Then
  $Q \approx \mu$ and the discounted price $S_0\exp(\sigma B^\theta_t - \tfrac12\sigma^2 t)$,
  $B^\theta = B + \int_0^{\cdot}\theta\,ds$, is a $Q$-martingale on $[0,T]$: the continuous-time
  equivalent martingale measure is derived from the Itô integral, not the Wald exponential alone.
  The martingale property is the exponential-martingale field of `thm:girsanov-brownian-characterisation` at
  $a = \sigma$. That $t \mapsto Z_t$ is a martingale is not stated. -/)]
  MathFinLib.discounted_isEMM_of_novikov

attribute [blueprint "thm:ito-integral-martingale"
  (title := "General-integrand Itô process is a martingale")
  (statement := /-- For a general predictable $L^2$ integrand $\varphi$ on $[0,T]$, the Itô
  integral process $t \mapsto \int_0^t \varphi\,dB$, taken with an $\mathcal{F}_t$-measurable
  representative at each time, is a `Martingale` in Mathlib's bundled sense, at all times
  $t \ge 0$, for any filtration $\mathcal{F}$ relative to which $B$ is a Brownian motion. It is the object on which the gains-martingale
  guard of the Brownian market is stated: `pricesGainsAtZero_self` is derived through it. Paths
  are not claimed continuous here; a version with every path continuous is
  `exists_continuous_martingale_itoProcessCLM`. -/)]
  MathFinLib.FilteredIto.itoProcess_martingale

attribute [blueprint "thm:bracket-quadratic-variation"
  (title := "The bracket is the quadratic variation of an Itô integral")
  (uses := ["thm:continuous-martingale-bracket", "thm:bracket-compensator",
    "thm:ito-integral-martingale"])
  (statement := /-- Let the probability be complete, $B$ have continuous paths, $\varphi$ be
  predictable and square integrable, and $M$ be the continuous version of $\int\varphi\,dB$. The
  sums of squared increments of $M$ along the dyadic grids of $[0,S]$
  converge to $\int_0^{S\wedge T}\varphi^2\,ds$ in $L^1$. With $A$ the continuous version of
  $t\mapsto\int_0^{t\wedge T}\varphi^2\,ds$, the process $M^2-A$ is a martingale
  for the completed filtration of $B$
  (`exists_isBracket_itoProcess`). -/)]
  MathFinLib.tendsto_integral_abs_sqSum_itoProcess

attribute [blueprint "thm:stochastic-fubini"
  (title := "Stochastic Fubini theorem for the Itô integral")
  (statement := /-- Let $I_T$ be the Itô integral on $[0,T]$, a linear isometry out of $L^2$ of
  the predictable measure. For a Bochner-integrable family $\varphi : A \to L^2$ with jointly
  integrable representatives $\psi$, $\int I_T(\varphi_u)\,d\nu(u) = I_T(g)$ in $L^2(\mu)$ for
  any $g$ representing $s \mapsto \int \psi_u(s)\,d\nu(u)$. The argument holds for any
  continuous linear map out of $L^2$ of a finite measure (`stochFubini_ofCLM`), the Wiener
  integral included (`stochFubini_wiener`). The swap for the integral as a process in $t$ is
  `thm:stochastic-fubini-process`. -/)]
  MathFinLib.StochasticFubini.stochFubini_ito

attribute [blueprint "thm:stochastic-fubini-process"
  (title := "Stochastic Fubini for the integral process")
  (statement := /-- Let $B$ be a Brownian motion with continuous paths and $T > 0$. For a
  Bochner-integrable family $\varphi : A \to L^2$ of integrands on $[0,T]$ with jointly integrable
  representatives $\psi$, the Itô integral processes of $\varphi_u$ have versions $X_u$, for
  $\nu$-almost every $u$, that are jointly measurable in $(u, \omega)$ and continuous in $t$, such
  that almost surely, at every $t \le T$ at once, $\int X_u(t)\,d\nu(u)$ is the continuous
  modification of the integral process of the integrated integrand $g$. The versions come from
  making the integral path a continuous linear map into $L^2(\Omega; C([0,T]))$
  (Doob's $L^2$ inequality bounds its norm by $2$) and taking a jointly measurable version of
  that $L^2$-valued family (`stochFubini_exists_versions`). -/)]
  MathFinLib.StochasticFubini.stochFubini_exists_versions

attribute [blueprint "thm:ito-product-rule"
  (title := "Itô's product rule")
  (statement := /-- Let $dX = a\,dt + \sum_j \sigma_j\,dB^j$ and $dY = b\,dt + \sum_j
  \tau_j\,dB^j$ on $[0,T]$, for a finite Brownian family with continuous paths on a filtration
  that contains the null sets at time zero, with predictable coefficients, the drifts integrable
  and the noise square integrable in time along almost every path. Then $d(XY) = (Xb + Ya +
  \sum_j \sigma_j\tau_j)\,dt + \sum_j (X\tau_j + Y\sigma_j)\,dB^j$. -/)]
  MathFinLib.HasItoDifferential.mul

attribute [blueprint "thm:levy-characterization"
  (title := "Lévy's characterization of Brownian motion")
  (statement := /-- A continuous adapted real process $M$ with $M_0 = 0$ such that $M$ and
  $M_t^2 - t$ are local martingales for a filtration $\mathbb{F}$ is a Brownian motion; the
  filtered version, with increments independent of $\mathbb{F}$, is
  `isFilteredPreBrownian_of_localMartingale`. The hypothesis says that $t$ is a bracket
  of $M$ (`isBrownianReal_of_isLocalBracket`). -/)]
  MathFinLib.LevyCharacterization.isBrownianReal_of_localMartingale

attribute [blueprint "thm:unit-integrand-brownian"
  (title := "A unit integrand gives a Brownian motion")
  (uses := ["thm:levy-characterization", "thm:bracket-compensator", "def:ito-integral-clm"])
  (statement := /-- If $\varphi$ is predictable with $\varphi^2=1$ almost everywhere on $[0,T]$,
  the Itô integral $\int\varphi\,dB$ against a Brownian motion with continuous paths has a
  continuous version on $[0,T]$ that extends to a filtered pre-Brownian motion for the
  null-augmented filtration of $B$. -/)]
  MathFinLib.exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one

attribute [blueprint "thm:local-martingale-iff-zero-drift"
  (title := "A drift plus a local martingale is a local martingale iff the drift vanishes")
  (statement := /-- Let $M$ be an adapted continuous local martingale with $M_0 = 0$ and $a$ a
  rate with almost surely continuous paths, on a $P$-complete filtration. If $X_t = X_0 +
  \int_0^t a_s\,ds + M_t$ almost surely for all $t$, with $X$ adapted and continuous, then $X -
  X_0$ is a local martingale if and only if, almost surely, $a_s = 0$ for every $s > 0$. The
  drift integral of a continuous rate has locally bounded variation, so the uniqueness of the
  decomposition applies, and a continuous rate with vanishing primitive vanishes. The statement is
  abstract in $M$ and needs the filtration to be $P$-complete; its instance at the library's Itô
  process, on a finite horizon and for a filtration that contains the null sets at time zero, is
  \texttt{thm:ito-process-local-martingale-iff-zero-drift}. -/)]
  MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero

attribute [blueprint "thm:ito-process-local-martingale-iff-zero-drift"
  (title := "An Itô process is a local martingale iff its drift vanishes")
  (statement := /-- Let $X$ be adapted with every path continuous and let
  $dX=a\,dt+\sum_j\sigma_j\,dB^j$ on $[0,T]$, for a finite Brownian family with continuous paths on a
  filtration that contains the null sets at time zero. The coefficients are predictable, $a$ is
  integrable and $\sigma_j$ square integrable in time along almost every path. Then $X-X_0$, stopped
  at $T$, is a local martingale if and only if, for almost every path, $a_s=0$ for almost every
  $s\le T$. The noise part has a version that is a continuous local martingale, and a continuous local
  martingale of finite variation is constant. -/)]
  MathFinLib.HasItoDifferential.isLocalMartingale_iff

attribute [blueprint "thm:ito-integral-moments"
  (title := "Moments of Itô integrals and true martingales")
  (uses := ["thm:burkholder-davis-gundy", "def:brownian-family",
    "def:local-ito-pathwise-square-integrable", "thm:ito-process-local-martingale-iff-zero-drift"])
  (statement := /-- Let $dM=\sum_j\varphi_j\,dB^j$ on $[0,T]$ for a finite Brownian family with
  continuous paths, with predictable $\varphi_j$ that are square integrable in time along almost
  every path. For every $p>0$, $E\sup_{t\le T}|M_t|^p$ is finite if and only if $E|M_0|^p$ and
  $E\bigl(\int_0^T\sum_j\varphi_j^2\,ds\bigr)^{p/2}$ are. Predictable $\varphi_j$ with
  $E\bigl(\int_0^T\sum_j\varphi_j^2\,ds\bigr)^{1/2}<\infty$ and an integrable start known at time
  zero give a true martingale with continuous paths for the filtration with the null sets added
  (`HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top`). -/)]
  MathFinLib.HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff

attribute [blueprint "def:brownian-natural-filtration"
  (title := "Natural Brownian filtration")
  (statement := /-- The filtration $\mathcal F^B_t = \sigma(B_u : u \le t)$ generated by a
  process $B$ with measurable coordinates: Mathlib's natural filtration of $B$. -/)]
  MathFinLib.ItoIntegralL2.natFiltration

attribute [blueprint "def:wiener-integral"
  (title := "Wiener integral")
  (statement := /-- For a pre-Brownian motion $B$ under $\mu$ and a horizon $T$, the integral
  $f \mapsto \int_0^T f\,dB$ of a deterministic integrand: the continuous linear map
  $L^2((0,T]) \to L^2(\mu)$ extending the map that sends the indicator of $(s,t]$,
  $0 \le s \le t \le T$, to the increment $B_t - B_s$. It preserves the norm
  (`wienerIntegralLp_norm`). -/)]
  MathFinLib.WienerIntegralL2.wienerIntegralLp

attribute [blueprint "def:malliavin-derivative"
  (title := "The Malliavin derivative")
  (statement := /-- Let $W$ be an isonormal Gaussian process on a Hilbert space $\mathfrak H$, for
  example the Wiener integral of finitely many independent Brownian motions up to a finite horizon
  (`isIsonormal_wienerIsometry`). The derivative
  $D\,f(W(h_1),\dots,W(h_n)) = \sum_i \partial_i f(W(h_1),\dots,W(h_n))\,h_i$, for $f$ of class
  $C^1$ with $f$ and $f'$ of at most exponential growth, is closable from $L^2$ to
  $L^2(\mathfrak H)$ (`isClosable_smoothMalliavinGraph`), and $D$ is its closure. The smooth
  functions of compact support already give this closure
  (`graph_malliavinDeriv_eq_closure_hasCompactSupport`), so the domain is the space
  $\mathbb D^{1,2}$ of the textbooks. For a Lipschitz function $\varphi$ of one variable
  $D\varphi(F)=\varphi'(F)\,DF$ (`HasMalliavinDeriv.comp_lipschitz`), and a variable with
  $DF\ne0$ almost surely has a density (`HasMalliavinDeriv.map_absolutelyContinuous`). -/)]
  MathFinLib.malliavinDeriv

attribute [blueprint "thm:malliavin-ito-duality"
  (title := "Duality of the Malliavin derivative and the Itô integral")
  (uses := ["def:malliavin-derivative", "def:common-filtration-ito-integral",
    "def:brownian-family"])
  (statement := /-- Let $B^j$, $j\in J$ finite, be independent Brownian motions on a filtration, $T$
  a finite horizon and $W$ their Wiener integral, the sum of the Wiener integrals of the members
  (`wienerIsometry_eq_sum_wienerIntegralLp`). Every $F\in\mathbb D^{1,2}$ has a jointly measurable
  derivative $D^j_tF$ (`HasMalliavinDeriv.exists_process`), and
  $E[F\sum_j\int_0^T\varphi^j_t\,dB^j_t] = \sum_j E[\int_0^T D^j_tF\,\varphi^j_t\,dt]$ for all
  predictable square-integrable $\varphi^j$. The adjoint of $D$ on integrands that are not
  predictable is not defined. -/)]
  MathFinLib.HasMalliavinDerivProcess.integral_mul_vectorItoIsometry

attribute [blueprint "thm:brownian-characterisation"
  (title := "The textbook definition of Brownian motion")
  (uses := ["def:brownian-motion"])
  (statement := /-- A real process $B$ is a Brownian motion in Mathlib's sense exactly when $B_0 =
  0$ almost surely, $B_t - B_s \sim N(0, t-s)$ for $s \le t$, its increments are independent, and
  almost every path is continuous. -/)]
  MathFinLib.isBrownianReal_iff

attribute [blueprint "thm:brownian-simple-markov"
  (title := "Brownian motion restarts at a fixed time")
  (uses := ["def:brownian-motion"])
  (statement := /-- Let $B$ have the finite-dimensional laws of Brownian motion. For every $t_0 \ge
  0$ the process $t \mapsto B_{t_0+t} - B_{t_0}$ has them too, and it is independent of $\sigma(B_u
  : u \le t_0)$. The time $t_0$ is not random: this is the simple Markov property. -/)]
  MathFinLib.brownian_markov_property

-- ===== probability/jumps: Jumps =====

attribute [blueprint "thm:compound-poisson-mgf"
  (title := "Compound Poisson moment generating function")
  (statement := /-- For i.i.d. claims $X_i$, the MGF of the $n$-claim sum averaged over $n
  \sim \mathrm{Poisson}(\lambda)$ is $\exp(\lambda(M_X(t) - 1))$. The statement is in this
  mixture form; no claim-count process is constructed. -/)]
  MathFinLib.compoundPoisson_mgf

attribute [blueprint "thm:compound-poisson-wald"
  (title := "Wald's identity for a Poisson count")
  (statement := /-- For a $\mathrm{Poisson}(\Lambda)$ count $N$ independent of i.i.d.
  integrable summands $X_i$, the random sum has mean
  $\mathbb E[\sum_{i<N} X_i] = \Lambda\,\mathbb E[X_0]$. It is the aggregate-claims mean of the
  Cramér–Lundberg model and the jump part of the jump-diffusion mean. -/)]
  MathFinLib.IsCompoundPoisson.integral_compoundSum

attribute [blueprint "def:poisson-random-measure"
  (title := "Poisson random measure")
  (statement := /-- A random measure $N$ on a measurable space $S$ with intensity $m$: the count
  $N(B)$ of every set of finite intensity is $\mathrm{Poisson}(m(B))$, and the counts on all the
  sets disjoint from $D$ are jointly independent of $N(D)$. Equivalently, the counts of finitely
  many pairwise disjoint sets are independent (`isPoissonRandomMeasure_iff_iIndepFun_count`). On
  $\mathbb R \times E$ with the intensity $\mathrm{Leb}|_{[0,\infty)} \otimes \nu$
  (`PoissonRandomMeasure`) it is the jump object of the compensated-Poisson integral and of its
  martingales. -/)]
  MathFinLib.IsPoissonRandomMeasure

attribute [blueprint "thm:poisson-random-measure-exists"
  (title := "Poisson random measures exist")
  (uses := ["def:poisson-random-measure"])
  (statement := /-- For every $\sigma$-finite measure $\nu$ on a measurable space $E$ there are a
  probability space and on it a Poisson random measure on $\mathbb R \times E$ of intensity
  $\mathrm{Leb}|_{[0,\infty)} \otimes \nu$. A finite intensity is realised by a Poisson number of
  i.i.d. points (`isPoissonRandomMeasure_sum_dirac`), and countably many independent Poisson random
  measures add up to one (`IsPoissonRandomMeasure.sum`). The same is proved for every
  $\sigma$-finite intensity on a measurable space (`exists_isPoissonRandomMeasure`). -/)]
  MathFinLib.exists_poissonRandomMeasure

attribute [blueprint "thm:poisson-random-measure-counts"
  (title := "The jumps with marks in disjoint sets are independent Poisson processes")
  (uses := ["def:poisson-random-measure", "def:poisson-process"])
  (statement := /-- Let $N$ be a Poisson random measure with mark-intensity $\nu$ and let the
  measurable sets $A_k$ be pairwise disjoint with $\nu(A_k) < \infty$. There are independent
  Poisson processes $K^k$ of rates $\nu(A_k)$ such that for each $k$, almost surely,
  $N((0,t] \times A_k) = K^k_t$ for all $t$ at once. So the compensated process of one such set is a
  Poisson process minus its mean (`exists_isPoissonProcess_compensatedProcess_eq`). Also, almost
  surely, there is at most one jump at every instant, for all marks together
  (`PoissonRandomMeasure.ae_count_instant`). If the marks lie in a standard Borel space, $N$ is
  almost surely the counting measure of a countable set of points
  (`IsPoissonRandomMeasure.ae_exists_eq_count_restrict`). -/)]
  MathFinLib.PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess

attribute [blueprint "thm:compensated-poisson-integral"
  (title := "Compensated-Poisson integral")
  (statement := /-- Against a Poisson random measure $N$ with mark-intensity $\nu$, every $H$ in the
  $L^2$ closure of the marked simple integrands gives a process $t \mapsto \int_{(0,t]} H\,d\tilde N$
  that is an $L^2$ martingale for the past filtration of $N$ (`martingale_levyIntegralProcess`),
  with mean zero and conditionally mean-zero increments over $(s,t]$, and its $L^2$ norm at every
  time is at most $\|\int H\,d\tilde N\|_{L^2} = \|H\|$, the norm in the Itô–Lévy isometry
  (`itoLevyIntegralL2_norm`). For a marked simple integrand the realized jump quadratic variation
  $\int_{(0,T]\times E} H^2\,dN$ has mean $\mathbb E[(\int_{(0,T]} H\,d\tilde N)^2]$ and its
  difference from $\int H^2\,d\hat\nu$ has mean zero (`integral_jumpQV_clipSimple`,
  `integral_jumpQV_sub_compensator`). The quadratic variation is not stated for a general $H$ of
  the closure. -/)]
  MathFinLib.martingale_levyIntegralProcess_eLpNorm_le

attribute [blueprint "thm:compensated-poisson-stochastic-integral"
  (title := "The compensated-Poisson integral is the stochastic integral")
  (uses := ["thm:compensated-poisson-integral", "thm:general-semimartingale-integral"])
  (statement := /-- Let $N$ be a Poisson random measure with mark-intensity $\nu$, let $\nu(A)$ be
  finite and let $\tilde N_t(A)=N((0,t]\times A)-t\,\nu(A)$. For a complete filtration containing the
  history of $N$ and a predictable locally bounded $H$, the stochastic integral against the process
  $\tilde N(A)$ is, almost surely for all $t$,
  $\int_{(0,t]\times A}H_s\,N(ds,dx)-\nu(A)\int_0^tH_s\,ds$ (`stochInt_compensatedProcess_ae_eq`,
  `compensatedMarkIntegral_indicator_fst`). If
  $H$ is bounded and predictable for the history, it is at each time $T$ the $L^2$ integral of
  $H_s\mathbf 1_{(0,T]\times A}$, so it is square-integrable with mean $0$ and
  second moment $\nu(A)\,\mathbb E\int_0^TH_s^2\,ds$ (`integral_sq_stochInt_compensatedProcess`). -/)]
  MathFinLib.PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt

attribute [blueprint "def:poisson-process"
  (title := "Poisson process")
  (statement := /-- A counting process $N$ of rate $\lambda$: measurable counts, $N_0 = 0$,
  nondecreasing right-continuous paths, independent increments in Mathlib's sense, and
  $N_t - N_s \sim \mathrm{Poisson}(\lambda(t-s))$ for $s \le t$. -/)]
  MathFinLib.IsPoissonProcess

attribute [blueprint "thm:poisson-process-wald"
  (title := "Wald's identity along a Poisson process")
  (statement := /-- For a Poisson process $N$ of rate $\lambda$ and i.i.d. integrable claims
  $X_i$ independent of the count $N_t$, the sum $\sum_{i < N_t} X_i$ is compound Poisson of
  intensity $\lambda t$, and $E[\sum_{i < N_t} X_i] = \lambda t\, E[X_0]$. Only the count at the
  fixed time $t$ enters. The compound Poisson process is
  `IsPoissonProcess.jumpDiffusionProcess_compoundSum`. -/)]
  MathFinLib.IsPoissonProcess.integral_compoundSum

attribute [blueprint "thm:poisson-interarrival-iid"
  (title := "Poisson interarrivals are iid exponential")
  (statement := /-- For a Poisson process $N$ of rate $\lambda > 0$ (right-continuous counting
  paths from $0$, independent increments, $N_t - N_s \sim \mathrm{Poisson}(\lambda(t-s))$), the
  interarrival times $T_k = S_{k+1} - S_k$ of the arrival times $S_k = \inf\{t : N_t \ge k\}$
  are independent and each has the $\mathrm{Exp}(\lambda)$ law. The law of $(S_1, \dots, S_n)$ is
  identified with that of the partial sums of $n$ i.i.d. $\mathrm{Exp}(\lambda)$ variables on
  boxes of separated windows, without the strong Markov property or joint densities. -/)]
  MathFinLib.IsPoissonProcess.interarrival_iid

attribute [blueprint "thm:poisson-process-from-waiting-times"
  (title := "Independent exponential waiting times give a Poisson process")
  (uses := ["def:poisson-process", "thm:poisson-interarrival-iid"])
  (statement := /-- Let $\lambda > 0$. A process $N$ counts the arrivals of some independent waiting
  times $T_0, T_1, \dots$ with the $\mathrm{Exp}(\lambda)$ law, that is, almost surely, for all $t$
  and $n$, $n \le N_t$ exactly when $T_0 + \dots + T_{n-1} \le t$, if and only if it is almost surely
  equal, for all times at once, to a Poisson process of rate $\lambda$. All independent
  $\mathrm{Exp}(\lambda)$ waiting times have such a count (`isArrivalCount_arrivalCount`). The sum of
  two independent Poisson processes is a Poisson process and the rates add
  (`IsPoissonProcess.add`), and i.i.d. marks which are independent of the path split a Poisson
  process into two independent ones (`IsPoissonProcess.thinned_streams`). -/)]
  MathFinLib.exists_isArrivalCount_iff

attribute [blueprint "def:arrival-count"
  (title := "Counting process of waiting times")
  (statement := /-- $N$ counts the arrivals of the waiting times $\xi_i$ when, almost surely, $N_t
  \ge n$ exactly if the $n$-th arrival time is at most $t$, for all $t$ and $n$. No law of the
  waiting times is assumed. -/)]
  MathFinLib.IsArrivalCount

-- ===== probability/gaussian: Gaussian analysis =====

attribute [blueprint "thm:feynman-kac-heat-eq"
  (title := "Feynman–Kac formula for the heat equation")
  (statement := /-- For $t > 0$ and the Gaussian heat kernel $K$, the Feynman–Kac function
  $u(t,x) = \int h(z)\,K(t,z-x)\,dz$ satisfies the heat equation $\partial_t u =
  \tfrac12\partial_{xx}u$: the integral $\int h\,K\,((z-x)^2-t)/(2t^2)$ equals half the
  integral $\int h\,K\,((z-x)^2-t)/t^2$, and for $h$ continuous with $|h(z)| \le e^z$ these
  are $\partial_t u$ and $\tfrac12\partial_{xx}u$ (`hasDerivAt_feynmanU_t`,
  `hasDerivAt_feynmanU_xx`), obtained by differentiating the kernel so that the call's kink is
  never differentiated. The expectation form $E[f(B_t)] = f(0) + \tfrac12\int_0^t
  E[f''(B_s)]\,ds$ for $f$ with $f, f', f''$ bounded and $f''$ continuous is
  `expectation_ito`. Only the heat-equation case: variable coefficients, with a constant discount
  rate and the terminal-value form, are `thm:feynman-kac-variable-coefficient`. -/)]
  MathFinLib.FeynmanKacHeatEquation.feynmanU_heat_equation

attribute [blueprint "thm:gyongy-mimicking"
  (title := "Gyöngy mimicking, given uniqueness of the forward flow")
  (statement := /-- Let $dX = \beta\,dt + \sum_j \delta_j\,dB^j$ on $[0,T]$, for finitely many
  Brownian motions with continuous paths on any filtration, with $X$, $\beta$ and the $\delta_j$
  path-continuous, the coefficients bounded and $X_0$ integrable. Let $\hat a(t,x) = E[\beta_t \mid X_t = x]$ and $\hat b^2(t,x) =
  E[\sum_j \delta_j(t)^2 \mid X_t = x]$ be Borel versions of the Markovian coefficients. Let $Y$,
  on any probability space, start from the law of $X_0$, with laws that solve the weak forward
  equation of $dY = \hat a\,dt + \hat b\,dW$. If that equation has at most one flow of probability
  measures from a given initial law, then $Y_t$ has the law of $X_t$ for $0 < t \le T$. The
  uniqueness is a hypothesis, the existence of $Y$ is not proved, and no nondegeneracy of the
  $\delta_j$ is assumed. -/)]
  MathFinLib.GyongyMimicry.gyongy_mimicry_of_flowUnique

attribute [blueprint "def:standard-normal-cdf"
  (title := "Standard normal distribution function Φ")
  (statement := /-- $\Phi(x) = P(Z \le x)$ for $Z \sim N(0,1)$: the function the closed-form
  prices, Greeks and Gaussian risk figures of the library are written in. -/)]
  MathFinLib.Phi

attribute [blueprint "def:real-erf"
  (title := "The error function erf, erfc and erfinv")
  (statement := /-- $\operatorname{erf}(x) = 2\Phi(\sqrt2 x) - 1$, defined through the library's
  normal distribution function, with $\operatorname{erfc} = 1 - \operatorname{erf}$ and
  $\operatorname{erfinv}$ the inverse of $\operatorname{erf}$ on $(-1,1)$: odd, strictly
  increasing, with limits $\pm1$ and derivative $\tfrac{2}{\sqrt\pi}e^{-x^2}$, so that
  $\operatorname{erf}(x) = \tfrac{2}{\sqrt\pi}\int_0^x e^{-t^2}\,dt$. -/)]
  MathFinLib.erf

attribute [blueprint "thm:gaussian-quantile"
  (title := "Gaussian quantile function")
  (statement := /-- For $p \in (0,1)$ the $p$-quantile of $N(m, v)$ is $m +
  \sqrt{v}\,\Phi^{-1}(p)$, where $\Phi^{-1}$ is the inverse of $\Phi$ on $(0,1)$
  (`Phi_PhiInv`). -/)]
  MathFinLib.quantile_gaussianReal

attribute [blueprint "def:heat-solution"
  (title := "The heat-kernel solution")
  (statement := /-- $u(t,x) = \int g(z)\,K(t,z-x)\,dz$ for the Gaussian heat kernel $K$ and an
  initial function $g$: the mean of $g$ at a Brownian motion started at $x$ and run for the time
  $t$. -/)]
  MathFinLib.FeynmanKacHeatEquation.feynmanU

attribute [blueprint "def:weak-forward-flow"
  (title := "Weak solution of the forward equation")
  (statement := /-- A family $(\rho_s)$ of probability measures solves the forward equation on
  $[0,T]$ with coefficients $a, b$ in the weak sense when $\int g\,d\rho_s = \int g\,d\rho_0 +
  \int_0^s \bigl(\int g'\,a_u\,d\rho_u + \tfrac12\int g''\,b_u\,d\rho_u\bigr)du$ for $0 < s \le T$
  and every test function $g$ with bounded first three derivatives; the integral in time is required
  to exist. -/)]
  MathFinLib.IsWeakForwardFlow

attribute [blueprint "def:bivariate-normal"
  (title := "The standard bivariate normal law")
  (statement := /-- The law of $(rY + \sqrt{1-r^2}\,X,\,Y)$ for independent standard normal $X, Y$.
  For $r^2 \le 1$ both margins are standard normal and the correlation is $r$. -/)]
  MathFinLib.bivariateNormalLaw

-- ===== probability/laws: Laws =====

attribute [blueprint "thm:lindeberg-clt"
  (title := "Lindeberg's central limit theorem")
  (statement := /-- For each $n$ let $X_{n,k}$ be finitely many independent square-integrable real
  variables, on a probability space which may change with $n$. If the sums of the means of the
  rows converge to $m$, the sums of the variances to $v \ge 0$, and for each $\varepsilon > 0$ the
  sum $\sum_k E[(X_{n,k} - EX_{n,k})^2;\ |X_{n,k} - EX_{n,k}| > \varepsilon]$ converges to $0$,
  then the row sums converge in law to $N(m, v)$. The characteristic functions of the row and of
  normal variables with the same variances are compared factor by factor. Mathlib's central limit
  theorem is for one sequence of variables with the same law. -/)]
  MathFinLib.tendstoInDistribution_sum_of_lindeberg

attribute [blueprint "def:noncentral-chi-squared"
  (title := "The noncentral chi-squared law")
  (statement := /-- For $\delta > 0$ degrees of freedom and noncentrality $\lambda \ge 0$, let
  $\chi'^2_\delta(\lambda)$ be the $\mathrm{Poisson}(\lambda/2)$ mixture over $n$ of the gamma laws
  of shape $\delta/2 + n$ and rate $1/2$ (`noncentralChiSquaredMeasure`). Its Laplace transform at
  $s > -1/2$ is $(1 + 2s)^{-\delta/2} e^{-\lambda s/(1 + 2s)}$. A sum of squares of $k \ge 1$
  independent $N(m_i, 1)$ variables has the law $\chi'^2_k(\sum_i m_i^2)$
  (`hasLaw_sum_sq_noncentralChiSquaredMeasure`). -/)]
  MathFinLib.integral_exp_neg_mul_noncentralChiSquaredMeasure

attribute [blueprint "def:quantile"
  (title := "Quantile function")
  (statement := /-- The quantile function of a law $\mu$ on $\mathbb{R}$, $q_\mu(p) = \inf\{x
  \mid p \le F_\mu(x)\}$, the generalized inverse of its CDF. Its values are meaningful for $p
  \in (0,1)$. -/)]
  MathFinLib.quantile

attribute [blueprint "thm:quantile-transform"
  (title := "Quantile transform and probability integral transform")
  (statement := /-- For a probability measure $\mu$ on $\mathbb{R}$ the quantile function
  pushes the uniform law on $(0,1)$ to $\mu$. Conversely, if $X$ has law $\mu$ with continuous
  distribution function $F$, then $F(X)$ is uniform on $(0,1)$ (`hasLaw_cdf`). -/)]
  MathFinLib.hasLaw_quantile

attribute [blueprint "def:exp-moment-index"
  (title := "The two exponential-moment indices of a law in a scale")
  (statement := /-- For a law $\rho$ on the reals and a scale $w$, the exponential-moment index
  is $\tilde p_w = \sup\{p \ge 0 :
  e^{p\,w} \text{ is } \rho\text{-integrable}\}$ in $[0,\infty]$ (`expMomentIndex`), the right
  end of the set of integrable exponents of $w$, and the tail index is $\hat p_w = \sup\{p \ge 0 :
  \int\!\int_0^x e^{p\,w(y)}\,dy\,d\rho(x) < \infty\}$ (`tailExpMomentIndex`), the rate at which
  the call prices of $\rho$ decay in the scale $w$ (`integral_call_le_mul_exp`,
  `frequently_exp_le_integral_call`). -/)]
  MathFinLib.expMomentIndex

attribute [blueprint "thm:exp-moment-agree"
  (title := "When the two exponential-moment indices agree")
  (statement := /-- For a scale that is nondecreasing on $(0,\infty)$ with
  $w(x)/\log x \to \infty$, the exponential-moment index is at most the tail index
  (`expMomentIndex_le_tailExpMomentIndex`), and for such a scale that is nonnegative on
  $(0,\infty)$ the two agree for every probability law on the nonnegative reals with all
  moments finite and unbounded support exactly when $w$ has no sharp rises, Gulisashvili's
  condition (`forall_tailExpMomentIndex_eq_expMomentIndex_iff`). -/)]
  MathFinLib.forall_tailExpMomentIndex_eq_expMomentIndex_iff

attribute [blueprint "thm:strassen-martingale-kernel"
  (title := "Strassen's theorem: convex order is a martingale kernel")
  (uses := ["def:convex-order"])
  (statement := /-- Let $\mu$ and $\nu$ be laws with a first moment on a finite-dimensional
  space. Then $\mu \le_{cx} \nu$ if and only if some Markov kernel $\kappa$ has
  $\mu\kappa = \nu$ and $\int y\,\kappa(x, dy) = x$ for $\mu$-almost every $x$. A kernel gives
  the order by Jensen's inequality. On the line the condition is that the means agree and the call
  prices are ordered at every strike (`exists_martingaleKernel_iff_callTransform_le`). For the other
  direction the proof extends the functional
  $f(x) + g(y) + h(x)(y - x) \mapsto \int f\,d\mu + \int g\,d\nu$ to a positive functional by
  M. Riesz's theorem and represents it by a measure. -/)]
  MathFinLib.convexOrder_iff_exists_martingaleKernel

attribute [blueprint "thm:weak-transport-duality"
  (title := "Existence and duality for weak optimal transport")
  (uses := ["thm:robust-dynamic-programming-step"])
  (statement := /-- Let $X$ be a measurable space, $Y$ a Polish space, $w \ge 1$ a continuous
  weight on $Y$ and $\mathcal P_w(Y)$ the laws with finite mean of $w$, with weak convergence and
  convergence of this mean; $w = 1 + d(y_0, \cdot)^t$ gives the laws with a finite $t$-th moment.
  Let $C : X \times \mathcal P_w(Y) \to (-\infty, \infty]$ be measurable, bounded below, and lower
  semicontinuous and convex in the law. For $\mu$ on $X$ and $\nu \in \mathcal P_w(Y)$ a coupling
  $\pi(dx, dy) = \mu(dx)\,\pi_x(dy)$ attains the least value of $\int C(x, \pi_x)\,\mu(dx)$. This
  value is the supremum of $\int R_\psi\,d\mu - \int \psi\,d\nu$ over the continuous $\psi$ that are
  bounded below and at most $a\,w$ for some $a$, where $R_\psi(x)$ is the infimum of
  $\int \psi\,dp + C(x, p)$ over $p \in \mathcal P_w(Y)$. If $X$ is Polish and $C \ge 0$ is lower
  semicontinuous in both variables, the least value is lower semicontinuous in $(\mu, \nu)$
  (`lowerSemicontinuous_uncurry_weakTransportCost`). For a cost $c(x, y)$ this is Kantorovich's
  duality (`isLeast_lintegral_coupling`). -/)]
  MathFinLib.isLeast_erealIntegral_isTransportPlan

attribute [blueprint "thm:weak-transport-monotonicity"
  (title := "Optimal plans of weak transport are monotone, and the converse")
  (uses := ["thm:weak-transport-duality"])
  (statement := /-- In the setting of the duality for weak optimal transport with $C \ge 0$, call a
  plan $x \mapsto \pi_x$ monotone if there is a measurable set $\Gamma$ with $\mu(\Gamma) = 1$ such
  that $\sum_i C(x_i, \pi_{x_i}) \le \sum_i C(x_i, m_i)$ for all finitely many
  $x_1, \dots, x_N \in \Gamma$ and laws $m_i$ with $\sum_i m_i = \sum_i \pi_{x_i}$. An optimal plan
  of finite cost is monotone. Conversely, let $w = 1 + d(y_0, \cdot)$ and let $C$ be measurable with
  $C(x, p) \le C(x, q) + L\,W_1(p, q)$. Then a monotone plan is optimal
  (`lintegral_eq_of_isCostMonotone`); if $C$ is also convex in the law and the least cost is finite,
  the two are equivalent (`isCostMonotone_iff_lintegral_eq`). -/)]
  MathFinLib.isCostMonotone_of_lintegral_eq

attribute [blueprint "thm:brenier-strassen"
  (title := "The Brenier–Strassen theorem")
  (uses := ["thm:weak-transport-monotonicity", "thm:strassen-martingale-kernel"])
  (statement := /-- Let $\mu$ have a second moment and $\nu$ a first moment on a finite-dimensional
  inner product space. Among the laws with a first moment below $\nu$ in convex order exactly one is
  closest to $\mu$ in the Wasserstein distance $W_2$. It is the image of $\mu$ under a map $\nabla\varphi$ with
  $\varphi$ convex and $\nabla\varphi$ nonexpansive. The squared distance is the least value of
  $\int |x - \int y\,\pi_x(dy)|^2\,\mu(dx)$ over the couplings $\pi$ of $\mu$ and $\nu$, and a
  coupling attains it if and only if $\int y\,\pi_x(dy) = \nabla\varphi(x)$ for $\mu$-almost every
  $x$. -/)]
  MathFinLib.exists_gradient_map_convexOrder

attribute [blueprint "def:call-transform"
  (title := "Call prices of a law")
  (statement := /-- The function $K \mapsto \int (x-K)^+\,d\rho(x)$ of a law $\rho$ on the reals:
  the undiscounted prices of the calls on a variable with law $\rho$, and the stop-loss transform of
  a loss. It is meant for a law with a first moment. -/)]
  MathFinLib.callTransform

attribute [blueprint "thm:martingale-transport-duality"
  (title := "Duality of martingale optimal transport")
  (uses := ["thm:strassen-martingale-kernel", "def:convex-order"])
  (statement := /-- Let $\mu_0, \dots, \mu_n$ be laws on $\mathbb{R}$ with first moments,
  increasing in convex order, and let $\Phi : \mathbb{R}^{n+1} \to [-\infty, \infty]$ be lower
  semicontinuous with $\Phi(s) \ge -C(1 + \|s\|)$. The infimum of $E_Q \Phi$ over the laws $Q$
  with marginals $\mu_i$ under which the coordinates are a martingale in their own filtration is
  attained. It equals the supremum of $\sum_i \int u_i\,d\mu_i$ over functions $u_i$ that are
  affine plus finitely many call payoffs for which there are bounded continuous
  $\Delta_j(s_0, \dots, s_j)$ with
  $\sum_i u_i(s_i) + \sum_j \Delta_j(s_0, \dots, s_j)(s_{j+1} - s_j) \le \Phi(s)$ everywhere.
  For an upper semicontinuous $\Phi$ with $\Phi(s) \le C(1 + \|s\|)$ the supremum of $E_Q \Phi$
  is attained and equals the infimum over the superhedges
  (`MartingaleTransport.isGreatest_erealIntegral_callPortfolios`). The same holds for prices in a
  finite-dimensional space with continuous $u_i$ of linear growth
  (`MartingaleTransport.isLeast_erealIntegral_martingaleLaws`). -/)]
  MathFinLib.MartingaleTransport.isLeast_erealIntegral_callPortfolios

attribute [blueprint "thm:adapted-wasserstein-hedging"
  (title := "The adapted Wasserstein distance and the stability of hedging")
  (uses := ["thm:weak-transport-duality"])
  (statement := /-- Let $P$, $Q$ be laws of paths $(x_1, \dots, x_N)$ in a Polish metric space. A
  coupling of $x \sim P$ and $y \sim Q$ is bicausal if for every $i$ the path $(y_1, \dots, y_i)$ is
  independent of $x$ given $(x_1, \dots, x_i)$, and the same with $x$ and $y$ exchanged. Let
  $AW(P, Q)$ be the infimum of $E \sum_i d(x_i, y_i)$ over the bicausal couplings. It is a metric on
  the laws with first moments (`adaptedMetricSpace`) and at least the Wasserstein distance for the
  same cost (`transportCost_le_adaptedDist`), and convergence in it implies weak convergence with
  convergence of the first moments (`tendsto_of_tendsto_adaptedDist`,
  `tendsto_lintegral_edist_of_tendsto_adaptedDist`). For prices in a finite-dimensional space let
  $|C(x) - C(y)| \le L \sum_i \|x_i - y_i\|$, let $m$ be real, and let $e(P)$ be the infimum of
  $E_P (C - m - \sum_{i<N} H_i(x_1, \dots, x_i)(x_{i+1} - x_i))^+$ over Borel holdings with
  $\|H_i\| \le k$. If $P$ and $Q$ have first moments, then $|e(P) - e(Q)| \le (L + 2k)\,AW(P, Q)$. -/)]
  MathFinLib.abs_hedgingError_sub_le

attribute [blueprint "thm:bass-martingale"
  (title := "The Bass martingale: the greatest mean exposure between two given marginals")
  (uses := ["def:filtered-brownian-motion", "thm:ito-integral-martingale",
    "thm:weak-transport-duality", "def:convex-order"])
  (statement := /-- Let $\mu$, $\nu$ be laws on $\mathbb{R}$ with second moments, $\mu$ below $\nu$ in
  convex order, and $I$ an interval with $\mu(I) = 1$ and
  $\int |x - z|\,\mu(dx) < \int |x - z|\,\nu(dx)$ for all $z \in I$. There are a nondecreasing $f$ and a
  Borel function $a$ with the following properties. On every filtered space with a Brownian motion
  $W$ and an initial value $M_0 \sim \mu$ known at time $0$, let $B_t = a(M_0) + W_t$. Then
  $M_t = E[f(B_1) \mid \mathcal{F}_t]$, $t \in [0, 1]$, is a martingale from $M_0$ to $\nu$, it is
  $M_0 + \int_0^t \sigma\,dW$ for a predictable square-integrable $\sigma$, and
  $M_t = \int f(B_t + \sqrt{1 - t}\,z)\,\gamma(dz)$ with the standard normal law $\gamma$. No martingale
  $M_0' + \int_0^t \sigma'\,dW'$ from $\mu$ to $\nu$, on any filtered space with a Brownian motion, has
  a greater $E \int_0^1 \sigma'_t\,dt$. The value is the same exactly when
  $M_1' = f(a(M_0') + W_1')$, and then $M'$ has the finite-dimensional laws of $M$. -/)]
  MathFinLib.bass_martingale

attribute [blueprint "thm:adapted-wasserstein-semimartingale"
  (title := "The adapted Wasserstein distance between continuous semimartingales")
  (uses := ["thm:adapted-wasserstein-hedging", "thm:burkholder-davis-gundy",
    "thm:semimartingale-integral"])
  (statement := /-- A law $P$ on $C([0, T])$ is a semimartingale law if, for its usual filtration, the
  coordinate process is $x_0 + M + A$ with $M$ a continuous local martingale and $A$ continuous of
  finite variation, both null at $0$, and $E(|x_0| + [M]_T^{1/2} + \mathrm{Var}_T A) < \infty$. Let
  $\mathcal{F}_{t+}$ be the right-continuous filtration of the path. A coupling of $x \sim P$ and
  $y \sim Q$ is bicausal if for every $t$ the events of $\mathcal{F}_{t+}$ for $y$ are independent of
  $x$ given $\mathcal{F}_{t+}$ for $x$, and the same with $x$ and $y$ exchanged. Let
  $AW(P, Q)$ be the infimum over the bicausal couplings of
  $E(|x_0 - y_0| + [M^x - M^y]_T^{1/2} + \mathrm{Var}_T(A^x - A^y))$. It is a metric on the
  semimartingale laws (`semimartingaleMetricSpace`). Let $C$ be $L$-Lipschitz for the maximum norm,
  $m$ real, and $e(P)$ the infimum of $E_P (C - m - \int_0^T H\,dx)^+$ over the predictable $H$ with
  $|H| \le k$. Then $|e(P) - e(Q)| \le 16\,(L + k)\,AW(P, Q)$ for semimartingale laws $P$, $Q$.
  Here $16$ is the library's constant $c$ in $E \sup |N| \le c\,E [N]_T^{1/2}$ for continuous local
  martingales $N$ from $0$ (`bdgConst 1`). -/)]
  MathFinLib.abs_pathHedgingError_sub_le

attribute [blueprint "thm:martingale-transport-stability"
  (title := "Stability of martingale optimal transport on the line")
  (uses := ["thm:martingale-transport-duality", "def:convex-order"])
  (statement := /-- Let $\mu_k$, $\nu_k$ be laws on $\mathbb{R}$ with first moments, $\mu_k$ below
  $\nu_k$ in convex order, that converge weakly to laws $\mu$, $\nu$ with first moments, and let
  their first absolute moments converge too. Let $c$ be continuous with
  $|c(x, y)| \le K(1 + |x| + |y|)$. Then the least expectation of $c$ over the martingale couplings
  of $\mu_k$ and $\nu_k$ converges to the least expectation over those of $\mu$ and $\nu$. Every
  limit of a subsequence of optimal couplings of $\mu_k$ and $\nu_k$ is an optimal coupling of
  $\mu$ and $\nu$ (`integral_eq_martingaleTransportCost_of_tendsto`). -/)]
  MathFinLib.tendsto_martingaleTransportCost

attribute [blueprint "def:random-sign"
  (title := "The law of a fair sign")
  (statement := /-- The values $+1$ and $-1$, each with probability $1/2$ (the Rademacher law). -/)]
  MathFinLib.rademacher

attribute [blueprint "def:student-t"
  (title := "The Student-t law")
  (statement := /-- The law on the reals whose density is proportional to $(1 +
  x^2/\nu)^{-(\nu+1)/2}$, for $\nu > 0$ degrees of freedom. -/)]
  ProbabilityTheory.studentT

attribute [blueprint "def:gev"
  (title := "The generalized extreme value distribution")
  (statement := /-- $H_\xi(x) = \exp(-(1+\xi x)^{-1/\xi})$ where $1 + \xi x > 0$, equal to $0$ below
  the support for $\xi > 0$ and to $1$ above it for $\xi < 0$; for $\xi = 0$ it is the Gumbel
  distribution function $\exp(-e^{-x})$. -/)]
  MathFinLib.gevCDF

attribute [blueprint "def:generalized-pareto"
  (title := "The generalized Pareto tail")
  (statement := /-- $\bar G_{\xi,\beta}(x) = (1 + \xi x/\beta)^{-1/\xi}$ for $x \ge 0$ on the
  support, $e^{-x/\beta}$ for $\xi = 0$, $1$ for $x \le 0$ and $0$ beyond the right endpoint
  $-\beta/\xi$ when $\xi < 0$: the law of the excess of a loss over a high threshold. -/)]
  MathFinLib.gpdTail

attribute [blueprint "thm:gpd-domain-of-attraction"
  (title := "Maxima of generalized Pareto losses")
  (statement := /-- For $\beta > 0$ the generalized Pareto distribution of shape $\xi$ lies in the
  maximum domain of attraction of $H_\xi$: for some $c_n > 0$ and $d_n$, $G_{\xi,\beta}(c_nx +
  d_n)^n \to H_\xi(x)$ for every $x$. -/)]
  MathFinLib.gpdCDF_inMDA

attribute [blueprint "thm:gpd-mean-excess"
  (title := "The mean excess of a generalized Pareto loss is linear")
  (statement := /-- For $\beta > 0$, $\xi < 1$ and a threshold $u \ge 0$ inside the support, a loss
  $X$ of law $GPD(\xi,\beta)$ has $E[X - u \mid X > u] = (\beta + \xi u)/(1-\xi)$. -/)]
  MathFinLib.integral_sub_cond_gpdMeasure

-- ===== probability/dependence: Dependence =====

attribute [blueprint "thm:first-to-default-spread"
  (title := "First to default: the hazard curves of independent names add")
  (uses := ["def:hazard-survival"])
  (statement := /-- If the names of a basket default independently and name $i$ survives $t$ with
  probability $e^{-\int_0^th_i}$, for hazard curves $h_i$ integrable on $[0,t]$, then the first
  default survives $t$ with probability $e^{-\int_0^t\sum_ih_i}$. At constant hazards the spread
  $-\log P(\min_i\tau_i>t)/t$ of the first default is the sum of the hazards
  (`firstToDefault_spread_eq_sum_hazards`). -/)]
  MathFinLib.firstToDefault_survivalFromIntensity

attribute [blueprint "thm:marshall-olkin"
  (title := "Marshall–Olkin first-to-default")
  (statement := /-- With independent exponential clocks $T_0, T_1, T_2$ of positive rates and
  default times $\min(T_0,T_2)$, $\min(T_1,T_2)$ (a common shock $T_2$), the first default
  survives past $t \ge 0$ with probability $e^{-(\lambda_0+\lambda_1+\lambda_2)t}$: its
  survival function is the credit survival curve of the constant hazard
  $\lambda_0+\lambda_1+\lambda_2$. Both names survive with probability $P(\tau_1>s,\tau_2>t)=
  e^{-\lambda_0s-\lambda_1t-\lambda_2\max(s,t)}$ (`marshallOlkin_survival`). The default-indicator
  covariance is `covariance_indicator_marshallOlkin`; it is not normalised to a correlation. -/)]
  MathFinLib.marshallOlkin_firstToDefault_survivalFunction

attribute [blueprint "def:gaussian-factor-copula"
  (title := "One-factor Gaussian copula")
  (statement := /-- The copula on $n$ names of the latent vector $X_i = \rho Z_0 +
  \sqrt{1-\rho^2}\,Z_i$ with independent standard normals; it is a copula for $\rho \in
  [-1,1]$ (`isCopula_gaussianFactorCopula`, the tagged declaration). -/)]
  MathFinLib.isCopula_gaussianFactorCopula

attribute [blueprint "def:copula"
  (title := "Copula")
  (statement := /-- A copula on $\mathbb{R}^\iota$ is a probability measure every coordinate
  of which is uniformly distributed on $(0,1)$ (the measure-first definition); its
  distribution function $u \mapsto C(u)$ is a copula in the sense of McNeil–Frey–Embrechts,
  Definition 7.1. -/)]
  MathFinLib.IsCopula

attribute [blueprint "thm:frechet-hoeffding"
  (title := "Fréchet–Hoeffding bounds")
  (statement := /-- For a copula $C$ on $\mathbb{R}^\iota$, $C(u) \le u_i$ for every
  coordinate $i$ and every $u \in [0,1]^\iota$, so $C \le \min_i u_i$; and $C(u) \ge \sum_i
  u_i - (d-1)$ (`sum_sub_le_measureReal_Iic`). For $d \ge 3$ the lower bound is not itself a
  copula (`not_exists_isCopula_frechetLower`). -/)]
  MathFinLib.IsCopula.measureReal_Iic_le

attribute [blueprint "thm:sklar"
  (title := "Sklar's theorem")
  (statement := /-- Let $X$ be a random vector on a probability space with continuous marginal
  distribution functions $F_i$. Then $P(X \le x) = C(F_1(x_1), \dots, F_d(x_d))$ for the
  copula $C$ of $X$, the joint law of the probability-integral transforms $F_i(X_i)$
  (`copulaOf`, a copula by `isCopula_copulaOf`). Conversely, for any copula $C$ and any
  margins $\mu_i$, the quantile transform $(q_{\mu_i}(V_i))_i$ of $V \sim C$ has joint
  distribution function $C(F_{\mu_i}(x_i))$ (`measureReal_quantile_le_eq`). Continuous margins
  for the first statement; arbitrary margins are `thm:sklar-general`. -/)]
  MathFinLib.measureReal_le_eq_copulaOf

attribute [blueprint "thm:sklar-general"
  (title := "Sklar's theorem for arbitrary margins")
  (statement := /-- For every random vector $X$ on a probability space there is a copula $C$ with
  $P(X \le x) = C(F_1(x_1), \dots, F_d(x_d))$ for all $x$, the margins $F_i$ being arbitrary,
  atoms included. The copula is the law of the distributional transforms
  $U_i = (1 - V_i)F_i(X_i-) + V_i F_i(X_i)$ with independent uniforms $V_i$ filling the jumps,
  which are uniform (`hasLaw_distributionalTransform`); $X_i = q_i(U_i)$ almost surely. Only
  existence: the copula is not unique when a margin has atoms, and uniqueness is not proved
  there. -/)]
  MathFinLib.exists_isCopula_measureReal_le_eq

attribute [blueprint "thm:hoeffding-covariance"
  (title := "Hoeffding's covariance identity")
  (statement := /-- For square-integrable $X, Y$, $\mathrm{Cov}(X,Y) = \iint \bigl(P(X \le x,
  Y \le y) - P(X \le x)P(Y \le y)\bigr)\,dx\,dy$. -/)]
  MathFinLib.covariance_eq_integral_cdf

attribute [blueprint "thm:hoeffding-covariance-copula"
  (title := "The covariance as an integral of the copula")
  (statement := /-- For square-integrable $X, Y$ with continuous distribution functions
  $F_X, F_Y$, the joint law $C$ of $(F_X(X), F_Y(Y))$ is a copula (Sklar) and
  $\mathrm{Cov}(X,Y) = \iint \bigl(C(F_X(x), F_Y(y)) - F_X(x)F_Y(y)\bigr)\,dx\,dy$, with $C(u, v)$
  its distribution function. -/)]
  MathFinLib.covariance_eq_integral_copulaOf

attribute [blueprint "def:copula-of-vector"
  (title := "The copula of a random vector")
  (statement := /-- The joint law of $(F_1(X_1), \dots, F_d(X_d))$, where $F_i$ is the distribution
  function of $X_i$. When the margins are continuous it is the copula of Sklar's theorem. -/)]
  MathFinLib.copulaOf

attribute [blueprint "def:clayton-copula"
  (title := "The Clayton copula function")
  (statement := /-- $C_\theta(u,v) = (u^{-\theta} + v^{-\theta} - 1)^{-1/\theta}$, read on $(0,1]^2$
  for $\theta > 0$. -/)]
  MathFinLib.claytonCopulaFun

attribute [blueprint "def:tail-dependence"
  (title := "Tail dependence")
  (statement := /-- Two names $i,j$ of a copula have lower tail dependence $\ell$ if
  $P(U_i\le q,U_j\le q)/q\to\ell$ as $q\to0^+$, and upper tail dependence $\ell$ if
  $P(U_i>q,U_j>q)/(1-q)\to\ell$ as $q\to1^-$ (`HasUpperTailDependence`): the chance that one name is
  extreme when the other is. For the Clayton copula the lower one is $2^{-1/\theta}$
  (`hasLowerTailDependence_claytonCopula`). -/)]
  MathFinLib.HasLowerTailDependence

attribute [blueprint "thm:gaussian-tail-independence"
  (title := "The Gaussian copula has no tail dependence")
  (uses := ["def:tail-dependence", "def:gaussian-factor-copula"])
  (statement := /-- For a loading $\rho$ with $\rho^2<1$ two different names of the one-factor Gaussian
  copula have tail dependence $0$, in the upper tail and in the lower one
  (`tendsto_gaussianFactorCopula_lowerTail`): joint extremes are rare, for every such loading. -/)]
  MathFinLib.tendsto_gaussianFactorCopula_upperTail

attribute [blueprint "thm:student-t-tail-dependence"
  (title := "The Student-t copula has tail dependence")
  (uses := ["def:tail-dependence", "def:student-t"])
  (statement := /-- For $\rho^2<1$ and $\nu>0$ the two names of the Student-t copula have in both tails
  the tail dependence $2t_{\nu+1}\bigl(-\sqrt{(\nu+1)(1-\rho)/(1+\rho)}\bigr)$, with $t_{\nu+1}$ the
  distribution function of the Student-t law. It is positive (`studentTTailDependence_pos`). -/)]
  MathFinLib.tendsto_studentTCopula_upperTail

attribute [blueprint "thm:clayton-is-copula"
  (title := "The Clayton function is a copula")
  (statement := /-- For $\theta > 0$ there is a copula whose distribution function on $(0,1]^2$ is
  $C_\theta$. It is the law of a pair built from two independent uniforms by inverting the
  conditional distribution function of the second coordinate (`claytonCopula`). -/)]
  MathFinLib.exists_isCopula_claytonCopulaFun

attribute [blueprint "thm:uncorrelated-not-independent"
  (title := "Uncorrelated normal variables may be dependent")
  (statement := /-- There are two standard normal variables with zero covariance which are not
  independent, are not jointly Gaussian, and whose sum is not Gaussian: a normal $Z$ and $VZ$ for an
  independent fair sign $V$. -/)]
  MathFinLib.exists_gaussian_uncorrelated_not_indepFun

-- ===== probability/analysis: Analysis and convexity =====

attribute [blueprint "def:constant-rate-factor"
  (title := "Constant-rate factor")
  (statement := /-- $e^{-r(T-t)}$, the factor of a flat rate $r$ over $[t, T]$: the discount
  factor of a flat short rate and the survival probability of a flat hazard rate. The
  zero-coupon bond formula and the flat-hazard survival probability are defined as it, and the
  survival curve of an intensity is it when the intensity is constant. -/)]
  MathFinLib.constantRateFactor

attribute [blueprint "thm:cone-separation"
  (title := "Separation theorem for closed convex cones")
  (statement := /-- In $\mathbb{R}^\iota$ with $\iota$ finite, if $C$ is a closed convex cone
  and $x_0 \notin C$, there is $p$ with $\langle p, v\rangle \le 0$ for all $v \in C$ and
  $\langle p, x_0\rangle > 0$. The engine of the finite-state representation of coherent risk
  measures. Finite dimension only. -/)]
  MathFinLib.exists_separating_of_not_mem_cone

attribute [blueprint "thm:stiemke"
  (title := "Stiemke's lemma")
  (statement := /-- In $\mathbb{R}^\iota$ with $\iota$ finite, a subspace $V$ containing no
  probability vector has a strictly positive $q$ with $\langle q, v\rangle = 0$ for every
  $v \in V$. Derived from the separation of a closed convex cone from the simplex. The
  engine of the finite-space fundamental theorem: applied to the gains subspace it yields
  the equivalent martingale measure. -/)]
  MathFinLib.exists_pos_dual_of_disjoint_stdSimplex

attribute [blueprint "thm:alexandrov"
  (title := "Alexandrov's theorem")
  (statement := /-- A convex function $f$ on an open convex set of a finite-dimensional real inner
  product space has at almost every point $x$ of the set, for Lebesgue measure, the expansion
  $f(x+h) = f(x) + \langle p, h\rangle + \tfrac12\langle Ah, h\rangle + o(\|h\|^2)$ with a positive
  semidefinite symmetric operator $A$. At these points every choice of subgradients is
  differentiable with the derivative $A$. The proof applies Rademacher's theorem to the proximal
  map. The second-order step of the theory of viscosity solutions rests on it. -/)]
  ConvexOn.ae_exists_hasFDerivAt_subgradient

attribute [blueprint "thm:ishii-lemma"
  (title := "Ishii's lemma")
  (uses := ["thm:alexandrov"])
  (statement := /-- Let $u$ be upper semicontinuous on $O$ and $v$ lower semicontinuous on $O'$,
  both sets locally closed in a finite-dimensional real inner product space, and let $\alpha>0$. If
  $u(x)-v(y)-\tfrac\alpha2\|x-y\|^2$ has a local maximum at $(\hat x,\hat y)$ relative to $O\times
  O'$, there are symmetric operators $X\le Y$ such that $(\alpha(\hat x-\hat y),X)$ is in the closed
  second-order superjet of $u$ at $\hat x$, $(\alpha(\hat x-\hat y),Y)$ is in the closed subjet of
  $v$ at $\hat y$, and $-3\alpha(\|h\|^2+\|k\|^2)\le\langle Xh,h\rangle-\langle
  Yk,k\rangle\le3\alpha\|h-k\|^2$ for all $h$, $k$. It replaces the second derivative test for
  functions without derivatives. It is a case of the theorem on sums of Crandall and Ishii, for
  finitely many functions and a $C^2$ test function
  (`exists_mem_closedSuperjet_of_isLocalMaxOn_sum`). -/)]
  MathFinLib.exists_mem_closedSuperjet_closedSubjet_of_isLocalMaxOn

attribute [blueprint "def:viscosity-solution"
  (title := "Viscosity solutions of second-order equations")
  (statement := /-- Let $F(x,r,p,X)$ be a real function of a point, a value, a vector and an
  operator of a real Hilbert space, and let $O$ be a set. An upper semicontinuous function $u$ on
  $O$ is a viscosity subsolution of $F(x,u,Du,D^2u)=0$ in $O$ if
  $F(x,u(x),D\varphi(x),D^2\varphi(x))\le0$ whenever $\varphi$ is $C^2$ and $u-\varphi$ has a local
  maximum at $x\in O$ relative to $O$. A lower semicontinuous $v$ is a supersolution if the opposite
  inequality holds at the local minima of $v-\varphi$. A solution is both (`IsViscositySolution`).
  If $F$ is antitone in $X$, a $C^2$ function on an open set is a viscosity solution exactly when it
  solves the equation at every point (`isViscositySolution_iff_of_contDiffOn`). On a locally closed
  set in finite dimension a locally uniform limit of viscosity solutions solves the limit equation,
  if the operators converge locally uniformly to a continuous one
  (`IsViscositySolution.of_tendstoLocallyUniformlyOn`). -/)]
  MathFinLib.IsViscositySubsolution

attribute [blueprint "thm:hjb-viscosity-comparison"
  (title := "Comparison of viscosity solutions of a Hamilton–Jacobi–Bellman equation")
  (uses := ["def:viscosity-solution", "thm:ishii-lemma"])
  (statement := /-- Consider $\delta u-\sup_a(b_a\cdot Du+\tfrac12\mathrm{tr}(\sigma_a\sigma_a^\top
  D^2u)+f_a)=0$ on a finite-dimensional real inner product space, with $\delta>0$ and a nonempty set
  of controls $a$. Let $b_a$ and $\sigma_a$ be Lipschitz with one constant and bounded in $a$ at the
  point $0$, and let $f_a$ be uniformly equicontinuous and bounded above in $a$ at every point. Then
  a viscosity subsolution that is bounded above lies below every viscosity supersolution that is
  bounded below. So the equation has at most one bounded viscosity solution
  (`IsViscositySolution.eq_of_hjbOperator`). The volatility may be degenerate or zero. On an open
  set the comparison holds for given boundary values, and the discount rate may depend on state and
  control (`IsViscositySubsolution.le_of_hjbOperator`). That a solution exists, or that the value
  function of the control problem is one, is not proved here. -/)]
  MathFinLib.IsViscositySubsolution.le_of_discounted_hjb

attribute [blueprint "thm:isometry-extension"
  (title := "An isometry on a dense subspace extends to the closure")
  (statement := /-- If a linear map $f$ is a pointwise isometry along a linear map $e$ of dense
  range, $\|f x\| = \|e x\|$, then its norm-continuous extension along $e$ is an isometry on
  the whole completion: $\|\bar f y\| = \|y\|$. The shared kernel of every $L^2$ isometry by
  density in the library: the Wiener integral, the Itô integral and the Itô–Lévy integral
  against a compensated Poisson random measure. -/)]
  LinearMap.norm_extendOfNorm_eq_of_isometry

-- ===== statistics: Statistics =====

attribute [blueprint "def:sharpe-ratio"
  (title := "Sharpe ratio")
  (statement := /-- $(\mu - r_f)/\sigma$, the excess return per unit of volatility, of given
  numbers $\mu$, $r_f$, $\sigma$. -/)]
  MathFinLib.sharpeRatio

attribute [blueprint "thm:empirical-cdf-strong-law"
  (title := "Strong law for the empirical distribution function")
  (statement := /-- For pairwise independent draws with a common law, almost surely the empirical
  CDF converges to that CDF at every point. No continuity of the law is assumed. The uniform
  convergence is `thm:glivenko-cantelli`. -/)]
  MathFinLib.tendsto_empiricalCDF_ae

attribute [blueprint "thm:glivenko-cantelli"
  (title := "Glivenko–Cantelli theorem")
  (statement := /-- For pairwise independent draws with a common law $\mu$, atoms allowed, the
  empirical distribution function converges to the CDF of $\mu$ uniformly on $\mathbb{R}$
  almost surely. Etemadi's strong law at the points of a finite quantile grid, for the half-lines
  $(-\infty, x]$ and $(-\infty, x)$, plus monotonicity. -/)]
  MathFinLib.tendstoUniformly_empiricalCDF_ae

attribute [blueprint "thm:quantile-convergence-in-distribution"
  (title := "Quantiles under convergence in distribution")
  (statement := /-- If $X_n \to Z$ in distribution and the quantile function of the law of $Z$ is
  continuous at $\alpha \in (0,1)$, then the $\alpha$-quantiles of the laws of $X_n$ converge
  to the $\alpha$-quantile of the law of $Z$ (portmanteau at atomless points on either side of
  the quantile). The converse direction is not proved, and the large-portfolio limit of
  `Risk/Credit/VasicekIRB.lean` is stated through almost-sure convergence. -/)]
  MathFinLib.tendsto_quantile_of_tendstoInDistribution

attribute [blueprint "thm:monte-carlo-consistency"
  (title := "Consistency of the Monte Carlo sample mean")
  (statement := /-- For pairwise independent, identically distributed draws $Z_i$ in any
  measurable space and a measurable payoff $H$ with $H(Z_0)$ integrable, the sample mean
  $\frac1n\sum_{i<n} H(Z_i)$ converges almost surely to $E[H(Z_0)]$ (Etemadi's strong law). That
  the mean is a price, and the central limit theorem for the error, are not part of this node. -/)]
  MathFinLib.MonteCarlo.sampleMean_tendsto_ae

attribute [blueprint "thm:monte-carlo-pricing"
  (title := "Monte Carlo pricing of a measurable European payoff")
  (statement := /-- In a market with money-market numeraire $e^{rt}$ and a pricing measure $Q$
  up to $T$, every measurable payoff $g(S_T)$ in $L^2(Q)$ defines a terminal claim. Independent
  draws with the $Q$-law of $S_T$ give discounted sample means converging almost surely to
  `Market.price`; their $\sqrt{n}$-scaled errors converge in distribution to the centered Gaussian
  with the variance of $e^{-rT}g(S_T)$ under $Q$. In the companion module
  `Models/BlackScholes/MonteCarloMarket.lean`, normal simulation is connected to the physical
  market under its Girsanov pricing measure, and the existing call and put are instances.
  The CLT uses the true variance; no studentized confidence interval
  or discretization-error bound is asserted. -/)]
  MathFinLib.Market.IsPricingMeasure.monteCarlo_european

attribute [blueprint "def:treynor-ratio"
  (title := "Treynor ratio")
  (statement := /-- The excess return per unit of market risk, $(\mu - r_f)/\beta$. -/)]
  MathFinLib.treynorRatio

attribute [blueprint "thm:treynor-sharpe"
  (title := "Treynor and Sharpe ratios")
  (statement := /-- For $\sigma \ne 0$ and $\beta \ne 0$ the Treynor ratio is the Sharpe ratio times
  $\sigma/\beta$. -/)]
  MathFinLib.treynorRatio_eq_sharpeRatio_mul

-- ===== market: Positions and markets =====

attribute [blueprint "def:contract"
  (title := "Contract")
  (statement := /-- A contract says what is paid and when, built from payoffs by combination. -/)]
  MathFinLib.Contracts.Contract

attribute [blueprint "def:contract-value"
  (title := "Value of a cashflow claim")
  (statement := /-- The value is the $Q$-expectation of the discounted cashflows of the claim
  selected at each outcome. A constant selection gives the value of a fixed contract or terminal
  claim, and exercise at a stopping time selects the date and payoff of its single cashflow. -/)]
  MathFinLib.Contracts.HasCashflows.valueOf

attribute [blueprint "thm:barrier-image-payoff"
  (title := "The image formula for a knocked-out payoff")
  (statement := /-- Let $S_s = S e^{(b-\sigma^2/2)s + \sigma W_s}$ with $S > 0$, $\sigma \ne 0$ and a
  Brownian motion $W$ whose paths are continuous almost surely. Let the barrier $H > 0$ lie at or
  beyond the spot, below or above it, and let $t \le T$. For measurable $g$ with $g(S_T)$ integrable
  from the spots $S$ and $H^2/S$, the expectation of $g(S_T)$ on the event that $H$ is not reached
  during $[0,t]$ is that of $g(S_T)$ on the event that $S_t$ is on the live side of $H$, less
  $(H/S)^{2b/\sigma^2-1}$ times the same expectation for the asset started at $H^2/S$. Discounted, it
  is the value of the knock-out claim on $g$ (`value_onAsset_knockOut_eq_image`). It follows from the
  joint law of $(S_t, S_T)$ on the event that $H$ is reached (`map_restrict_gbm_touched`). -/)]
  MathFinLib.Contracts.BlackScholes.setIntegral_gbm_not_touched

attribute [blueprint "thm:continuous-down-out-value"
  (title := "Reflection and the continuously monitored cashflow")
  (uses := ["def:contract-value", "thm:barrier-image-payoff"])
  (statement := /-- For a geometric Brownian asset of drift $b$ under the valuation measure,
  with $0 < H \le S$, $H \le K$ and $\sigma,T>0$, discounting at $b$ gives the full-life
  down-and-out expression with carry and rate both $b$. The payment is the call payoff
  at $T$ on the event that the asset stays strictly above $H$ throughout $[0,T]$. -/)]
  MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall

attribute [blueprint "thm:continuous-down-out-call"
  (title := "The continuously monitored down-and-out Black–Scholes call")
  (uses := ["thm:continuous-down-out-value"])
  (statement := /-- With no dividends or rebate, $0 < H \le S$, $H \le K$, $\sigma > 0$ and $T > 0$,
  the continuously monitored knock-out call is worth the vanilla call at spot $S$ less
  $(H/S)^{2r/\sigma^2-1}$ times the call at spot $H^2/S$. Reflection of the drifted Brownian
  driver prices the barrier-hit leg and in–out parity gives the cashflow value. -/)]
  MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_eq_image

attribute [blueprint "thm:dividend-down-out-call"
  (title := "Barrier reflection with a continuous dividend yield")
  (uses := ["thm:continuous-down-out-value"])
  (statement := /-- For $0 < H \le S$, $H \le K$, $\sigma,T>0$ and constant dividend yield $q$,
  the continuously monitored down-and-out call with zero rebate has value
  $C_q(S)-(S/H)^{1-2(r-q)/\sigma^2}C_q(H^2/S)$. Here $C_q$ values the vanilla call with
  the same strike, maturity and dividend yield. The stock carries at $r-q$ and the
  maturity payment is discounted at $r$. -/)]
  MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_dividends_eq_image

attribute [blueprint "thm:heynen-kat-independent"
  (title := "Heynen–Kat two-asset options with independent drivers")
  (uses := ["thm:running-minimum-drift"])
  (statement := /-- Suppose the terminal normal driver of the first asset is independent
  of the entire Brownian driver of the second. With positive spots, volatilities,
  strike and maturity, a call or put on the first asset knocked out when the second
  reaches an upper or lower barrier has discounted value equal to the Heynen–Kat
  expression at $\rho=0$. The positive barrier starts strictly on the indicated side
  of the second spot. Both carries are constant. -/)]
  MathFinLib.Contracts.BlackScholes.knockOutValue_eq_heynenKatA

attribute [blueprint "def:market"
  (title := "Market")
  (statement := /-- A market: a measurable space with a reference measure $P$ and a filtration
  $\mathcal{F}$, the adapted prices of the traded assets, and a strictly positive adapted
  numéraire. -/)]
  MathFinLib.Market

attribute [blueprint "def:proportional-cost-market"
  (title := "Markets with proportional transaction costs and consistent price systems")
  (uses := ["def:market", "def:local-martingale"])
  (statement := /-- A market with one asset, with a strictly positive adapted càdlàg ask price $S$
  in units of the numéraire and the bid price $(1-\lambda)S$, $0<\lambda<1$
  (`ProportionalCostMarket`). A self-financing strategy is a pair of predictable holdings of finite
  variation in cash and shares, whose cash pays over every interval for the shares bought at the ask
  and receives at most the bid for those sold (`ProportionalCostMarket.IsSelfFinancing`). A jump of
  the holdings from the left at $u$ is priced at $S_{u-}$ and a jump to the right at $S_u$
  (`costIntegral`). The strategy is admissible if its liquidation value
  (`ProportionalCostMarket.liquidation`) is nonnegative at all times
  (`ProportionalCostMarket.IsAdmissible`). A $\lambda$-consistent price system is a martingale
  $Z^0>0$ and a local martingale $Z^1$ with $Z^1/Z^0$ between bid and ask
  (`IsConsistentPriceSystem`). A self-financing strategy satisfies the budget of the market without
  spread at every càdlàg price between bid and ask
  (`ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread`). -/)]
  MathFinLib.ProportionalCostMarket

attribute [blueprint "thm:integral-gains-no-arbitrage"
  (title := "No arbitrage for predictable integral gains")
  (uses := ["thm:local-martingale-integral", "def:market"])
  (statement := /-- Let $Q$ be a local pricing law for deflated prices with continuous paths,
  on a filtration complete for $Q$.
  Predictable locally bounded holdings have stochastic integrals against the deflated prices
  (`Market.exists_integralGains`). If the total gain over finitely many assets is bounded below at
  all times and nonnegative at $t$, it vanishes at $t$ almost surely. -/)]
  MathFinLib.Market.no_arbitrage_integralGains

attribute [blueprint "def:pricing-measure"
  (title := "Pricing measure")
  (statement := /-- $Q$ prices the market up to $T$: a probability measure with the same null
  events as $P$ among the events known at $T$ (the restrictions to $\mathcal{F}_T$ are
  mutually absolutely continuous), under which every deflated asset, frozen at $T$, is an
  $\mathcal{F}$-martingale. -/)]
  MathFinLib.Market.IsPricingMeasure

attribute [blueprint "def:stock-price-model"
  (title := "Stock-price model")
  (statement := /-- A market with one asset and the money-market numéraire $e^{rt}$, with a
  measure $Q$ that prices it up to every horizon, whose asset starts at a constant $x_0$,
  $Q$-almost surely, and is nonnegative at every date and in every scenario, and whose calls have
  a positive $Q$-price at every positive maturity and every strike. These are Gulisashvili's
  standing assumptions on a stock price together with his class $PF_\infty$; he asks the calls at
  large strikes and a rate $r \ge 0$, and the bundle leaves the sign of the rate free. Asking
  every strike asks no more: with the other conditions, calls of every positive maturity that
  are worth something at arbitrarily large strikes are worth something at every strike
  (`Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`), and the positivity of $x_0$
  is a theorem of the bundle, not one of its fields
  (`Market.IsStockPriceModel.initial_pos`). In such a market the asset
  delivered at any date is worth $x_0$, and at every positive date it exceeds every level with
  positive probability (`Market.IsStockPriceModel.price_pay_obs`,
  `Market.IsStockPriceModel.measure_lt_asset_ne_zero`). Concrete witnesses: the revealed market
  of the existence theorem
  (`Market.isStockPriceModel_ofLaw`), and the Black–Scholes market at the physical drift equal
  to the rate, priced by its own physical measure,
  for a positive spot and volatility (`Contracts.BlackScholes.isStockPriceModel_market`). -/)]
  MathFinLib.Market.IsStockPriceModel

attribute [blueprint "thm:change-of-numeraire"
  (title := "Change of numéraire")
  (statement := /-- For positive $B_T, N_T$ and $B_0 \ge 0$, $N_0 > 0$, the measure $Q^N$ with
  density $N_TB_0/(N_0B_T)$ with respect to $Q$ satisfies $N_0E^{Q^N}[X/N_T] = B_0E^Q[X/B_T]$.
  When $E^Q[N_T/B_T] = N_0/B_0$ and $B_0, N_0 > 0$, $Q^N$ is a probability measure equivalent
  to $Q$ (`numeraireMeasure_isEquivProbMeasure`). A pricing identity at one date; no dynamics. -/)]
  MathFinLib.changeOfNumeraire

attribute [blueprint "thm:numeraire-invariance"
  (title := "Numéraire invariance of the pricing measure")
  (uses := ["def:pricing-measure", "thm:change-of-numeraire"])
  (statement := /-- If $Q$ prices the market up to $T$, $N$ is positive and adapted, both
  numéraires have deterministic initial values and $N_{t\wedge T}/B_{t\wedge T}$ is a
  $Q$-martingale, then the numéraire measure prices the market quoted in units of $N$ up to $T$.
  A payment dated and observed by $T$ has one price in the two numéraires. -/)]
  MathFinLib.Market.IsPricingMeasure.withNumeraire

attribute [blueprint "thm:one-date-market"
  (title := "The one-date market and its pricing measures")
  (statement := /-- The market with one asset, quoted at $s_0e^{rt}$ before a date $\tau$ and at a
  random value $X$ from $\tau$ on, with the money market $e^{rt}$ as numéraire and no
  information before $\tau$, is priced up to $\tau$ by every probability measure $Q$ equivalent
  to the reference measure with $X$ integrable and $E^Q[X] = s_0e^{r\tau}$. The claim paying $X$
  at $\tau$ is worth $E^Q[e^{-r\tau}X]$. The model has no dynamics before $\tau$; the
  jump-diffusion and insured markets are its instances. Up to $\tau$ it is the market of a value
  revealed at the deterministic date $\tau$, and its pricing measures are that market's
  (`Market.IsPricingMeasure.congr`). -/)]
  MathFinLib.Market.isPricingMeasure_oneDate

attribute [blueprint "def:revealed"
  (title := "The market of a value revealed at a random time")
  (statement := /-- The market with one asset, worth $e^{rt}D$ from a random time $\theta$ on and
  quoted at $e^{rt}s_0$ before, with the money market $e^{rt}$ as numéraire and, as information at
  $t$, the measurable events that contain $\{t < \theta\}$ or miss it (`Market.revealed`,
  `Market.revealedFiltration`). Its pricing measures are the subject of
  `thm:revealed-market`. -/)]
  MathFinLib.Market.revealed

attribute [blueprint "thm:revealed-market"
  (title := "The pricing measures of the revealed market")
  (statement := /-- The revealed market (`def:revealed`) is priced up to every horizon by every
  probability measure $Q$ equivalent to the reference measure with $D$ integrable and
  $\int_{\{t<\theta\}} D\,dQ = s_0\,Q\{t < \theta\}$ for every $t \ge 0$: the discounted
  price is the Doob martingale $E^Q[D \mid \mathcal F_t]$ (`Market.ae_eq_condExp_revealedSpace`).
  For a measure under which $D$ is integrable the condition on the quote is also necessary
  (`Market.forall_isPricingMeasure_revealed_iff`); the equivalence is necessary for every
  measure: a measure that prices the market at every horizon is a probability measure equivalent
  to the reference measure (`Market.isEquivProbMeasure_of_forall_isPricingMeasure_revealed`).
  With no hypothesis on $Q$ and no integrability hypothesis on $D$, a measure $Q$ prices the
  market up to a horizon $T$ exactly when it is a probability measure with the same null events
  as the reference measure among the events known at $T$, $D$ is integrable on
  $\{\theta \le T\}$ and $\int_{\{t<\theta\le T\}} D\,dQ = s_0\,Q\{t < \theta \le T\}$ for
  $0 \le t \le T$ (`Market.isPricingMeasure_revealed_iff`); the condition on the null events
  says that the two measures have the same null events inside $\{\theta \le T\}$ and that
  $\{T < \theta\}$ is null for both or for neither
  (`Market.absolutelyContinuous_trim_revealedSpace_iff`). Under a measure that prices the market
  at every horizon, a value whose negative part is integrable is integrable, in particular a
  nonnegative one (`Market.integrable_of_isPricingMeasure_revealed_of_negPart`); without that
  hypothesis it need not be (`Market.exists_isPricingMeasure_revealed_not_integrable`).
  The one-date market is the case of a deterministic date: its information is defined as that
  of a revelation at the date, and up to that date its asset is this market's
  (`Market.asset_revealed_eq_asset_oneDate`). -/)]
  MathFinLib.Market.isPricingMeasure_revealed

attribute [blueprint "thm:market-of-law"
  (title := "Integrable laws on the nonnegative reals with unbounded support are terminal laws")
  (statement := /-- With the value independent of the time and quoted at its mean the quote
  condition of the revealed market (`thm:revealed-market`) is Fubini's theorem, so every law on
  the nonnegative reals with a finite mean and unbounded support is, for every $T > 0$ and every
  rate, the law at $T$ of the asset of the market of a law `Market.ofLaw`
  (`Market.map_asset_ofLaw`), a stock-price model (`def:stock-price-model`,
  `Market.isStockPriceModel_ofLaw`) whose asset starts at its initial price in every scenario
  (`Market.asset_ofLaw_zero`). The tagged theorem states that such a model exists:
  Gulisashvili's standing assumptions, where the rate is nonnegative, and his class
  $PF_\infty$. -/)]
  MathFinLib.Market.exists_isStockPriceModel_map_asset_eq

attribute [blueprint "def:no-arbitrage"
  (title := "No arbitrage in discrete time")
  (statement := /-- A discounted price process $S$ has no arbitrage up to $T$ when no bounded
  predictable strategy $\varphi$ turns zero wealth into a gain $\sum_{t<T} \langle\varphi_{t+1},
  S_{t+1} - S_t\rangle$ that is almost surely nonnegative and not almost surely zero. -/)]
  MathFinLib.NoArbitrage

-- ===== valuation/general: Arbitrage pricing =====

attribute [blueprint "thm:continuous-ftap"
  (title := "An equivalent martingale measure excludes simple arbitrage in continuous time")
  (statement := /-- If $Q$ is an equivalent martingale measure on $[0,T]$ for a
  finite-dimensional price process $S$ (equivalent to $P$, with $S$ stopped at $T$ a
  martingale), then no simple strategy (piecewise constant, predictable, bounded) trading on
  $[0,T]$ is an arbitrage. For a two-way theorem with a stronger no-arbitrage condition
  and continuous paths, see `thm:continuous-nflvr`.
  The Black–Scholes instance is that the discounted geometric Brownian motion is a martingale
  under the risk-neutral measure (`discountedGBM_isMartingale`, straight from the Wald
  exponential) and so admits no simple arbitrage (`discountedGBM_noArbitrageSimple`). -/)]
  MathFinLib.ContinuousMarket.isEMM_noArbitrageSimple

attribute [blueprint "def:continuous-self-financing"
  (title := "Self-financing trading in a market with a numéraire")
  (uses := ["def:self-financing-portfolio", "def:market"])
  (statement := /-- In a market with finitely many assets and a numéraire $N$, whose prices are Itô
  processes of a finite Brownian family, holdings $\varphi$ of the assets and $\psi$ units of the
  numéraire are self-financing on $[0,T]$ if they are self-financing in the prices $N, S^i$: the value
  $V=\psi N+\sum_i\varphi^iS^i$ satisfies $dV=\psi\,dN+\sum_i\varphi^i\,dS^i$. They are admissible
  if $V/N$ is bounded below by a constant. Elementary trades that are paid from the numéraire are
  self-financing. -/)]
  MathFinLib.ContinuousMarket.IsSelfFinancing

attribute [blueprint "def:self-financing-portfolio"
  (title := "Self-financing holdings in finitely many Itô prices")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Prices $S^i$, finitely many, are Itô processes for a finite Brownian family.
  Predictable holdings $\varphi$ are self-financing on $[0,T]$ if the wealth
  $V=\sum_i\varphi^iS^i$ satisfies $dV=\sum_i\varphi^i\,dS^i$. The drift of the whole gain is
  integrable and its Brownian coefficients are square integrable in time along almost every path.
  Nothing is asked of the gain of a single asset. -/)]
  MathFinLib.ContinuousMarket.IsSelfFinancingPortfolio

attribute [blueprint "thm:self-financing-numeraire-invariance"
  (title := "Self-financing does not depend on the numéraire")
  (uses := ["def:self-financing-portfolio", "thm:ito-formula-predictable-coefficients"])
  (statement := /-- Let $N$ be an Itô process without zeros on $[0,T]$, for a finite Brownian family
  with continuous paths on a filtration that contains the null sets at time zero. Predictable
  holdings are self-financing in the prices $S^i$ exactly when they are self-financing in the prices
  $S^i/N$. The integrability of the gain carries over in both directions. -/)]
  MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_div_iff

attribute [blueprint "thm:gbm-sde-solution"
  (title := "Geometric Brownian motion is the solution of its equation")
  (uses := ["def:sde-weak-solution"])
  (statement := /-- For any filtration, any Brownian motion $B$ of that filtration with continuous
  paths, any horizon $T$ and any reals $S_0$, $r$, $\sigma$, the path
  $S_t = S_0\exp((r - \sigma^2/2)t + \sigma B_t)$ solves $dX = rX\,dt + \sigma X\,dB$, $X_0 = S_0$,
  on $[0,T]$, and every process with that Itô differential and that start is indistinguishable from
  it on $[0,T]$. No moment is assumed of the competitor. -/)]
  MathFinLib.Contracts.BlackScholes.pathAssets_strong_solution

attribute [blueprint "thm:bs-discounted-stock"
  (title := "Discounted Black–Scholes stock")
  (uses := ["thm:gbm-sde-solution"])
  (statement := /-- For a Black–Scholes stock with drift $m$, the discounted stock
  $\tilde S_t=e^{-rt}S_t$ satisfies $d\tilde S=(m-r)\tilde S\,dt+\sigma\tilde S\,dB$ on every
  $[0,T]$. At the risk-neutral drift $m=r$ it is the initial spot plus an Itô integral. -/)]
  MathFinLib.Contracts.BlackScholes.hasItoDifferential_discounted_pathAssets

attribute [blueprint "def:nflvr"
  (title := "No free lunch with vanishing risk")
  (statement := /-- The norm closure in $L^\infty$ of the bounded claims covered at zero
  cost contains no nonzero nonnegative claim. Coverage uses gains with a common lower
  bound, Cauchy uniformly in probability and under predictable grid transforms with
  positions bounded by one. The terminal lower limit dominates the claim almost surely. -/)]
  ProbabilityTheory.NoFreeLunchVanishingRisk

attribute [blueprint "def:admissible-gain"
  (title := "Admissible gains as limits of trading strategies")
  (statement := /-- An adapted process starting from zero is an admissible gain if it
  is the almost sure uniform limit of elementary gains with a common lower bound.
  The sequence is Cauchy uniformly in probability over time and under bounded
  predictable grid transforms. -/)]
  ProbabilityTheory.IsAdmissibleGain

attribute [blueprint "def:bounded-replication"
  (title := "Bounded replication by trading limits")
  (statement := /-- A uniformly bounded sequence of gains, Cauchy uniformly in probability
  and under predictable grid transforms with positions bounded by one, converges uniformly
  in time almost surely to paths with the prescribed terminal value. -/)]
  ProbabilityTheory.BoundedReplication

attribute [blueprint "thm:continuous-nflvr"
  (title := "First fundamental theorem for continuous paths and admissible limits")
  (statement := /-- For continuous adapted prices on a compact, densely ordered,
  second-countable time interval, an equivalent local martingale law exists exactly
  when there is no free lunch with vanishing risk for gains on centered prices
  stopped at their integer exit levels. The asset family may be infinite. The
  reference probability need not integrate the prices. -/)]
  ProbabilityTheory.exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk

attribute [blueprint "thm:extreme-local-martingale"
  (title := "Extremality and density of trading gains")
  (statement := /-- An equivalent local martingale law $Q$ for continuous adapted prices
  on a densely ordered, second-countable time interval is extreme among these laws
  exactly when cash and elementary gains on the centered, exit-stopped prices span
  a dense subspace of $L^1(Q)$. -/)]
  MathFinLib.mem_extremePoints_localMartingaleLaws_iff

attribute [blueprint "thm:extreme-law-uniqueness"
  (title := "One extreme local martingale law implies uniqueness")
  (statement := /-- For a family of continuous adapted prices on a compact, densely
  ordered, second-countable time interval, the set of equivalent local martingale
  laws has an extreme point if and only if it is a singleton. Extremality under
  one law gives density in $L^1$ under that law. Stopping approximating gains
  at a loss limit gives bounded replication for every bounded claim. -/)]
  MathFinLib.existsUnique_localMartingaleLaw_iff_exists_extreme

attribute [blueprint "thm:continuous-second-ftap"
  (title := "The second fundamental theorem on a chosen information set")
  (statement := /-- For continuous adapted prices on a compact, densely ordered,
  second-countable time interval, equivalent local martingale laws induce exactly
  one law on a chosen sub-$\sigma$-algebra if and only if NFLVR holds and every
  bounded claim measurable there admits bounded replication from some initial
  capital. Both conditions concern the same localized gains. -/)]
  ProbabilityTheory.existsUnique_trim_localMartingaleLaw_iff_boundedReplication

attribute [blueprint "thm:continuous-superhedging"
  (title := "Least cost of a superhedge for a bounded claim")
  (statement := /-- For continuous adapted prices on a compact, densely ordered,
  second-countable time interval with NFLVR for localized gains, the least capital
  covering a bounded claim by admissible limits exists. It is the supremum of its
  expectations over equivalent local martingale laws. -/)]
  MathFinLib.isLeast_superhedge_sSup

attribute [blueprint "thm:integrable-superhedging"
  (title := "Finite superhedging cost for claims bounded below")
  (statement := /-- Under NFLVR for continuous adapted prices on a compact, densely
  ordered, second-countable time interval, a measurable payoff bounded below
  almost surely has a finite superhedge if and only if it is integrable under
  every equivalent local martingale law. Countable mixtures bound the set of
  expectations above. The least feasible cost is its supremum
  (`isLeast_superhedge_sSup_of_bddBelow`). -/)]
  MathFinLib.exists_superhedge_iff_integrable

attribute [blueprint "thm:continuous-price-interval"
  (title := "Open price interval for a nonreplicable bounded claim")
  (statement := /-- Under the continuous-path superhedging hypotheses, if no initial
  capital gives bounded replication of a bounded claim, the expectations over
  equivalent local martingale laws fill the open interval between their infimum
  and supremum. Neither endpoint is attained by such a law. -/)]
  MathFinLib.localMartingaleValues_eq_Ioo_of_not_replicable

attribute [blueprint "thm:lower-bounded-price-interval"
  (title := "Price intervals for claims bounded below")
  (statement := /-- For continuous adapted prices on a compact densely ordered,
  second-countable interval, let a measurable claim bounded below be integrable
  under every equivalent local martingale law. If two valuations differ, the
  interval of valuations excludes its lower endpoint. It contains its upper
  endpoint exactly when the claim is in the closed trading span in $L^1$ of some
  such law (`sSup_mem_localMartingaleValues_iff`). -/)]
  MathFinLib.localMartingaleValues_eq_Ioo_or_Ioc

attribute [blueprint "thm:one-law-replication"
  (title := "Testing exact admissible replication at a single price")
  (statement := /-- For continuous adapted prices on a compact densely ordered,
  second-countable interval, let $Q$ be an equivalent local martingale law.
  A measurable claim bounded below and integrable under $Q$ can be replicated
  at its $Q$ expectation by an admissible gain that is a $Q$-martingale exactly
  when every equivalent local martingale law $R\le 2Q$ has the same valuation. -/)]
  MathFinLib.exists_admissibleGain_iff_bounded_changes

attribute [blueprint "thm:brownian-stock-pricing-law"
  (title := "A Brownian stock determines the terminal law")
  (statement := /-- In a continuous Brownian motion's natural filtration let
  the adapted stock be a version of a constant plus an Itô integral with
  square-integrable volatility nonzero almost everywhere. A probability
  absolutely continuous with respect to the Brownian probability makes the
  stopped stock a martingale if and only if it prices every terminal Brownian
  Itô gain at zero. Such a probability agrees with the Brownian law on events
  known at maturity (`trim_eq_of_martingale_of_pricePath`). -/)]
  MathFinLib.martingale_iff_pricesGainsAtZero_of_pricePath

attribute [blueprint "thm:brownian-second-ftap"
  (title := "Second fundamental theorem for prices driven by one Brownian motion")
  (statement := /-- Consider martingales on the natural filtration of one
  continuous Brownian motion. Their terminal increments are Itô integrals of
  square-integrable volatilities. Compare laws equivalent on the ambient
  space that keep the prices stopped at maturity martingales. Their
  restrictions at maturity agree if and only if the centered part of every
  square-integrable terminal claim is an unconditional $L^2$ sum of gains from
  holdings in these prices. Each holding is square-integrable under its own
  bracket measure. The equivalent support criterion is coverage almost everywhere
  by a countable subfamily of volatilities
  (`existsUnique_trim_martingaleLaw_iff_countable_cover`). -/)]
  MathFinLib.existsUnique_trim_martingaleLaw_iff_replicating_portfolios

attribute [blueprint "thm:brownian-unhedgeable-claim"
  (title := "One bounded claim witnesses both failures")
  (statement := /-- In the Brownian setting of `thm:brownian-second-ftap`, if no
  countable subfamily of the volatilities covers almost everywhere, some bounded
  centered terminal claim cannot be hedged for any initial capital. Two common
  equivalent martingale laws averaging to the Brownian probability give it
  strictly negative and strictly positive values. -/)]
  MathFinLib.exists_unhedgeable_claim_of_not_covered

attribute [blueprint "thm:brownian-variance-optimal-hedge"
  (title := "Variance-optimal hedging with Brownian price portfolios")
  (statement := /-- In the natural filtration of one continuous Brownian motion,
  take the gains to be unconditional $L^2$ sums of integrals against the prices
  generated by a family of volatility kernels. For any square-integrable
  terminal claim, the mean is the optimal capital and the optimal terminal
  gain is unique in $L^2$. The remaining risk is an Itô integral whose kernel
  has zero product with each volatility almost everywhere. The squared norm
  of this kernel gives the minimum expected squared error. -/)]
  MathFinLib.exists_brownian_variance_optimal

attribute [blueprint "thm:brownian-claim-disagreement"
  (title := "Two prices for a given unspanned Brownian claim")
  (statement := /-- In the setting of `thm:brownian-second-ftap`, if the centered
  payoff of a square-integrable terminal claim is outside the portfolio gains,
  two equivalent martingale laws averaging to the Brownian law value that
  claim strictly above and strictly below its mean. -/)]
  MathFinLib.exists_martingale_laws_of_not_replicated

attribute [blueprint "thm:brownian-claim-replication"
  (title := "Replication at a proposed price")
  (statement := /-- In the setting of `thm:brownian-second-ftap`, a
  square-integrable terminal claim is replicable at a given price if and
  only if every equivalent common martingale law with density bounded by two
  assigns it that price. The portfolio gains sum unconditionally in $L^2$. -/)]
  MathFinLib.exists_brownian_replication_iff_bounded_changes

attribute [blueprint "thm:brownian-price-sensitivity"
  (title := "Minimum hedging error as a sharp bound on changes of price")
  (statement := /-- In the setting of `thm:brownian-second-ftap`, fix a
  square-integrable terminal claim. Compare equivalent common martingale laws
  dominated by twice the reference probability. Its minimum root-mean-square
  hedging error is the least nonnegative factor bounding the absolute change
  of price by the $L^2$ distance of the new density from one. -/)]
  MathFinLib.exists_varianceOptimal_isLeast_brownian_price_bound

attribute [blueprint "thm:market-continuous-ftap"
  (title := "Pricing measures for a continuous market")
  (statement := /-- Suppose the reference measure is a probability and each deflated
  asset price is continuous and almost surely bounded by a deterministic constant
  on $[0,T]$. NFLVR for localized gains is equivalent to the existence of a pricing
  measure for the market through $T$. The deflated prices stopped at $T$ are true
  martingales under that measure. -/)]
  MathFinLib.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure

attribute [blueprint "thm:market-continuous-second-ftap"
  (title := "Completeness and the pricing law at maturity")
  (statement := /-- For continuous deflated prices, the market's pricing measures
  induce exactly one probability on $\mathcal F_T$ if and only if a pricing
  measure exists and every bounded $\mathcal F_T$-measurable payoff can be
  replicated by bounded trading limits from some initial capital. The assets
  may be unbounded. -/)]
  MathFinLib.Market.existsUnique_pricingLaw_iff_replication

attribute [blueprint "thm:market-static-calibration"
  (title := "Simultaneous calibration of cashflow prices")
  (statement := /-- With continuous deflated prices bounded per asset, one pricing measure
  realizes a family of quotes for bounded, terminally measurable discounted cashflows
  exactly when the Fatou closure of the bounded payoffs dominated by finite static
  portfolios of net claims and terminal trading gains contains no nonzero
  nonnegative payoff. -/)]
  MathFinLib.Market.exists_isPricingMeasure_with_prices_iff

attribute [blueprint "thm:market-price-process"
  (title := "A common continuous version of the deflated contract price")
  (statement := /-- Suppose the reference measure is finite and deflated prices are continuous.
  A bounded replication of the total discounted payments of a fixed-dated contract
  observed and paid by $T$ gives one adapted process starting at the replicating
  capital, almost surely
  continuous under the reference measure and a martingale under every pricing measure.
  At each fixed date it agrees almost surely under that measure with the deflated
  conditional contract price. -/)]
  MathFinLib.Market.exists_priceAt_of_boundedReplication

attribute [blueprint "thm:admissible-replication"
  (title := "The value process of an integrable contract bounded below")
  (statement := /-- Suppose deflated prices are continuous and there is one pricing
  law on terminal events. For a fixed-dated contract observed and paid by $T$,
  suppose the discounted aggregate is bounded below and integrable under a
  pricing measure. Its price plus an admissible gain delivers that aggregate
  at $T$ and is a martingale under every pricing measure. At each fixed date it
  agrees almost surely with the deflated conditional price. -/)]
  MathFinLib.Market.IsPricingMeasure.replicates_contract_of_bddBelow

attribute [blueprint "thm:continuous-grid-completeness"
  (title := "When a finite grid in a continuous market is complete")
  (statement := /-- Suppose finitely many deflated assets have continuous paths and a
  pricing measure exists through the last date of a finite trading grid. With the
  original information at each grid date, the sampled market is complete exactly
  when every event observable at the last date has probability zero or one. -/)]
  MathFinLib.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one

attribute [blueprint "def:emm"
  (title := "Equivalent martingale measure")
  (statement := /-- $Q$ is a probability measure equivalent to $P$ under which the price $S$,
  frozen at the horizon $T$ ($t \mapsto S_{\min(t,T)}$), is a martingale for the filtration. -/)]
  MathFinLib.IsEMM

attribute [blueprint "def:finite-gain-pricing"
  (title := "Pricing probabilities for a finite gains subspace")
  (uses := ["def:emm"])
  (statement := /-- The pricing probability vectors on a finite state space have nonnegative
  weights summing to one and give zero expectation to every available zero-cost gain.
  The pricing probabilities of a spanning excess-return matrix give the same set
  (`pricingProbVectorsForGains_span_range`). -/)]
  MathFinLib.pricingProbVectorsForGains

attribute [blueprint "def:attainable-wealth"
  (title := "Attainable terminal wealth")
  (statement := /-- For a linear subspace $G$ of zero-cost gains and an initial capital $w$, the
  attainable terminal wealths are the $X$ with $X - w \in G$. When a unit bond is traded, the
  payoffs of the finite portfolios of cost $w$ are this set for the span of the excess payoffs
  (`mem_wealthsFromGains_excessPayoffs_iff`). -/)]
  MathFinLib.wealthsFromGains

attribute [blueprint "thm:forward-measure"
  (title := "Forward measure")
  (statement := /-- For a positive numéraire $B_T$ with $E^Q[1/B_T] > 0$, the forward measure
  $Q^T$ prices by $E^Q[1/B_T]\cdot E^{Q^T}[X] = E^Q[X/B_T]$, that is $P(0,T)E^T[X]$ is the
  price of $X$ (`forwardMeasure_price`), the change of numéraire with the bond as numéraire.
  At the constant bank account $e^{rT}$ and $E^Q[e^{-rT}S_T] = S_0$, $E^{Q^T}[S_T] =
  S_0e^{rT}$ (`forwardMeasure_expected_spot`): the forward price is the expected spot under
  the forward measure. -/)]
  MathFinLib.forwardMeasure_price

attribute [blueprint "thm:forward-measure-market"
  (title := "The forward measure prices the market in bond units")
  (uses := ["def:pricing-measure", "thm:numeraire-invariance", "thm:forward-measure"])
  (statement := /-- With a money account starting at $1$ and a positive bond paying $1$ at $T$
  whose deflated price is a $Q$-martingale up to $T$, the bond costs $E^Q[1/B_T]$ and the
  $T$-forward measure prices the market quoted in bond units up to $T$. -/)]
  MathFinLib.Market.IsPricingMeasure.forwardMeasure

attribute [blueprint "thm:static-parity"
  (title := "Static parity")
  (statement := /-- Two contracts are statically equivalent, $a \approx b$, when they have the same
  present value along every scenario under every discount function. Statically equivalent
  contracts have the same value under every measure, deflator and model, with no hypothesis,
  hence the same price in every market (`Market.price_eq_of_equiv`). The static parities hold up
  to static equivalence: a call is a put plus a forward, and an asset-or-nothing call less $K$
  cash-or-nothing calls; a box spread is $K_2 - K_1$ zero-coupon bonds; a knock-in and a knock-out
  together are the vanilla; a cap less a floor is a schedule of swaplets. -/)]
  MathFinLib.Contracts.Contract.value_eq_of_equiv

attribute [blueprint "thm:put-call-parity"
  (title := "Put-call parity")
  (statement := /-- If the discounted price $D_tX_t$ is a $Q$-martingale with $D_0 = 1$ and
  $X_0 = S_0$, the value of the European call minus the European put at strike $K$ and
  maturity $T$ is $S_0 - KD_T$. In a finite-state market with non-negative state prices $q$
  summing to the discount factor $DF$ and spot $S_0 = \sum_i q_iS_i$, call minus put is $S_0 -
  K\cdot DF$ (`putCall_parity_from_no_arbitrage`). -/)]
  MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale

attribute [blueprint "thm:first-ftap"
  (title := "First fundamental theorem on a finite space (Harrison–Pliska)")
  (statement := /-- On a finite probability space with $P\{\omega\} > 0$, a discrete
  filtration and a real adapted price process on $\{0, \dots, T\}$, there is no arbitrage if
  and only if there is an equivalent martingale measure (Harrison–Pliska). Finite $\Omega$
  only: one period with a finite-dimensional vector price on an arbitrary probability space is
  `ftap_one_period_vector`, an equivalent martingale measure precludes arbitrage on any space
  (`IsEMM.noArbitrage`). The discrete-time theorem for finitely many assets on a general
  probability space is `thm:dmw-multi-asset`. -/)]
  MathFinLib.ftap_discrete

attribute [blueprint "thm:variance-optimal-hedging"
  (title := "Variance-optimal hedging in a finite-state market")
  (statement := /-- On a finite probability space with $P\{\omega\} > 0$ and an equivalent martingale
  measure $Q$ of a discrete one-asset market, every claim $X$ has a unique variance-optimal
  hedge: the pair $(c, g)$ of an initial capital and an attainable gain minimising
  $E_Q[(X - c - g)^2]$ over all capitals and gains. It is characterised by $c = E_Q[X]$ and
  orthogonality of the residual $X - c - g$ in $L^2(Q)$ to every attainable gain, so $g$ is the
  orthogonal projection of $X - E_Q[X]$ on the gains, and the hedging error is the variance of $X$
  less $E_Q[g^2]$. One scalar asset; the gains are the span `gainsSubspace` of the one-period
  increment-indicators of the price, each the gain of a predictable strategy. -/)]
  MathFinLib.existsUnique_isVarianceOptimal

attribute [blueprint "thm:attainable-claim"
  (title := "Attainability of a claim in a finite-state market")
  (statement := /-- Let discounted prices in a real Hilbert space be adapted through a finite
  horizon on a nonempty finite state space. Assume that the reference law charges each state
  and that there is no arbitrage. A discounted claim is a constant initial capital plus the
  terminal gain of bounded predictable trading iff every equivalent martingale measure gives
  the claim the same expectation. Equivalently, the variance-optimal hedge can achieve zero
  squared residual under each equivalent martingale measure, or the infimum and supremum of
  those expectations coincide. The price criterion specializes Tehranchi's
  Theorem 1.1 to finite states and allows constant initial capital. -/)]
  MathFinLib.attainableClaim_characterization

attribute [blueprint "thm:general-attainable-claim"
  (title := "Attainability of a claim on a general state space")
  (uses := ["thm:dmw-multi-asset", "def:emm"])
  (statement := /-- In an arbitrage-free finite-horizon discounted market with finitely many
  assets, a measurable claim is replicated from capital $c$ by predictable holdings, bounded
  or not, iff every equivalent martingale measure integrating it gives it price $c$. -/)]
  MathFinLib.predictablyReplicates_iff_forall_isEMM_integral_eq

attribute [blueprint "thm:unattainable-price-interval"
  (title := "Open price interval of an unattainable claim")
  (uses := ["thm:general-attainable-claim"])
  (statement := /-- Suppose every equivalent martingale measure integrates a measurable
  claim, the set of its prices is nonempty and bounded, and no constant capital replicates it.
  Then the set of prices is the open interval between its infimum and supremum. Without the bound
  the set is still open and convex. -/)]
  MathFinLib.emmPriceRange_eq_Ioo_of_not_predictablyReplicates

attribute [blueprint "thm:bermudan-callable-snell"
  (title := "Callable bonds and Bermudan swaptions by Snell envelope")
  (statement := /-- Let $e_0 < \dots < e_m$ be exercise dates and $c_k$ the contract received on
  exercising at $e_k$, with deflated present value $\mathcal F_{e_k}$-measurable and integrable under
  the pricing measure. The stopping value of the discounted reward over the rules that stop only
  on the dates is the expectation at $0$ of the Snell envelope of the discounted reward for the
  filtration $k \mapsto \mathcal F_{e_k}$; it is attained and at least the value of every
  European exercise. A Bermudan payer swaption (exercise $k$ is the payer swaption on the swap
  from $T_k$) and a callable bond (the issuer minimises, the Snell problem for the negated cost)
  are instances. The deflator, the bond prices and the exercise values are hypotheses: no
  term-structure model is asserted. -/)]
  MathFinLib.Contracts.bermudanValue_eq_integral_snellEnvelope

attribute [blueprint "thm:second-ftap"
  (title := "Second fundamental theorem on a finite space")
  (statement := /-- On a finite probability space with $P\{\omega\} > 0$, a filtration with
  $\mathcal{F}_T$ the full $\sigma$-algebra and an arbitrage-free adapted price, the market is
  complete if and only if there is exactly one equivalent martingale measure. The general
  terminal-information theorem is `thm:second-ftap-converse`. -/)]
  MathFinLib.ftap_two

attribute [blueprint "thm:second-ftap-converse"
  (title := "The second fundamental theorem on a general probability space")
  (statement := /-- For a finite horizon $T$ and an adapted price process in a finite-dimensional
  real inner product space, no arbitrage and completeness hold exactly when the equivalent
  martingale measures induce a unique law on $\mathcal F_T$. The underlying probability
  space can be infinite. The price need not be integrable under the reference measure.
  Uniqueness yields a bounded predictable strategy for every measurable terminal claim. -/)]
  MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM

attribute [blueprint "thm:grid-replication"
  (title := "Replication of terminal claims at the market price on a complete grid")
  (statement := /-- Consider a market with finite reference measure and finitely many
  assets. Suppose the sampled market is complete and there is a pricing measure through
  the last grid date. Every measurable payoff of the terminal asset vector has integrable
  discounted value. A bounded predictable strategy on the grid delivers that discounted
  payoff from its market price. -/)]
  MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim_onGrid

attribute [blueprint "thm:market-ftap"
  (title := "Grid FTAP for a finite reference measure")
  (statement := /-- With finitely many assets and a finite reference measure charging every
  state, joint no arbitrage on a fixed grid is equivalent to the existence of one pricing
  measure for the sampled market. Normalizing the reference measure preserves null sets.
  A pricing measure of the original market rules out joint arbitrage on any grid within
  its horizon. -/)]
  MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite

attribute [blueprint "thm:dmw-ftap"
  (title := "Dalang–Morton–Willinger FTAP on a market trading grid")
  (statement := /-- On a general probability space a market with finitely many assets has
  no arbitrage from joint trading on a fixed grid exactly when its sampled market admits
  a common pricing measure. Dalang–Morton–Willinger applies to the vector of deflated
  asset prices sampled on the grid. Pricing-measure equivalence is on the information
  at the last grid date. -/)]
  MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure

attribute [blueprint "thm:dmw-multi-asset"
  (title := "Dalang–Morton–Willinger for several assets")
  (statement := /-- In discrete time with finitely many dates and a finite-dimensional space of
  assets on a general probability space, with no integrability assumption, there is no
  arbitrage if and only if there is an equivalent martingale measure, whose density with
  respect to the reference measure is bounded (`exists_isEMM_le_smul_of_noArbitrage`). Conditional
  no arbitrage in each period yields a measurable one-period weight by a measurable selection
  of the minimisers of the fibre potentials of the conditional law of the increment
  (`exists_isOnePeriodDensity`), and the weights paste backward. -/)]
  MathFinLib.noArbitrage_iff_exists_isEMM

attribute [blueprint "def:calibrated-martingale-measures"
  (title := "Calibration to a terminal price law")
  (statement := /-- On two dates, a calibrated measure is an equivalent martingale
  measure under which the terminal price has the prescribed law. Finite entropy further
  restricts this set by `klDiv` against the reference probability. -/)]
  MathFinLib.calibratedMartingaleMeasures

attribute [blueprint "def:semistatic-strategy"
  (title := "Two-date semistatic trading")
  (statement := /-- A bounded predictable stock holding is combined with a measurable
  payoff of the terminal stock, bought for its integral under the prescribed terminal law.
  The static payoff is integrable under that law. -/)]
  MathFinLib.SemistaticStrategy.Admissible

attribute [blueprint "thm:semistatic-no-arbitrage"
  (title := "Calibration and the absence of semistatic arbitrage")
  (statement := /-- A calibrated equivalent martingale measure gives expectation zero
  to the gain of an admissible semistatic portfolio. Consequently a semistatic gain that
  is nonnegative almost surely under the reference probability is zero almost surely. -/)]
  MathFinLib.noSemistaticArbitrage_of_calibrated

attribute [blueprint "thm:finite-quoted-ftap"
  (title := "Finite-state FTAP with static quotes")
  (uses := ["thm:first-ftap", "def:emm"])
  (statement := /-- Start with bounded predictable stock trading on a full-support finite
  probability space and allow finite positions in an arbitrary menu of static quotes.
  No arbitrage for the joint gains holds exactly when there exists an equivalent
  martingale measure pricing every quoted payoff. -/)]
  MathFinLib.ftap_finite_quotedGains

attribute [blueprint "thm:finite-semistatic-entropy-ftap"
  (title := "Finite-state semistatic FTAP with a quoted terminal law")
  (uses := ["thm:finite-quoted-ftap",
    "def:calibrated-martingale-measures",
    "def:semistatic-strategy"])
  (statement := /-- In a full-support finite two-date model, no arbitrage among admissible
  semistatic strategies is equivalent to existence of an equivalent martingale measure
  with the prescribed terminal marginal and finite relative entropy. The bounded stock
  holding is predictable, and admissible static payoffs are measurable and integrable
  under the fixed quoted law. -/)]
  MathFinLib.noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite

attribute [blueprint "thm:finite-semistatic-superhedging"
  (title := "Least finite semistatic hedge capital")
  (uses := ["thm:superhedging-duality", "thm:finite-semistatic-entropy-ftap"])
  (statement := /-- Given a calibrated equivalent martingale measure in the finite
  two-date model with full support, the supremum of calibrated valuations is exactly the least capital of
  an admissible semistatic hedge. The minimum hedge capital is attained. -/)]
  MathFinLib.semistaticSuperhedging_isLeast

attribute [blueprint "thm:bounded-semistatic-ftap"
  (title := "Bounded Fatou FTAP with a quoted terminal law")
  (uses := ["def:calibrated-martingale-measures", "thm:first-ftap"])
  (statement := /-- On a general probability space with a two-date adapted essentially
  bounded stock, the Fatou closure of the lower cone of elementary gains and finite
  portfolios of quoted Borel digitals contains no nonzero nonnegative claim iff a
  calibrated equivalent martingale measure exists. -/)]
  MathFinLib.calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators

attribute [blueprint "thm:bounded-semistatic-superhedging"
  (title := "Calibrated valuation and Fatou coverage")
  (uses := ["thm:bounded-semistatic-ftap"])
  (statement := /-- For a bounded stock admitting a calibrated equivalent martingale measure,
  a cash amount bounds all calibrated valuations of a bounded claim iff the net
  liability belongs to the Fatou-completed lower cone of elementary and digital gains. -/)]
  MathFinLib.fatouClosure_sub_const_iff_le_calibrated

attribute [blueprint "thm:finite-semistatic-exponential-duality"
  (title := "Finite semistatic exponential hedge duality")
  (uses := ["thm:finite-semistatic-entropy-ftap", "thm:discrete-exponential-hedge-duality"])
  (statement := /-- With finite full-support states and a calibrated equivalent witness,
  an admissible semistatic strategy minimizes entropic risk for each liability. The
  residual tilt is itself calibrated, and it attains the entropy-penalized dual value. -/)]
  MathFinLib.semistaticExponentialHedge_duality_of_finite

attribute [blueprint "thm:finite-semistatic-indifference-price"
  (title := "Finite calibrated exponential indifference price")
  (uses := ["thm:finite-semistatic-exponential-duality", "thm:exponential-indifference-equation"])
  (statement := /-- In the finite calibrated model the seller's exponential indifference
  price maximizes, over the calibrated equivalent martingale measures, expected liability
  less its relative entropy penalty centered at the calibrated minimum. -/)]
  MathFinLib.exponentialSellerPrice_isGreatest_calibrated

attribute [blueprint "def:dcf-discount-denominator"
  (title := "Discounting at deterministic rates")
  (statement := /-- To discount a payment at date $s$ back to date $t$, divide by the
  product of the one-period gross factors from $t$ through $s-1$. The product is one
  when the dates coincide. Discounting requires nonzero gross factors. -/)]
  MathFinLib.DCF.discountDenom

attribute [blueprint "def:cost-of-capital"
  (title := "Conditional cost of capital")
  (statement := /-- At date $t$, conditional cost of capital is expected next-period payment and ex-payment
  value under the subjective probability measure, divided by the current ex-payment value,
  minus one. The interpretation assumes integrable payoffs and a nonzero current value. -/)]
  MathFinLib.DCF.costOfCapital

attribute [blueprint "thm:dcf-gains-emm"
  (title := "Discounted gains and the one-period pricing equation")
  (uses := ["def:emm"])
  (statement := /-- Given an equivalent probability measure, deterministic positive gross rates, and adapted
  integrable payments and values, discounted cum-dividend gains form a martingale through
  the horizon exactly when the one-period risk-neutral pricing recursion holds at all
  earlier dates. The gains include every discounted payment through date $t$. -/)]
  MathFinLib.DCF.isEMM_discountedGains_iff

attribute [blueprint "thm:dcf-valuation"
  (title := "Finite-horizon discounted cash-flow valuation")
  (uses := ["def:cost-of-capital", "thm:dcf-finite-continuation"])
  (statement := /-- Under the subjective probability measure, deterministic nonzero gross costs of capital,
  the integrability and adaptedness assumptions, and a zero terminal ex-payment value,
  the date-$t$ value is the sum of discounted conditional expected payments. The risk-neutral
  formula uses the same iteration with the risk-free rates and its own pricing recursion. -/)]
  MathFinLib.DCF.valuation_under_subjective_measure

attribute [blueprint "thm:gordon-growth-transversality"
  (title := "Gordon–Shapiro valuation and transversality")
  (uses := ["thm:dcf-finite-continuation"])
  (statement := /-- Under the subjective pricing recursion with constant cost of capital $b$ and constant
  conditional expected cash-flow growth $a$, where $a < b$, $1+a$ is nonnegative and
  $1+b$ is positive, the value equals $CF_t(1+a)/(b-a)$ exactly when the conditional
  expected continuation discounted by $(1+b)^n$ tends to zero almost surely. -/)]
  MathFinLib.DCF.gordon_growth_iff_transversality

attribute [blueprint "thm:valuation-equivalence"
  (title := "Termwise equivalence of subjective and risk-neutral valuation")
  (uses := ["thm:gordon-growth-transversality"])
  (statement := /-- For equivalent measures and the two one-period pricing equations, subjective
  constant-growth assumptions and conditional transversality imply equality of the
  discounted conditional expected payment under the two measures at each future date.
  The stated integrability and rate assumptions apply to the comparison. -/)]
  MathFinLib.DCF.valuation_equivalence_perpetual

attribute [blueprint "thm:product-path-conditioning"
  (title := "Conditional expectation on an independent product path")
  (statement := /-- For independent finite-state coordinates with possibly varying laws, the conditional expectation
  of a payoff known at the next date is the average over the next coordinate with its date-specific
  masses. Specializing to a constant law gives the i.i.d. conditional expectation formula. -/)]
  MathFinLib.condExp_infinitePi_varying_flipFiltration_succ

attribute [blueprint "def:risk-neutral-transversality"
  (title := "Risk-neutral conditional transversality")
  (statement := /-- Under a fixed probability measure, the conditional expectation of the future deflated value
  tends to zero almost surely at each fixed valuation date. -/)]
  MathFinLib.RiskNeutralTransversality

attribute [blueprint "thm:dcf-exit-transversality"
  (title := "Risk-neutral transversality without subjective transversality")
  (uses := ["def:risk-neutral-transversality", "def:dcf-discount-denominator"])
  (statement := /-- There is a countable model with equivalent subjective and pricing laws,
  strictly positive cash flows and values, a subjective cash-flow martingale and the one-period
  recursion at gross rate two under both laws, in which conditional transversality holds under the
  pricing law and fails under the subjective law. -/)]
  MathFinLib.DCF.PositiveDCFExample.exit_counterexample

attribute [blueprint "thm:dcf-constant-cost-counterexample"
  (title := "Risk-neutral transversality in the constant-cost example")
  (uses := ["def:risk-neutral-transversality", "thm:product-path-conditioning"])
  (statement := /-- The firm process in the constant-cost example satisfies risk-neutral conditional transversality
  under the constructed pricing law and the unit account. The companion subjective continuation
  limit fails even though the two constructed product laws are equivalent. -/)]
  MathFinLib.DCF.ConstantCostCounterexample.riskNeutral_transversal

attribute [blueprint "thm:dcf-trinomial-factors"
  (title := "Recombining trinomial cash-flow factors")
  (statement := /-- For each middle factor strictly between zero and one, the explicit upper and lower factors
  are positive and ordered around the middle factor. Their sum with the middle factor is
  three, and their product is the square of the middle factor. -/)]
  MathFinLib.DCF.TrinomialExample.solution_exists

attribute [blueprint "thm:dcf-recombining-cash-flow"
  (title := "Martingale cash flows on a recombining trinomial tree")
  (uses := ["thm:product-path-conditioning", "thm:dcf-trinomial-factors"])
  (statement := /-- For each middle factor strictly between zero and one, the explicit positive factors in the
  trinomial example give a recombining tree and its cash-flow process is a martingale under
  the uniform product law. The martingale proof uses the shared one-step averaging lemma. -/)]
  MathFinLib.DCF.TrinomialExample.recombining_cashFlow_martingale

attribute [blueprint "thm:dcf-ftap"
  (title := "Finite-horizon FTAP for discounted cash flow")
  (uses := ["thm:dmw-multi-asset", "thm:dcf-gains-emm"])
  (statement := /-- For an asset with bounded adapted payments and ex-payment values and deterministic positive
  gross rates, no arbitrage for the discounted cum-dividend gains through the given horizon is
  equivalent to the existence of an equivalent probability measure satisfying the one-period
  risk-neutral pricing recursion. This applies Dalang–Morton–Willinger to the discounted gains. -/)]
  MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral

attribute [blueprint "thm:dcf-finite-continuation"
  (title := "Conditional DCF through a finite cutoff")
  (uses := ["def:dcf-discount-denominator"])
  (statement := /-- The date-$t$ value from the one-period DCF recursion equals the discounted conditional cash
  flows through the cutoff plus the discounted conditional ex-payment value at the cutoff.
  The gross rates are deterministic and nonzero, and the inputs satisfy the stated adaptedness
  and integrability conditions. -/)]
  MathFinLib.DCF.valuationWithContinuation

attribute [blueprint "thm:dcf-ftap-continuation"
  (title := "Discounted cash-flow valuation under a gains martingale measure")
  (uses := ["thm:dcf-gains-emm", "thm:dcf-finite-continuation"])
  (statement := /-- For a given equivalent martingale measure of discounted cum-dividend gains, the value at a
  date up to the horizon equals the discounted conditional cash flows through a cutoff plus the
  discounted conditional ex-payment value at the cutoff. Payments and values are adapted and
  integrable under that measure, and deterministic gross rates are positive. -/)]
  MathFinLib.DCF.valuationWithContinuation_of_isEMM

attribute [blueprint "thm:dcf-ftap-integrable"
  (title := "Finite-horizon DCF under integrable cash flows")
  (uses := ["thm:dcf-gains-emm", "thm:dmw-multi-asset"])
  (statement := /-- For adapted payments and ex-payment values integrable under the reference
  probability, and deterministic positive gross rates, no arbitrage of discounted gains is
  equivalent to an equivalent probability of bounded density under which the one-period
  risk-neutral pricing recursion holds. Bounded density preserves integrability. -/)]
  MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable

attribute [blueprint "thm:dcf-market-price-at"
  (title := "DCF and the conditional market pricing functional")
  (uses := ["thm:dcf-ftap-continuation", "def:pricing-functional"])
  (statement := /-- At a date $t$ up to the cutoff, suppose the market filtration and
  deflator agree with the DCF inputs at that date. If a contract's present value represents
  payments after $t$ through the cutoff plus the discounted cutoff continuation, its
  conditional market value under the gains martingale measure is the ex-payment DCF value. -/)]
  MathFinLib.DCF.priceAt_eq_of_discountedGains

attribute [blueprint "def:ex-dividend-price"
  (title := "Ex-dividend price of a dated claim")
  (uses := ["def:contract-value", "def:pricing-functional"])
  (statement := /-- For integrable remaining cashflows, take the expectation of deflated payments
  due strictly after the date, conditional on information then available, and divide by
  the current deflator. The claim is interpreted
  through its finite list of dated payments on each scenario. -/)]
  MathFinLib.Market.exDividendPriceAt

attribute [blueprint "thm:cashflow-deflated-gains"
  (title := "Deflated gains of a dated claim")
  (uses := ["def:ex-dividend-price"])
  (statement := /-- Suppose total deflated payments are integrable, cumulative deflated
  payments are adapted and integrable, and the valuation measure is sigma-finite on each
  information set. The deflated ex-dividend price plus cumulative deflated payments
  is a martingale. -/)]
  MathFinLib.Market.deflatedGains_martingale

attribute [blueprint "thm:funded-hedge-grid"
  (title := "The funded hedge on a complete grid")
  (uses := ["thm:cashflow-deflated-gains"])
  (statement := /-- Take a pricing measure in a market complete on a trading grid, and a
  fixed-dated contract whose payments fall within the grid, are known when paid and have
  integrable deflated amounts. Some bounded predictable holdings have gains that, added to the
  price, give almost surely at each grid date the deflated ex-dividend price plus the deflated
  payments made. -/)]
  MathFinLib.Market.IsPricingMeasure.exists_predictable_gains_deflatedGains

attribute [blueprint "thm:funded-hedge-cashflows"
  (title := "The funded hedge is the cashflow process")
  (uses := ["thm:admissible-replication", "thm:cashflow-deflated-gains"])
  (statement := /-- In a market with continuous deflated prices up to $T$ and one terminal pricing
  law, take a fixed-dated contract observed and paid by $T$ whose present value is integrable and
  bounded below. Its price plus an admissible gain is at each date up to $T$ the deflated
  ex-dividend price plus the deflated payments made, almost surely under each pricing measure for
  which the payments are integrable and known when paid. -/)]
  MathFinLib.Market.IsPricingMeasure.exists_admissibleGain_deflatedGains

attribute [blueprint "thm:black-scholes-funded-call-strip"
  (title := "The funded hedge of a strip of Black-Scholes calls")
  (uses := ["thm:funded-hedge-cashflows"])
  (statement := /-- In the Black-Scholes market, the sum of the values of finitely many calls with
  positive strikes paying at positive dates up to $T$, plus one admissible gain, is at each date
  almost surely the discounted payments made plus the discounted Black-Scholes value of the calls
  not yet paid. -/)]
  MathFinLib.Contracts.BlackScholes.exists_admissibleGain_callStrip

attribute [blueprint "thm:cashflow-cutoff-recursion"
  (title := "Cutoff valuation of a dated claim")
  (uses := ["thm:cashflow-deflated-gains"])
  (statement := /-- The deflated ex-dividend value at an earlier date equals the
  conditional expectation of the deflated payments after that date through the
  cutoff and the deflated continuation at the cutoff. The analytical assumptions
  are those of the deflated gains martingale. -/)]
  MathFinLib.Market.exDividendPriceAt_recursion

attribute [blueprint "thm:cashflow-price-at-decomposition"
  (title := "Conditional price of the whole cashflow claim")
  (uses := ["def:ex-dividend-price", "def:pricing-functional"])
  (statement := /-- With adapted and integrable cumulative deflated payments and an
  integrable total, the conditional market price of the original contract equals
  its ex-dividend price plus all payments through the valuation date, re-expressed
  at that date. -/)]
  MathFinLib.Market.priceAt_eq_exDividendPriceAt_add_paid

attribute [blueprint "thm:cashflow-stopping-cutoff-recursion"
  (title := "Dated cashflow valuation through a stopping time")
  (uses := ["thm:cashflow-cutoff-recursion"])
  (statement := /-- Under a finite conditional valuation measure and the deflated gains
  hypotheses, consider an earlier finite-grid stopping time and a later bounded
  countably valued stopping time. The deflated ex-dividend value at the earlier
  stopping time is the conditional expectation of the deflated payments over the
  intervening interval and deflated continuation at its end. -/)]
  MathFinLib.Market.exDividendPriceAt_stopping_recursion

attribute [blueprint "thm:cashflow-ex-dividend-numeraire"
  (title := "Change of numéraire for an ex-dividend schedule")
  (uses := ["def:ex-dividend-price", "thm:change-of-numeraire"])
  (statement := /-- For a deterministic-date schedule through a finite cutoff with adapted
  payments integrable after deflating under their corresponding laws, the ex-dividend
  price is unchanged by switching to another positive adapted numéraire with
  deterministic initial value and a martingale density on the cutoff horizon. -/)]
  MathFinLib.Market.exDividendPriceAt_payFlows_withNumeraire

attribute [blueprint "thm:dcf-schedule-ex-dividend"
  (title := "A DCF schedule with continuation as a market claim")
  (uses := ["thm:cashflow-deflated-gains", "thm:dcf-market-price-at"])
  (statement := /-- Take a finite DCF schedule with a continuation paid at the cutoff, each amount
  integrable and observed by its payment date, and a market whose deflators are the DCF discount
  factors and whose information before the cutoff is the DCF information. Under a pricing measure
  of the market making the stopped discounted gains a martingale, the ex-dividend price of the
  schedule before the cutoff is the DCF value and its deflated gains are the discounted
  gains. -/)]
  MathFinLib.DCF.dynamicValue_payFlows_withContinuation

attribute [blueprint "thm:dcf-hedge-account"
  (title := "The DCF value is what the hedge account holds")
  (uses := ["thm:funded-hedge-grid", "thm:dcf-schedule-ex-dividend"])
  (statement := /-- Take a finite DCF schedule with a continuation paid at the cutoff, and a
  pricing measure in a market complete on the integer dates to the cutoff. Suppose the market's
  deflators are the DCF discount factors, its information before the cutoff is the DCF
  information, the payments are integrable and known when paid, and the DCF discounted gains are a
  martingale to the cutoff. Then some bounded predictable holdings have gains that, added to the
  price of the schedule, equal the DCF discounted gains almost surely at every date before the
  cutoff. -/)]
  MathFinLib.DCF.exists_predictable_gains_discountedGains

attribute [blueprint "thm:dcf-deflated-transversality"
  (uses := ["def:risk-neutral-transversality", "thm:dcf-finite-continuation"])
  (title := "Fixed-measure DCF uniqueness under transversality")
  (statement := /-- For a given probability measure, cash-flow process and nonzero deflator, two adapted integrable
  deflated values that satisfy the pricing recursion and have vanishing conditional expected
  deflated continuation agree almost surely at every valuation date. -/)]
  MathFinLib.riskNeutral_value_unique

attribute [blueprint "thm:dcf-transversality-uniform-integrability"
  (title := "Uniform integrability and subjective conditional transversality")
  (uses := ["def:risk-neutral-transversality", "thm:dcf-finite-continuation"])
  (statement := /-- Assume absolute continuity of the subjective law relative to the
  pricing law. A nonnegative subjective deflated value is dominated by an integrable
  pricing-law sequence that satisfies conditional transversality. In the subjective
  supermartingale class, subjective conditional transversality is equivalent to uniform
  integrability of the subjective deflated values. Ordered positive discount accounts
  for one nonnegative firm value give the required comparison. -/)]
  MathFinLib.DCF.subjective_transversality_iff_unifIntegrable

attribute [blueprint "def:dcf-fundamental-deflated-value"
  (title := "Fundamental deflated cashflow value")
  (uses := ["thm:dcf-finite-continuation"])
  (statement := /-- Take the supremum of the finite sums of conditionally valued deflated
  future payments, with the cutoff ranging over the natural numbers. -/)]
  MathFinLib.DCF.fundamentalDeflatedValue

attribute [blueprint "thm:dcf-fundamental-limit"
  (title := "The conditional cashflow sums converge to fundamental value")
  (uses := ["def:dcf-fundamental-deflated-value", "thm:dcf-finite-continuation"])
  (statement := /-- For nonnegative integrable deflated payouts that admit a nonnegative
  adapted integrable solution of the deflated pricing recursion, the partial sums converge
  almost surely at each valuation date to the fundamental value. -/)]
  MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_partialDeflatedValue

attribute [blueprint "thm:dcf-fundamental-recursion"
  (title := "Fundamental value satisfies the deflated pricing recursion")
  (uses := ["thm:dcf-fundamental-limit"])
  (statement := /-- Suppose nonnegative integrable deflated payouts admit a nonnegative
  adapted integrable solution of the deflated pricing recursion. The fundamental value
  is itself such a solution. -/)]
  MathFinLib.DCF.NonnegativeDeflatedValuation.fundamental

attribute [blueprint "thm:dcf-fundamental-residual"
  (title := "The residual of a deflated firm value is a nonnegative martingale")
  (uses := ["thm:dcf-fundamental-recursion"])
  (statement := /-- For nonnegative integrable deflated payouts and a nonnegative adapted
  integrable solution of the deflated pricing recursion, the difference between this
  solution and the fundamental value is a nonnegative martingale. -/)]
  MathFinLib.DCF.NonnegativeDeflatedValuation.residual_martingale

attribute [blueprint "thm:dcf-fundamental-continuation"
  (title := "The residual is the limit of expected continuation")
  (uses := ["def:dcf-fundamental-deflated-value", "thm:dcf-finite-continuation"])
  (statement := /-- For nonnegative integrable payouts and an admitted nonnegative
  deflated value, the conditional expectations of the future deflated values at each
  fixed date converge almost surely to the residual at that date. -/)]
  MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_continuation

attribute [blueprint "thm:dcf-adjusted-continuation"
  (title := "Value as a price-dividend ratio plus the discounted continuation")
  (uses := ["thm:dcf-fundamental-continuation", "thm:dcf-fundamental-limit",
    "thm:gordon-growth-transversality", "def:dcf-discount-denominator"])
  (statement := /-- For a nonnegative solution of the pricing recursion at positive deterministic
  gross rates, with deterministic cash-flow growth and a convergent multiplier, the value is the
  multiplier times the current cash flow plus the limit of its discounted expected future
  values. -/)]
  MathFinLib.DCF.value_eq_ratio_add_continuationValue

attribute [blueprint "thm:dcf-miles-ezzell-continuation"
  (title := "The Miles–Ezzell correction on the discounted continuation")
  (uses := ["thm:dcf-adjusted-continuation", "thm:dcf-fundamental-residual", "def:cost-of-capital"])
  (statement := /-- Let a nonnegative levered value satisfy the pricing recursion at the
  tax-adjusted rates, and let the nonnegative unlevered cash flows grow deterministically under
  the pricing law with a convergent value multiplier. Assume also the change of measure for the
  next cash flow. The weighted average cost of capital is then almost surely the Miles–Ezzell rate
  plus a correction computed from the discounted continuation of the levered value. The
  continuation is not assumed to vanish. -/)]
  MathFinLib.DCF.milesEzzell_residual_continuationValue

attribute [blueprint "thm:dcf-fundamental-transversality"
  (title := "Transversality selects the fundamental value")
  (uses := ["thm:dcf-fundamental-continuation", "thm:dcf-deflated-transversality"])
  (statement := /-- With nonnegative integrable payouts, an admitted nonnegative deflated
  value satisfies conditional transversality if and only if it agrees almost surely with
  the fundamental value at each date. -/)]
  MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_iff

attribute [blueprint "thm:dcf-risk-free-debt-interest"
  (title := "Interest on default-free refinanced debt")
  (uses := ["thm:dcf-gains-emm"])
  (statement := /-- Suppose the debt cash flow plus the new debt value equals the previous
  debt balance plus interest known at the borrowing date. If the discounted debt gains
  are a martingale under the given equivalent probability, interest equals the risk-free
  rate times the previous debt balance almost surely. Payments and debt values are adapted
  and integrable, and the deterministic gross risk-free rates are positive. -/)]
  MathFinLib.DCF.debtInterest_eq_of_isEMM

attribute [blueprint "thm:dcf-miles-ezzell"
  (title := "The Miles–Ezzell WACC adjustment")
  (uses := ["thm:dcf-finite-continuation", "def:cost-of-capital"])
  (statement := /-- In the finite default-free model with equal pretax operating cash flows,
  a constant income-tax rate and deductible interest, suppose both firm values satisfy
  their pricing recursions under one equivalent probability and have zero terminal values.
  Under deterministic market-value debt ratios, deterministic conditional growth of
  unlevered after-tax cash flows and the stated nonvanishing conditions, the unlevered
  cost of capital determines WACC by the Miles–Ezzell adjustment. The Lean declaration
  gives the forward implication. -/)]
  MathFinLib.DCF.milesEzzell_from_unlevered

attribute [blueprint "def:state-price-pricing"
  (title := "Pricing by state prices")
  (statement := /-- The linear functional of Arrow–Debreu state prices $q$ on a finite set of
  states: a claim paying $X_i$ in state $i$ is worth $\sum_i q_i X_i$. On a finite sample space
  the market price of a payment is this functional at the state prices
  $q_\omega = (N_0/N_t)(\omega)\,Q\{\omega\}$ (`Market.price_pay_eq_statePricePricing`). -/)]
  MathFinLib.statePricePricing

attribute [blueprint "def:super-replication"
  (title := "Super-replication on finitely many states")
  (statement := /-- The cost $x$ and the portfolio $\theta$ super-replicate a claim $Y$ when $Y \le
  x + \sum_m \theta_m z_m$ in every state, where $z_m$ is the excess return of asset $m$. -/)]
  MathFinLib.SuperReplicates

-- ===== valuation/trees: Trees =====

attribute [blueprint "def:coin-flip-measure"
  (title := "The coin-flip path law")
  (statement := /-- The law of independent Bernoulli$(q)$ coin flips on the path space
  $\{0,1\}^{\mathbb N}$, the infinite product of Bernoulli$(q)$ measures: the probability space
  of the binomial tree. -/)]
  MathFinLib.coinFlipMeasure

attribute [blueprint "def:robust-binomial-model"
  (title := "The robust binomial model")
  (statement := /-- In step $t+1$ the stock moves by a factor $Y_{t+1}$, which equals $u$ with
  probability $p$ and $d$ with probability $1-p$. Only intervals for $u$, $d$ and $p$ are given, and
  they may depend on the history (Blanchard and Carassus). The one-step priors are the convex
  combinations of these laws. A law up to time $T$ is a composition of universally measurable
  kernels of one-step priors, and the set of these laws is convex (`convex_laws`). -/)]
  MathFinLib.RobustBinomialModel.laws

attribute [blueprint "thm:binomial-law-in-robust-model"
  (title := "The classical binomial law is a law of the robust model")
  (uses := ["def:robust-binomial-model", "def:coin-flip-measure"])
  (statement := /-- Fix an up move, a down move and a probability $q$ inside the box at every
  history. Then i.i.d. Bernoulli$(q)$ coin flips, with the up move on heads and the down move on
  tails, give a law of the robust binomial model for every horizon. The proof uses that the history
  up to time $t$ is independent of flip $t+1$. -/)]
  MathFinLib.RobustBinomialModel.map_coinHistory_mem_laws

attribute [blueprint "thm:universally-measurable-section"
  (title := "Jankov–von Neumann: a universally measurable section")
  (statement := /-- A Borel map $Y : X \to Z$ between standard Borel spaces, with $X$ nonempty, has
  a right inverse on its range that is measurable from the universally measurable subsets of $Z$.
  The proof chooses a point over $z$ digit by digit in the Baire space; analytic sets describe the
  choices, and analytic sets are universally measurable. -/)]
  MathFinLib.exists_universallyMeasurable_section

attribute [blueprint "thm:nondominated-linfty-duality"
  (title := "The duality l(L^∞) = E' and atomic laws")
  (statement := /-- Let $\mathcal Q$ be a set of finite measures on a space with measurable
  singletons, all of which give full mass to the points charged by some member, and let $E$ be the
  span of the signed measures dominated by a member. Every bounded linear functional on $E$ is $\mu
  \mapsto \int h\,d\mu$ for a bounded measurable $h$, on some extension of the σ-algebra, if and
  only if every member of $\mathcal Q$ is purely atomic. The completion for $\mathcal Q$ is then
  such an extension. -/)]
  MathFinLib.hasLInftyDuality_tfae

attribute [blueprint "thm:robust-binomial-duality"
  (title := "Quasi-sure duality for the robust multi-period binomial model")
  (uses := ["def:robust-binomial-model", "thm:nondominated-linfty-duality",
    "thm:universally-measurable-section"])
  (statement := /-- Let the outcome spaces be standard Borel. For every horizon $T$, the duality
  $l(L^\infty) = E'$ holds for the laws of the robust binomial model on some extension of the Borel
  σ-algebra if and only if each factor that the box allows at a reachable history is taken at
  countably many outcomes only. It then holds on the completion for the laws; injective factor maps
  are such a case. On the Borel σ-algebra, and on every extension inside the universal completion,
  the duality needs in addition a box with one up move and one down move at every reachable history
  (`hasLInftyDuality_iff_of_le_universalCompletion`). This is MF-OP-014, a question of Cuchiero,
  Klein, Köstenberger and Schmidt, who take the factor maps bijective. There the answer is yes on
  the completion; the failure on every extension concerns maps that are not injective. -/)]
  MathFinLib.RobustBinomialModel.hasLInftyDuality_tfae

attribute [blueprint "thm:coin-flip-markov"
  (title := "The coin-flip law is a Markov chain's path law")
  (statement := /-- The infinite product of Bernoulli$(q)$ measures on $\{0,1\}^{\mathbb N}$ is the
  Ionescu–Tulcea path law of the Markov chain on $\{0,1\}$ whose initial law and every
  transition row are Bernoulli$(q)$. The equality follows from uniqueness of the projective
  limit and the constant-kernel trajectory construction of the product measure. -/)]
  MathFinLib.coinFlipMeasure_eq_markovPathMeasure

attribute [blueprint "thm:binomial-representation"
  (title := "Martingale representation in the binomial model")
  (statement := /-- On the binomial tree every martingale is the discrete stochastic integral
  of a *predictable* hedge: $H = \Delta M/\Delta S$, fixed before the flip — completeness, the
  second pillar of the FTAP. The martingale is Mathlib's, for the natural filtration of the
  flips; the conditional expectation is the node average, so the proof is the one-period delta
  hedge, telescoped. Equivalently, under $0 < d < e^r < u$ and $S_0 \ne 0$, every payoff has a
  predictable strategy whose martingale transform against the discounted spot, added to the
  tree price, is the discounted payoff on every path (`binomialPrice_replication`). -/)]
  MathFinLib.binomial_martingale_representation

attribute [blueprint "thm:binomial-barrier-reflection"
  (title := "Binomial barrier prices via reflection")
  (statement := /-- On the symmetric binomial walk (every path of weight $2^{-n}$, the law
  `coinFlipMeasure (1/2)` of the flips), for a barrier $a > 0$ and any payoff $g$ of the terminal
  position $S_n$, the up-and-in price is
  $E[g(S_n);\max \ge a] = E[g(S_n); S_n \ge a] + E[g(2a - S_n); S_n > a]$: the paths that end
  at or above $a$ touch it (discrete intermediate value), and those that touch it and end below
  are reflected at the first hit onto the paths ending above (André's reflection). The up-and-out
  price is the vanilla price less this, and the running maximum has
  $P(\max \ge a) = 2P(S_n > a) + P(S_n = a)$. The prices are expectations under the symmetric
  flip law of a payoff of the walk's position; `thm:binomial-knock-in-market` reads them as the
  binomial market's price of the knock-in contract. -/)]
  MathFinLib.binomial_upAndIn_reflection

attribute [blueprint "thm:binomial-knock-in-market"
  (title := "The binomial market prices the knock-in by reflection")
  (statement := /-- In the binomial market with $u > 1$, $d = u^{-1}$, $S_0 > 0$ and step
  $h > 0$, the spot after $k$ steps is $S_0u^{W_k}$, $W$ the $\pm1$ walk of the flips. When the
  risk-neutral up-probability is $1/2$ the symmetric coin flips are a pricing measure, and the
  market price under them of the up-and-in knock-in on a payoff $f$ of the spot at $T = nh$, with
  barrier $S_0u^a$ ($a > 0$) watched at the dates $0, h, \dots, nh$, is
  $e^{-\rho n}(E[g(W_n); W_n \ge a] + E[g(2a - W_n); W_n > a])$, $g(j)$ the payoff at the spot
  $S_0u^j$: the reflection formula, as `Market.price` of a contract of the payoff language. -/)]
  MathFinLib.Contracts.Binomial.price_upAndIn_market

attribute [blueprint "thm:crr-bs-convergence"
  (title := "Cox–Ross–Rubinstein convergence to Black–Scholes")
  (statement := /-- When every $n$-step tree is arbitrage-free, the binomial call price
  converges to the Black–Scholes closed form $S_0\Phi(d_1) - Ke^{-rT}\Phi(d_2)$: charFun →
  Lévy continuity → weak convergence, with put–call parity lifting the (bounded) put's
  convergence to the call. -/)]
  MathFinLib.binomialPrice_call_tendsto_bs_closed

attribute [blueprint "thm:crr-bs-call-rate"
  (title := "An explicit inverse-step error bound for the CRR European call")
  (statement := /-- For positive spot, strike, volatility and maturity and any real interest
  rate, the actual recursive CRR call price differs from its closed Black--Scholes value
  by an explicit constant divided by the step count once the explicit cutoff holds. -/)]
  MathFinLib.abs_binomialPrice_call_sub_bs_le_inverse_steps

attribute [blueprint "thm:crr-market-call-limit"
  (title := "The CRR market call price converges to the Black–Scholes price")
  (statement := /-- For positive spot, strike, volatility and maturity, under any sequence of
  measures that price the CRR markets for all sufficiently large step counts, the market prices
  of the European call converge to its canonical Black–Scholes price `bsCallPrice`. The
  interest rate may be any real number. -/)]
  MathFinLib.Contracts.Binomial.tendsto_crr_price_europeanCall

attribute [blueprint "thm:crr-path-limit"
  (title := "The path of the binomial tree converges to geometric Brownian motion")
  (uses := ["thm:donsker-invariance"])
  (statement := /-- For $\sigma, T > 0$ and any real interest rate $r$, the log-return of the
  Cox–Ross–Rubinstein tree with $n$ steps over $[0,T]$, linearly interpolated, converges in law in
  the space of continuous paths to $\sigma W_t + (r - \sigma^2/2)t$, with a Brownian motion $W$.
  The moves are independent and have for all large $n$ the risk-neutral probability. In the tree
  of two assets the limit is a pair of such processes. The correlation of the two moves in one step
  is that of the two Brownian motions (`tendstoInDistribution_twoAsset_logSpot`). -/)]
  MathFinLib.tendstoInDistribution_crr_logSpot

attribute [blueprint "thm:crr-one-touch-limit"
  (title := "The tree prices of a one-touch converge to its Black–Scholes price")
  (uses := ["thm:crr-path-limit", "thm:barrier-image-payoff", "def:pricing-measure"])
  (statement := /-- Let $0 < S_0 < H$, $\sigma, T > 0$ and $r$ real. The one-touch pays one unit
  at $T$ if the spot has reached $H$; the tree with $n$ steps watches the barrier at its $n + 1$
  dates, the Black–Scholes market at all times of $[0,T]$. Under pricing measures of the trees for
  all large $n$ and any pricing measure of the Black–Scholes market up to a horizon at or after
  $T$, the market prices in the trees converge to the market price in the Black–Scholes market. In
  closed form the limit is $e^{-rT}(\Phi(d_2(S_0,H)) + (H/S_0)^{2\mu}\,\Phi(-d_2(H^2/S_0,H)))$
  with $\mu = (r - \sigma^2/2)/\sigma^2$ (`tendsto_crr_price_oneTouch`). The barrier lies above
  the spot; no rate of convergence is proved. -/)]
  MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch_blackScholes

attribute [blueprint "thm:trinomial-moment-matching"
  (title := "Trinomial lattice step as a pricing measure")
  (uses := ["def:pricing-measure"])
  (statement := /-- The one-step trinomial weights `trinomialProbDown/Mid/Up`, the unique solution
  of the mass, mean and second-moment equations about the central node (`trinomialProb_unique`).
  When all three are positive they form a probability law on the three children, and that law is a
  pricing measure of the one-date market whose asset takes the values `c e^{-dx}, c, c e^{dx}` if
  the lattice's exponential moment equals the money-market growth of the quote,
  `E[X] = s_0 e^{r\tau}` (`isPricingMeasure_trinomialLaw`); conversely, for $\tau > 0$, a pricing
  trinomial law has that exponential moment (`trinomial_exp_moment_of_isPricingMeasure`). One step
  only: no multi-period tree and no prices of path-dependent claims are claimed. -/)]
  MathFinLib.isPricingMeasure_trinomialLaw

attribute [blueprint "thm:willow-tree-brownian-covariance"
  (title := "The willow tree reproduces Brownian covariance")
  (uses := ["def:brownian-motion"])
  (statement := /-- A willow tree is a Markov chain on a fixed node set whose transition matrices
  satisfy Curran's row constraints: stochasticity and the two conditional moments of a standardized
  Brownian pair with correlation $\beta_k = \sqrt{t_k/t_{k+1}}$. Started at a marginal of unit mass
  and unit second moment, the scaled chain $X_k = \sqrt{t_k} Z_k$ has second moment
  $E[W_{t_k}^2]$ (`willowScaled_secondMoment_eq_integral_sq`) and cross moment
  $E[X_k X_{k+1}] = E[W_{t_k} W_{t_{k+1}}]$ for a pre-Brownian motion $W$
  (`willowScaled_crossMoment_eq_integral_mul`), with $\beta_k$ tied to the grid. Only these first two moments of the
  chain are matched; the linear program that finds admissible matrices and the prices computed on
  the lattice are not part of the claim. -/)]
  MathFinLib.willowScaled_crossMoment_eq_integral_mul

attribute [blueprint "thm:quotes-market-realisation"
  (title := "Arbitrage-free call quotes are the prices of a market")
  (uses := ["thm:smile-no-arbitrage"])
  (statement := /-- Finitely many call-price quotes at increasing strikes $0 = K_0 < \dots < K_n$,
  with $C_0 = 1$, $C_n = 0$, non-increasing, with non-decreasing secant slopes, and above the
  intrinsic value $(1-K_i)^+$, are the call prices at maturity one of a market with unit
  numéraire, a nonnegative asset of forward one and a pricing measure. The piecewise-linear
  interpolant, continued by $0$ beyond $K_n$, is a normalised call price function, and Roper's
  converse realises it. -/)]
  MathFinLib.exists_market_of_isArbitrageFreeQuotes

attribute [blueprint "def:crr-risk-neutral-probability"
  (title := "Risk-neutral probability of the binomial tree")
  (statement := /-- The up-probability $q = (e^r - d)/(u - d)$ of a binomial tree with up and
  down factors $u$ and $d$ and one-period interest rate $r$. Under no arbitrage, $0 < d < e^r < u$,
  it lies in $(0, 1)$ (`crrUpProb_mem_Ioo`). -/)]
  MathFinLib.crrUpProb

attribute [blueprint "def:reflected-walk"
  (title := "The reflected walk")
  (statement := /-- The map on paths of $n$ coin flips that reverses every flip after the walk first
  reaches the level $a$, and leaves a path that never reaches $a$ unchanged. It is the bijection
  behind the reflection principle for the walk. -/)]
  MathFinLib.reflectAtFirstHit

attribute [blueprint "def:binomial-density"
  (title := "Density of one change of coin")
  (statement := /-- The Radon--Nikodym derivative of a coin with success probability $q$ with
  respect to one with probability $p$: $q/p$ on success and $(1-q)/(1-p)$ on failure. -/)]
  MathFinLib.binomialRN

attribute [blueprint "thm:binomial-girsanov"
  (title := "Girsanov on the binomial tree")
  (statement := /-- For $0 < p < 1$ and $0 \le q \le 1$, the law of $n$ independent flips with
  probability $q$ is their law with probability $p$ times the density $\prod_i Z(x_i)$, where $Z$ is
  the density of one flip. -/)]
  MathFinLib.map_flips_coinFlipMeasure_eq_withDensity

-- ===== valuation/diffusions: Black–Scholes and Bachelier =====

attribute [blueprint "thm:esscher-tilt"
  (title := "Esscher transform of a Gaussian")
  (statement := /-- Tilting the physical Gaussian by an exponential density yields an
  equivalent probability measure with shifted mean — static Girsanov, constructed, not
  assumed. -/)]
  MathFinLib.hasLaw_esscher_tilt

attribute [blueprint "thm:market-completeness"
  (title := "Brownian market: the superreplication price is the market price")
  (statement := /-- In a market on the Brownian information $\mathcal{F}^B$ for which the reference
  measure $\mu$ is a pricing measure up to $T$, every measure $Q \ll \mu$ that prices the
  traded gains at zero is a pricing measure, and a contract whose deflated present value is
  square-integrable and known at $T$ has under $Q$ its superreplication price — the least initial
  wealth from which an Itô-integrable strategy in the driver $B$ dominates it — as its market
  price. The underlying fact is the representation theorem: every square-integrable
  $\mathcal{F}^B_T$-claim is replicated from initial wealth $E_\mu[H]$ by a unique predictable
  $L^2$ integrand (`exists_replicating_strategy`). The traded gain is the integral against $B$
  itself; the integral against a general price is not used here. In the Bachelier market
  `Bachelier.superReplicationPrice_europeanCall` is the instance for the call. -/)]
  MathFinLib.Market.superReplicationPrice_eq_price

attribute [blueprint "def:gbm"
  (title := "Geometric Brownian motion")
  (statement := /-- The model map of the Black–Scholes market along a Brownian path $B$: the
  asset at time $u$ is $S_u = S_0 \exp((r - \tfrac12\sigma^2)u + \sigma B_u)$, the GBM value
  function $S(t,x) = S_0 \exp((r - \tfrac12\sigma^2)t + \sigma x)$ at $x = B_u$
  (`pathAssets_eq_gbmValue`). It is the asset of `BlackScholes.market`, with the physical drift
  in the place of $r$. -/)]
  MathFinLib.Contracts.BlackScholes.pathAssets

attribute [blueprint "def:bs-call-price"
  (title := "Canonical Black–Scholes call price")
  (statement := /-- The value of the European call on a standard normal sample $Z$ is
  $e^{-r\tau} E[(S\exp((r-\sigma^2/2)\tau+\sigma\sqrt{\tau} Z)-K)^+]$ for
  $\tau\ge 0$. At zero maturity it is $(S-K)^+$ and at zero volatility it is the
  discounted forward payoff. Positive spot, strike, volatility and maturity give the
  closed form (`bsCallPrice_eq_formula`). Real maturities in the definition are
  truncated at zero. -/)]
  MathFinLib.bsCallPrice

attribute [blueprint "thm:bs-call"
  (title := "The Black–Scholes price of a call in the Black–Scholes market")
  (statement := /-- In the Black–Scholes market of a pre-Brownian motion $W$ with $S_0, K, \sigma,
  T > 0$, the European call struck at $K$ with maturity $T$ is worth $S_0\Phi(d_1) -
  Ke^{-rT}\Phi(d_2)$ under the Girsanov pricing measure of the market price of risk
  $\theta = (m - r)/\sigma$ at any horizon $H \ge T$, whatever the physical drift $m$. The
  computation is the canonical call value (`price_europeanCall_eq_bsCallPrice`)
  evaluated by `bsCallPrice_eq_formula`. -/)]
  MathFinLib.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure

attribute [blueprint "thm:binary-barrier-prices"
  (title := "The Rubinstein–Reiner binary barrier formulas are prices")
  (uses := ["thm:barrier-image-payoff", "def:pricing-measure"])
  (statement := /-- In the Black–Scholes market of a Brownian motion all of whose paths are continuous,
  let the asset have the dividend yield $q$, let the barrier $H > 0$ lie at or beyond the spot $S > 0$,
  and let the strike, $\sigma$ and $T$ be positive. Take a natural $n$ and any pricing measure up to a
  horizon at or after $T$. The binary barrier option that pays $S_T^n$ at $T$ in the money, down or up,
  in or out, call or put, monitored over the whole life, is worth
  $e^{-rT} S^n e^{(n(r-q) + n(n-1)\sigma^2/2)T}\,\alpha(\mu + n)$. Here
  $\mu = (r - q - \sigma^2/2)/\sigma^2$, and $\alpha$ is the entry of the Rubinstein–Reiner table for
  the order of strike and barrier. The cases $n = 0$ and $n = 1$ are the cash-or-nothing and the
  asset-or-nothing option, and two entries give the call or put with the same barrier
  (`price_exDividend_barrierOption_of_isPricingMeasure`). -/)]
  MathFinLib.price_exDividend_binaryBarrier_of_isPricingMeasure

attribute [blueprint "thm:partial-barrier-call-price"
  (title := "The Heynen–Kat partial-time barrier formula is a price")
  (uses := ["thm:barrier-image-payoff", "def:pricing-measure"])
  (statement := /-- In the same market, with the dividend yield $q$, let the barrier $H > 0$ lie at or
  beyond the spot, below or above it, and let the strike be positive. The call that is knocked out when
  the asset reaches $H$ during $[0, t_1]$, $0 < t_1 \le T$, is worth the Heynen–Kat expression at the
  carry $r - q$ under every pricing measure up to a horizon at or after $T$. The put with that window
  and the knock-ins have closed forms too
  (`price_exDividend_barrierOption_knockOut_of_isPricingMeasure`,
  `price_exDividend_barrierOption_knockIn_of_isPricingMeasure`). Windows that begin after the start of
  the life are not covered. -/)]
  MathFinLib.Contracts.BlackScholes.price_exDividend_partialBarrierCall_of_isPricingMeasure

attribute [blueprint "thm:forward-start-call"
  (title := "The forward-start call in the Black–Scholes market")
  (statement := /-- In the Black–Scholes market of a pre-Brownian motion $W$ with $S_0, \alpha,
  \sigma > 0$ and a reset date $0 < t_1 < T$, the call whose strike is set at $t_1$ as the
  multiple $\alpha$ of the then-observed price, paying $(S_T - \alpha S_{t_1})^+$ at $T$, is
  worth $S_0 \cdot bsCallFormula(\alpha, r, \sigma, 1, T - t_1)$ under the Girsanov pricing measure of the
  market price of risk $\theta = (m - r)/\sigma$, whatever the physical drift $m$, at any
  horizon $H \ge T$: Rubinstein's
  factorization, at zero dividend yield. The ratio $S_T/S_{t_1}$ is a function of the Brownian
  increment $B_T - B_{t_1}$, independent of $\mathcal{F}_{t_1}$, so the expectation of the product
  splits
  (`condExp_mul_of_indep`); the frozen leg contributes the martingale mean and the ratio leg is
  the call price on a unit spot (`bsCallFormula`, via `integral_bsCall_payoff_eq_bsCallFormula`). -/)]
  MathFinLib.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure

attribute [blueprint "thm:asian-price-bounds"
  (title := "Arithmetic average-strike call under Black–Scholes")
  (uses := ["def:gbm"])
  (statement := /-- In the Black–Scholes market at drift $r$ with positive spot and volatility,
  let $X = S_T - A$ for the arithmetic mean $A$ on a finite fixing schedule up to $T$ with at
  least one fixing before maturity. For the standardized Brownian contrast $Z$ with these same
  weights, the signed exponential regression $g(Z)$ crosses zero once as a function of $Z$.
  The discounted expectation of $g(Z)^+$ in closed form is a lower bound on the contract price.
  Twice the gap is at most $e^{-rT} \, E|X - g(Z)|$. -/)]
  MathFinLib.Contracts.BlackScholes.averageStrike_price_bounds

attribute [blueprint "thm:asian-one-fixing"
  (title := "One fixing gives the forward-start price")
  (uses := ["thm:forward-start-call", "thm:asian-price-bounds"])
  (statement := /-- With one fixing at $0 < t < T$, the conditioning bound equals the
  Black–Scholes market price of the contract paying $(S_T - S_t)^+$, at drift $r$ with
  positive spot and volatility. -/)]
  MathFinLib.Contracts.BlackScholes.averageStrike_price_one_fixing

attribute [blueprint "thm:implied-vol-existence"
  (title := "Implied volatility for every arbitrage-free price")
  (statement := /-- For $S, K, T > 0$, every call price $C$ in the open no-arbitrage range
  $(S - Ke^{-rT})^+ < C < S$ has an implied volatility: a unique $\sigma > 0$ with
  $V(K, r, \sigma, S, T) = C$ (`exists_impliedVol_of_lt`, packaged as the function
  `impliedVol` with its defining equation `impliedVol_defining_eq`). What removes the
  reference-volatility hypothesis of the earlier existence result is the
  $\sigma \to 0^+$ limit $V \to (S - Ke^{-rT})^+$ (`tendsto_bsCallFormula_sigma_zero`). Companion
  result, a separate theorem not part of the tagged statement: at an interior threshold of
  the price against $C$ the bisection estimates converge to that threshold, which prices the
  option (`bsCallFormula_bisect_threshold_root`). The bracketed iteration with a Newton proposal is the
  separate node `thm:implied-vol-newton`. -/)]
  MathFinLib.exists_impliedVol_of_lt

attribute [blueprint "thm:implied-vol-newton"
  (title := "Bracketed iteration with a Newton proposal: enclosure and bisection rate")
  (uses := ["thm:implied-vol-existence"])
  (statement := /-- For $S, K, T > 0$ and a volatility bracket $0 < \sigma_{lo} < \sigma_{hi}$ with
  $V(\sigma_{lo}) < C \le V(\sigma_{hi})$, an iteration that splits the bracket at a proposed
  point, replaces a proposal outside the open bracket by the midpoint and then takes one bisection
  step keeps every bracket inside $[\sigma_{lo}, \sigma_{hi}]$ and around the unique positive
  volatility pricing to $C$, at least halves the bracket at every step, and has iterates
  converging to that volatility, within $(\sigma_{hi} - \sigma_{lo})/2^n$ after $n$ steps. This
  holds for any proposal (`bsCallFormula_safeguarded_tendsto_root`, which also gives the per-step halving);
  the tagged statement is the case where the proposal is the Newton step of $V - C$ from the
  bracket midpoint with the vega as derivative, and it gives the width bound, the iterates'
  convergence and the limit `impliedVol`. The guarantee is that of bisection: the local
  quadratic rate of Newton's method is not derived for the iteration. -/)]
  MathFinLib.impliedVol_safeguardedNewton_converges

attribute [blueprint "thm:bs-greeks"
  (title := "The Black–Scholes Greeks")
  (statement := /-- For positive spot, strike, volatility and time to maturity, the canonical call
  price has delta $\Phi(d_1)$, and gamma, theta, vega $S\varphi(d_1)\sqrt\tau$ and rho $K\tau
  e^{-r\tau}\Phi(d_2)$ are its derivatives in the named variable; the put has the matching
  sensitivities, and `PriceGreeks` also gives the strike derivatives and second-order mixed
  partials. The declaration tagged here is the delta. -/)]
  MathFinLib.hasDerivAt_bsCallPrice_S

attribute [blueprint "thm:bs-pde"
  (title := "The Black–Scholes formula solves the Black–Scholes equation")
  (statement := /-- The closed-form price satisfies $\theta + rS\delta +
  \tfrac12\sigma^2S^2\gamma - rV = 0$, verified through the Greeks and `bs_identity`. It is a
  statement about the closed form `bsCallFormula`, not about the price of a contract under a model. The
  same equation is derived independently of Itô from the heat-kernel representation
  (`bsCallFormula_satisfies_bs_pde_via_feynmanKac`), and the discounted price read along the Brownian
  state solves the backward heat equation (`discountedCallBrownian_heat_equation`); that
  $f(t,B_t)$ is then a local martingale is not proved. -/)]
  MathFinLib.bs_pde_holds

attribute [blueprint "thm:margrabe"
  (title := "Margrabe's exchange option formula")
  (statement := /-- For two geometric Brownian motions with correlated Gaussian drivers, the
  discounted expected exchange payoff $\mathbb E[e^{-rT}(S^1_T - S^2_T)^+]$ equals Margrabe's
  price: a Black–Scholes call on the ratio at effective volatility $\sqrt{\sigma_1^2 +
  \sigma_2^2 - 2\rho\sigma_1\sigma_2}$, by splitting off an independent residual. -/)]
  MathFinLib.margrabe_exchange_price

attribute [blueprint "thm:margrabe-numeraire"
  (title := "Margrabe's formula under the $S^2$-numéraire measure")
  (uses := ["thm:margrabe", "thm:change-of-numeraire"])
  (statement := /-- In the two-asset Black–Scholes model of `thm:margrabe`, let $Q^{(2)}$ be the
  numéraire measure of the second asset against the bank account, with density
  $S^2_T/(S^2_0e^{rT})$ with respect to $P$. It is an equivalent probability measure and
  $S^2_0\,E^{Q^{(2)}}[(S^1_T/S^2_T - 1)^+]$ is Margrabe's price: the change of numéraire carries
  the discounted expected exchange payoff to the ratio call. The Esscher tilt along the spread
  alone is not this measure. -/)]
  MathFinLib.margrabe_exchange_price_numeraire

attribute [blueprint "thm:physical-measure-pricing"
  (title := "Black–Scholes pricing under the physical measure")
  (statement := /-- For the physical asset $S_u = S_0 e^{(m-\sigma^2/2)u + \sigma W_u}$ and
  the constant market price of risk $\theta = (m-r)/\sigma$, under the horizon-$H$ Girsanov
  measure every fixed-dated contract observed in $[0,H]$ has the same value on the physical
  asset as on the risk-neutral asset $S_0 e^{(r-\sigma^2/2)u + \sigma B^\theta_u}$, for any
  discount curve. For $S_0,K,\sigma,T>0$ and $T\le H$, the call is worth $S_0\Phi(d_1) -
  Ke^{-rT}\Phi(d_2)$ (`value_europeanCall_physical`), with the usual exponential discount.
  The asset identity holds almost surely at each fixed date. In the
  one-date Gaussian version, for a standard normal $W$ under $P$ and any shift $c$, the tilt
  $Q = P\,e^{cW - c^2/2}$ makes $W - c$ standard normal, and for positive spot, strike,
  volatility and maturity the call has the Black–Scholes price under $Q$
  (`bs_call_formula_of_physical`). -/)]
  MathFinLib.Contracts.BlackScholes.value_physical_eq_riskNeutral

attribute [blueprint "thm:black-scholes-market"
  (title := "Black–Scholes is a market")
  (statement := /-- The Black–Scholes model of a pre-Brownian motion $W$ (asset $S_0e^{(m -
  \sigma^2/2)t + \sigma W_t}$, numéraire $e^{rt}$, the filtration $W$ generates) is a market,
  and for $\sigma \ne 0$ the Girsanov measure of the constant market price of risk
  $\theta = (m-r)/\sigma$ at a horizon $H$ is a pricing measure of it at every horizon $T \le
  H$: mutually absolutely continuous with the physical measure on the information up to $T$,
  with the deflated asset a martingale. At positive maturity the European call has the canonical
  value (`price_europeanCall_eq_bsCallPrice`), which evaluates to the closed form at positive
  spot, strike and volatility. For continuous paths and positive spot and volatility,
  `thm:bs-pricing-measure-unique-general` gives uniqueness of the law on the
  information at maturity among all pricing measures. -/)]
  MathFinLib.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure

attribute [blueprint "thm:bs-arbitrage-free-price"
  (title := "The Black–Scholes call price and its stock hedge")
  (statement := /-- For $S_0,K,\sigma,T>0$ the Black–Scholes call price under any pricing measure
  is its canonical value. Under the Girsanov measure $Q^*$ the discounted market stock
  agrees almost surely at each $t\le T$ with the Itô price of volatility $\sigma\tilde S$.
  The same value is the infimum of the
  initial capitals of terminal superreplicating holdings in that stock. At this capital the
  unique replicating holding is $\Phi(d_1)$ almost everywhere for the stock bracket measure.
  The holdings are square-integrable for that measure. -/)]
  MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge

attribute [blueprint "thm:bs-pricing-measure-unique-general"
  (title := "Black–Scholes uniqueness for every pricing measure")
  (statement := /-- In the Black–Scholes market with continuous Brownian paths,
  $S_0,\sigma>0$ and the natural filtration of the driver, every pricing
  measure through $T$ agrees on $\mathcal F_T$ with the Girsanov measure for
  $\theta=(m-r)/\sigma$ at any horizon $H\ge T$. Under that measure the deflated
  stock is a Brownian integral with a volatility that never vanishes, so no
  condition on the density of a competitor is needed. For positive maturity, every
  pricing measure gives the canonical call and put prices. For positive strike these equal the closed forms. -/)]
  MathFinLib.Contracts.BlackScholes.trim_eq_of_isPricingMeasure

attribute [blueprint "thm:bs-delta-hedge"
  (title := "Black–Scholes delta hedging")
  (uses := ["def:continuous-self-financing", "thm:bs-discounted-stock"])
  (statement := /-- In the Black–Scholes market with any stock drift $m$ and $S_0,K,\sigma,T>0$, hold
  $\Delta_t=\Phi(d_1(S_t,T-t))$ shares and the rest of the call price $C(S_t,T-t)$ in the bank account.
  These holdings are self-financing on the whole of $[0,T]$, the maturity included. They are worth the
  call price (`portfolioValue_hedge`), which is $(S_T-K)^+$ at the maturity. For $m=r$ the discounted value starts at the value of the contract and satisfies
  $d(e^{-rt}C)=\Delta\,d\tilde S$ (`europeanCall_deltaHedge`). The same holds for every positive
  price with constant volatility, whatever its drift (`hasItoDifferential_discounted_bsCallPrice`).
  The initial market price is joined to this in `thm:bs-arbitrage-free-price`. -/)]
  MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing

attribute [blueprint "thm:bs-call-wealth"
  (title := "The admissible wealth process for a Black–Scholes call")
  (statement := /-- In the physical Black–Scholes market on a continuous Brownian
  filtration, take $S_0,K,\sigma,T>0$. The call price plus an admissible trading
  gain follows the discounted Black–Scholes value simultaneously at every date
  before expiry and delivers $e^{-rT}(S_T-K)^+$ at maturity, almost surely.
  This wealth process is a martingale under every pricing measure. -/)]
  MathFinLib.Contracts.BlackScholes.exists_admissibleGain_europeanCall

attribute [blueprint "thm:bachelier-call"
  (title := "Bachelier call price formula")
  (statement := /-- In the Bachelier market of a pre-Brownian motion $W$ (asset $S_0 + \sigma W_t$,
  numéraire $1$, the filtration $W$ generates) the reference measure is a pricing measure, and for
  $K, \sigma, T > 0$ the market price of the European call under it is $(S_0 - K)\Phi(d) +
  \sigma\sqrt{T}\,\varphi(d)$, with $d = (S_0 - K)/(\sigma\sqrt{T})$. Zero interest, no drift:
  the pricing measure is the reference measure itself. `bachelier_call_formula` is the
  hypothesis form $E_Q[(S_T - K)^+]$ it rests on. -/)]
  MathFinLib.Bachelier.price_europeanCall

attribute [blueprint "thm:bachelier-pricing-law"
  (title := "Uniqueness of the terminal pricing law in Bachelier")
  (statement := /-- For the asset $S_0+\sigma W_t$, unit numéraire, continuous
  Brownian motion $W$ with its natural filtration and $\sigma\ne0$, every
  pricing measure agrees with the reference probability on events observable
  at maturity. No moment condition on the density is required. -/)]
  MathFinLib.Bachelier.trim_eq_of_isPricingMeasure

attribute [blueprint "thm:american-put-optimal-exercise"
  (title := "Optimal exercise of the American put")
  (statement := /-- On Wiener space with strike $1$, volatility $\sqrt2$, interest rate $k \ge 0$
  and dividend yield $h$ (the normalisation of the canonical price), the expected discounted put
  payoff at the first time the stock reaches the exercise boundary equals the American put value at
  spot $e^x$ and horizon $T$: first contact is an optimal exercise rule. The proof rests on dynamic
  programming (`brownianAmericanPut_wait_integral`), which makes the discounted price a
  supermartingale (`canonicalDiscountedPrice_usual_supermartingale`). For $K, \sigma > 0$, $r > 0$
  and $0 \le q \le r$ the exercise boundary tends to the strike as time to expiry tends to $0$. The
  early-exercise premium is `thm:american-put-premium-integral`, and the perpetual case is
  `thm:perpetual-american`. -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualCanonicalContactRule_optimal

attribute [blueprint "thm:perpetual-american"
  (title := "Perpetual American option")
  (uses := ["def:american-put-value", "def:brownian-motion"])
  (statement := /-- On Wiener space, for strike $K > 0$, interest rate $r > 0$, dividend yield
  $0 \le q$ and volatility $\sigma > 0$, the perpetual American put value, the supremum over
  all stopping times $\tau$, finite or not, of $E[e^{-r\tau}(K - S_\tau)^+]$
  (`brownianPerpetualPut`), is $K - S$ for $0 < S \le S^*$ and $(K - S^*)(S/S^*)^{-m}$ for $S > S^*$.
  Here $m$ is the positive root of $m^2 + (h + 1 - k)m - k = 0$ with $k = 2r/\sigma^2$,
  $h = 2q/\sigma^2$, and the exercise boundary is the constant $S^* = Km/(1+m)$: above it the
  value is strictly above the payoff (`payoff_lt_brownianPerpetualPut`), and the first time the
  price is at or below $S^*$ is an optimal exercise time: a stopping time at which the expected
  discounted payoff is the value (`brownianPerpetualPut_attained`). The value satisfies
  smooth pasting, $V'(S^*) = -1$, and above $S^*$ it is smooth and solves the stationary
  equation $\tfrac12\sigma^2S^2V'' + (r - q)SV' - rV = 0$. The value over stopping times is the
  supremum over horizons of the finite-horizon value (dominated convergence at $\tau \wedge n$);
  the upper bound is the stationary cap at every horizon, and the lower bound exercises at the
  first time the price reaches $S^*$, through optional sampling of the Wald exponential
  $e^{-rt}S_t^{-m}$. Without dividends the value is the limit, as $T \to \infty$, of the American
  put prices of the Black–Scholes market at horizon $T$, each under a pricing measure of that
  horizon (`tendsto_americanPrice_market_brownianPerpetualPut`). -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq

attribute [blueprint "thm:american-put-boundary-convex"
  (title := "Convexity of the American put exercise boundary")
  (statement := /-- For $K, r, \sigma > 0$ and $0 \le q \le r$, the exercise boundary of the
  American put on Wiener space (time measured to expiry) is strictly convex on $(0,\infty)$, and
  $\log(b(\tau)/K)$ is convex there. For $q = 0$ convexity was known (Chen, Chadam, Cheng and
  Saunders; Ekström) and for $q > r$ it fails globally; the range $0 < q < r$ was open, and this is
  Robert Martin's proof of it (catalogue MF-OP-006). The boundary is smooth
  (`thm:american-put-smooth-boundary`), and its second derivative is positive
  (`deriv_deriv_brownianUsualExerciseBoundary_pos`). For the logarithm the second derivative is at
  least $0$ (`dividend_log_curvature`); that it is positive is not asserted. -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn

attribute [blueprint "thm:american-put-boundary-hypertranscendental"
  (title := "Hypertranscendence of the American put exercise boundary")
  (statement := /-- For $K, r, \sigma > 0$ and $q \ge 0$, the exercise boundary $B$ lies in $(0,K)$
  on $(0,\infty)$, $B$ and $\log(B/K)$ are real analytic there, and for $f$ either of them and any
  nonzero complex polynomial $P$, $\tau \mapsto P(\tau, f(\tau), f'(\tau), \dots, f^{(n)}(\tau))$
  has finitely many zeros on each compact subset of $(0,\infty)$. For $q = 0$, $2r = \sigma^2$ this
  is the boundary assertion of Yan's Conjecture 8.2; Robert Martin's proof, not yet refereed. A
  related obstruction: in normalised rates $0 < k \le 1/529$, $0 \le h \le k$, the boundary gaps
  above the perpetual level are not completely monotone on any closed tail
  (`realBoundaryGaps_not_completelyMonotoneFrom_lowRate`). -/)]
  MathFinLib.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental

attribute [blueprint "thm:american-put-dominates-european"
  (title := "The American put value dominates the Black–Scholes European price")
  (statement := /-- For $\sigma \ne 0$ and $T \le H$, at the Girsanov pricing measure of $\theta =
  (m - r)/\sigma$ the price of the European put in the Black–Scholes market is at most the American
  put value without dividends over the natural filtration of $W$. If moreover $K, r, \sigma, S_0, T
  > 0$ and $S_0 < K(1-e^{-rT})$, the inequality is strict
  (`price_europeanPut_lt_americanPutValue_of_deep_in_the_money`), under the measurability hypotheses
  on the driver stated there. For a driver with continuous paths the difference is the integral of
  `thm:american-put-premium-integral`. The superhedging characterisation is
  `thm:american-put-superhedging-price`. -/)]
  MathFinLib.Contracts.BlackScholes.price_europeanPut_le_americanPutValue

attribute [blueprint "thm:american-put-premium-integral"
  (title := "The early-exercise premium of the American put")
  (uses := ["def:american-put-value", "thm:american-put-dominates-european"])
  (statement := /-- For a Brownian motion of a filtration with continuous paths, $K, \sigma, S > 0$,
  $r \ge 0$ and $T \ge 0$, the American put without dividends is the European put plus
  $\int_0^T e^{-ru}\, r K\, Q(S_u \le b(T-u))\,du$. Here $u$ is calendar time and $b$ the exercise
  boundary as a function of the time to maturity. With a dividend yield $q$ of any sign the interest
  $rK$ becomes the carry $rK - qS_u$ (`americanPutValue_eq_bsDivPutPrice_add_carry`). It follows from
  the Doob–Meyer decomposition of the discounted value
  (`martingale_discounted_americanPut_add_carry`), whose rate is found without smooth fit or
  continuity of the boundary. For $T > 0$ the American put is strictly dearer than the European put,
  at every spot, exactly when $r > 0$ or $q < 0$ (`bsDivPutPrice_lt_americanPutValue_iff`). -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsPutPrice_add_premium

attribute [blueprint "thm:american-put-boundary-integral-equation"
  (title := "The integral equation of the American put exercise boundary")
  (uses := ["thm:american-put-premium-integral"])
  (statement := /-- For $K, r, \sigma, \tau > 0$ the exercise boundary $b$ of the American put without
  dividends, as a function of the time to maturity, satisfies $K - b(\tau) = P_E(b(\tau), \tau) +
  \int_0^\tau r K e^{-ru}\, \Phi(-d_2(b(\tau), b(\tau-u), u))\,du$, where $P_E$ is the
  Black–Scholes put and $d_2$ has the boundary in the place of the strike. The equation with a
  dividend yield $q$ is `brownianUsualExerciseBoundary_integral_equation_dividend`, for $r \ge 0$ and
  $r > 0$ or $q < 0$, which is when the boundary is positive
  (`brownianUsualExerciseBoundary_pos_iff`). That $b$ is the only solution is not proved. -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation

attribute [blueprint "thm:bs-american-market"
  (title := "The Black–Scholes market's American put is the canonical American put")
  (statement := /-- For $\sigma > 0$, $T \le H$, a driving $W$ with continuous paths, $K, S_0 > 0$
  and $r \ge 0$, the Girsanov measure of $\theta = (m - r)/\sigma$ is a pricing measure of the
  Black–Scholes market up to $T$, and the American price of the put under it, the supremum over the
  stopping rules of the information of $W$ bounded by $T$, is $K$ times `canonicalPrice` at rate
  $2r/\sigma^2$, log-moneyness $\log(S_0/K)$ and time $\sigma^2T/2$. Every pricing measure up to
  $T$ gives the same American price, and for any real strike and rate it is the American put value
  (`americanPrice_market_europeanPutPayoff`). With a dividend yield, the
  completed Wiener measure prices the total-return market, where the market's American price of the
  put $(K - e^{-qt}S^{\mathrm{total}}_t)^+$ is the usual-filtration stopping value
  (`brownianUsualAmericanPut_market`). -/)]
  MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice

-- The American put tower: the stopping value and its dynamic programming, the classical
-- free-boundary problem, and the regularity of the price and of the boundary.

attribute [blueprint "def:american-put-value"
  (title := "The American put value as a supremum over stopping rules")
  (statement := /-- For a process $W$ on a filtered probability space, strike $K$, rates $r, q$,
  volatility $\sigma$, spot $S$ and horizon $T$, the value is the supremum, over the stopping rules
  bounded by $T$, of $E[e^{-r\theta}(K - S e^{(r-q-\sigma^2/2)\theta + \sigma W_\theta})^+]$. It is
  a definition, with no PDE and no assumption that $W$ is Brownian. For jointly measurable $W$ and
  $K, r, S \ge 0$ it lies in $[0, K]$, is monotone in the horizon and dominates the expected reward
  of every rule, and for $K, r \ge 0$ it is convex in the spot on $[0,\infty)$
  (`value_convexOn_spot`). The canonical price `canonicalPrice` is this value for the completed
  usual Brownian filtration in normalised coordinates (strike $1$, rate $k$, yield $h$, volatility
  $\sqrt2$, spot $e^x$). -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue

attribute [blueprint "thm:american-put-classical-verification"
  (title := "A classical solution of the free-boundary problem is the American put value")
  (statement := /-- Let $(p, b)$ be a `DividendPutSolution` at the normalised rates $2r/\sigma^2$
  and $2q/\sigma^2$, a classical solution of the free-boundary problem with a boundary smooth on
  $(0,\infty)$, and let $K, S, \sigma > 0$ and $r \ge 0$. The American put value of the constructed
  Brownian model at horizon $T$ is $K\,p(\log(S/K), \sigma^2T/2)$, so such solutions agree on their
  price (`brownian_price_identification`). The argument is a verification theorem: a continuous
  bounded supermartingale dominating the discounted payoff, stopped to a martingale at a rule where
  it meets the payoff, is the value (`value_eq_of_contact_martingale`). Such solutions also satisfy
  a comparison principle with subsolutions across the obstacle
  (`DividendPutSolution.obstacle_comparison`). Uniqueness is among solutions with a smooth boundary.
  -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.brownian_price_identification

attribute [blueprint "thm:bermudan-approximation"
  (title := "Bermudan approximation of the American put value")
  (statement := /-- For a jointly measurable $W$ with continuous paths and $K, r, S \ge 0$, the
  values of the put restricted to exercise grids of positive meshes $\delta_n \to 0$ tend to the
  American put value, and for the meshes $(n+1)^{-1}$ it is their supremum; only the exercise
  opportunities are discretised. The convergence holds for every bounded reward that is
  right-continuous in time (`tendsto_stoppingValue_exerciseGrid`). For an adapted
  $W$ each grid value is the expectation at index $0$ of the Snell envelope of the grid reward on
  the sampled filtration (`gridValue_eq_integral_snellEnvelope`), attained by the first-contact
  rule. On the usual Brownian filtration the canonical grid price converges to `canonicalPrice`.
  -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.gridValue_tendsto_americanValue

attribute [blueprint "thm:american-put-smooth-fit"
  (title := "Smooth fit for the American put")
  (statement := /-- For $k > 0$, $0 \le h \le k$ and $t > 0$, the canonical price is differentiable
  in log spot at every point, with derivative $-e^x$ at the exercise boundary and on the exercise
  side. No second derivative across the boundary is asserted. The market price is moreover $C^1$
  jointly in log spot and time to expiry at positive maturities, the time derivative tending to zero
  at contact (`canonicalMarketPrice_contDiffOn_one`). -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_differentiableAt_spatial

attribute [blueprint "thm:american-put-boundary-continuous"
  (title := "The American put exercise boundary is continuous and strictly decreasing")
  (statement := /-- For $k > 0$ and $0 \le h \le k$, the logarithmic exercise boundary of the
  canonical price is continuous on $[0,\infty)$, expiry included, and nonincreasing in the time
  remaining. Since the canonical price is a smooth-boundary classical solution
  (`thm:american-put-smooth-boundary`), more holds: the price is nondecreasing in the time to expiry
  (`DividendPutSolution.price_monotoneOn`, and for any time-monotone continuous-boundary solution
  the boundary is nonincreasing, `MonotonePutSolution.boundary_antitoneOn`), and $b'(t) < 0$ for
  every $t > 0$ (`DividendPutSolution.boundary_deriv_neg`). -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalLogBoundary_continuousOn

attribute [blueprint "def:american-put-free-boundary-problem"
  (title := "The free-boundary problem of the American put")
  (statement := /-- In the normalised coordinates of Chen, Chadam, Jiang and Zheng (log spot $x$,
  time to expiry $t$), for rates $k > 0$ and $0 \le h \le k$, a price $p$ with a continuous boundary
  $b$, $b(0) = 0$, is a classical solution when $p$ is continuous, equal to the payoff at time $0$,
  at least the payoff and at most $1$; $C^\infty$ on the continuation region, strictly above the
  payoff there and solving $p_t = p_{xx} + (k-h-1)p_x - kp$; equal to $1 - e^x$ for $x \le b(t)$;
  with a right smooth fit and right gradient trace $-e^{b(t)}$ at the boundary; and decaying as $x
  \to \infty$ (`ContinuousBoundaryPutSolution`). It is a solution predicate, not an existence
  theorem. `DividendPutSolution` adds a boundary smooth on $(0,\infty)$; the canonical price
  satisfies it (`thm:american-put-smooth-boundary`). -/)]
  MathFinLib.BlackScholes.AmericanPut.Boundary.ContinuousBoundaryPutSolution

attribute [blueprint "thm:american-put-smooth-boundary"
  (title := "The American put price solves the free-boundary problem with a smooth boundary")
  (statement := /-- For normalised rates $k > 0$ and $0 \le h \le k$, the canonical price and its
  logarithmic exercise boundary are a `DividendPutSolution`: the price is at least the payoff,
  $C^\infty$ and solving $p_t = p_{xx} + (k-h-1)p_x - kp$ in the continuation region, equal to the
  payoff on the exercise side, with right smooth fit, decay in the spot, and a boundary that is
  continuous on $[0,\infty)$ and $C^\infty$ on $(0,\infty)$. No classical solution is assumed: local
  Dirichlet solutions are built and identified with the price by comparison
  (`canonicalPrice_continuation_pde`), and analyticity of the boundary gives its regularity. -/)]
  MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_dividendPutSolution

attribute [blueprint "thm:american-put-late-maturity-convexity"
  (uses := ["thm:bs-american-market"])
  (title := "Strict convexity of the American put boundary beyond an explicit maturity")
  (statement := /-- For $K,r,\sigma>0$ and $q\ge0$, the market exercise boundary and its logarithm
  relative to the strike are strictly convex on the open ray of times to expiry above
  `physicalDeadline r q σ`. The deadline depends on the rate, yield and volatility. -/)]
  MathFinLib.BlackScholes.AmericanPut.Geometry.physical_strict_recovery

attribute [blueprint "thm:american-put-near-expiry"
  (title := "Near-expiry behaviour of the exercise boundary")
  (statement := /-- For a `DividendPutSolution` $(p, b)$ the log boundary satisfies $b(t)/t \to
  -\infty$ as $t \downarrow 0$, from the crude square-root bound $b(t) < -\sqrt t/64$ near $0$. The
  canonical price and its boundary are such a solution for $k > 0$, $0 \le h \le k$
  (`thm:american-put-smooth-boundary`), so the statement holds for them. A sharp near-expiry
  asymptotic is not proved. -/)]
  MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_ratio_tendsto_atBot

attribute [blueprint "def:american-price"
  (title := "The American price of an exercise right")
  (statement := /-- In a market $M$ under a measure $Q$, the right to receive the payoff $g_t$ at a
  time $t \le T$ of the holder's choosing is priced at the supremum, over the stopping rules of the
  market's filtration bounded by $T$, of $E_Q[(N_0/N_\tau)\, g_\tau(S)]$. It is a price when $Q$
  is a pricing measure and the expected exercise values are integrable and bounded above; under
  that bound the European claim paying $g_T$ at $T$ is worth at most it
  (`price_pay_le_americanPrice`). -/)]
  MathFinLib.Market.americanPrice

attribute [blueprint "thm:binomial-american-market"
  (title := "The binomial American price is the market's American price")
  (statement := /-- For a step $h > 0$, the risk-neutral probability of the tree and an exercise
  right that pays a function of the spot at the time of exercise, such as the put, the American
  price in the binomial market under the coin flips, the supremum over all stopping rules
  of the market of the expected deflated exercise value with horizon $T$, is the Bellman price of
  the tree with $\lfloor T/h \rfloor$ steps. That Bellman price is also the Snell envelope of the
  discounted intrinsic value along the spot path at time zero (`americanPrice_eq_snellEnvelope`).
  For a positive initial spot, without arbitrage and with $T$ on the grid, every pricing measure
  gives this price
  (`americanPrice_eq_of_isPricingMeasure`). -/)]
  MathFinLib.Contracts.Binomial.americanPrice_market_coinFlipMeasure

attribute [blueprint "thm:crr-american-put-limit"
  (title := "The binomial American put converges to the American put")
  (uses := ["thm:binomial-american-market", "thm:bs-american-market",
    "thm:bermudan-approximation"])
  (statement := /-- For positive spot, volatility and maturity and any real strike and interest
  rate, the American put price of the Cox–Ross–Rubinstein market with $n$ steps converges, as
  $n \to \infty$, to the American put price of the Black–Scholes market. On both sides any pricing
  measure may be taken; the driving Brownian motion has continuous paths. The same holds for
  every payoff of the spot that is bounded and uniformly continuous in the log price
  (`tendsto_americanPrice_crrMarket`), and for a positive strike the early-exercise premium of the
  put converges (`tendsto_americanPrice_sub_price_crrMarket_put`). No rate of convergence is stated. -/)]
  MathFinLib.Contracts.tendsto_americanPrice_crrMarket_europeanPutPayoff

attribute [blueprint "thm:binomial-american-hedge"
  (title := "The binomial exercise value is the least hedging capital")
  (uses := ["thm:binomial-american-market",
    "thm:complete-market-scheduled-exercise-hedge",
    "thm:binomial-representation"])
  (statement := /-- In a binomial market with no arbitrage and nonzero initial spot, among bounded
  predictable trading strategies with increasing predictable consumption and wealth covering every
  eligible exercise payoff, the smallest initial capital is the Bermudan (or American) tree price. A
  hedge attaining it follows the Snell value through maturity and pays the reward at the first
  eligible contact with no consumption before (`bermudanPrice_hedgeWithConsumption`). The schedule
  lists steps remaining to maturity, and a holder who continues to maturity receives the terminal
  payoff even if negative. -/)]
  MathFinLib.bermudanPrice_isLeast_exerciseSuperhedge

attribute [blueprint "thm:american-put-premium"
  (title := "American put early-exercise premium")
  (statement := /-- In the binomial tree under no-arbitrage, if at some node — every node is
  reached with positive probability, the risk-neutral up-probability lying in $(0, 1)$ —
  immediate exercise of the put is worth strictly more than the one-period discounted
  continuation of the American price, then the American put is worth strictly more than the
  European put of the same strike and expiry at the root: in the binomial market at unit step
  under the risk-neutral coin flips (a pricing measure), the price of the European put with
  horizon $N$ is strictly below the market's American price of the put, both being the tree
  prices, and the premium at the root bounds every path-weighted premium below it. Deep in the
  money the closed forms hold: the American price $K - S$ (for $r \ge 0$), the European price
  $K e^{-rN} - S$, and the strict inequality which with them gives the premium
  $K (1 - e^{-rN}) > 0$ (for $r > 0$ and $N \ge 1$). -/)]
  MathFinLib.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation

attribute [blueprint "def:black-scholes-law"
  (title := "Black–Scholes terminal law")
  (statement := /-- The lognormal hypotheses under a probability measure $Q$: positive spot
  $S_0$, volatility $\sigma$ and maturity $T$, a drift $\mu$, and a random variable
  $Z \sim N(0,1)$ under $Q$. The theorems that use it define the terminal price from $Z$ as
  $S_0 \exp((\mu - \sigma^2/2)T + \sigma\sqrt T\,Z)$. The Black–Scholes call hypotheses
  (`BSCallHyp`) are this law with $\mu = r$ and a positive strike $K$. -/)]
  MathFinLib.LognormalHyp

attribute [blueprint "def:quanto-forward"
  (title := "The quanto forward")
  (statement := /-- $S_0\,e^{(r_d - \rho\sigma_S\sigma_{FX})T}$: the forward of a foreign asset paid
  in domestic currency at a fixed exchange rate, with the drift correction for the correlation
  $\rho$ between the asset and the exchange rate. -/)]
  MathFinLib.quantoForward

attribute [blueprint "thm:quanto-call"
  (title := "The quanto call is Black on the quanto forward")
  (statement := /-- Let $Z_S$ and $Z_\perp$ be independent standard normals, $S_T$ the
  Black--Scholes price driven by $Z_S$, and weight outcomes by the density of the exchange rate,
  whose noise has correlation $\rho$ with $Z_S$. The discounted weighted mean of $(S_T - K)^+$ is
  Black's formula on the quanto forward at the volatility $\sigma_S$; the volatility of the exchange
  rate enters only through the forward. -/)]
  MathFinLib.quantoOption_eq_blackOnQuantoForward

-- ===== valuation/volatility: Volatility =====

attribute [blueprint "def:heston-affine-intercept"
  (title := "Heston affine intercept")
  (statement := /-- The real affine intercept combines the linear drift term $ru\tau$ with
  the logarithmic primitive of the variance coefficient in the Heston Riccati system. -/)]
  MathFinLib.Heston.hestonA

attribute [blueprint "def:heston-transform"
  (title := "The explicit Heston transform")
  (statement := /-- For $0 < u < 1$, $\Phi(t, x, v) = \exp(\hat a(T - t) + ux + \hat b(T - t)v)$,
  where $\hat a, \hat b$ are the closed-form (Möbius and logarithmic) solutions of the Heston
  Riccati system from $\hat a(0) = \hat b(0) = 0$: the candidate for $E[e^{u\log S_T}]$. -/)]
  MathFinLib.Heston.hestonTransform

attribute [blueprint "thm:heston-bs-market-limit"
  (title := "As vol-of-vol vanishes the Heston transform is a Black–Scholes price")
  (statement := /-- In the Black–Scholes market with volatility $\sigma > 0$, the Girsanov
  measure $Q$ of $\theta = (m - r)/\sigma$ at a horizon $H \ge T > 0$ is a pricing measure, and
  for $\kappa > 0$, $0 < u < 1$ and the variance started at its mean $\theta = v = \sigma^2$, the
  discounted explicit Heston transform $e^{-rT}\Phi_\xi(0, \log S_0, \sigma^2)$ tends, as the
  vol-of-vol $\xi \to 0$, to the $Q$-price of the claim paying $S_T^u$ at $T$. A limit of the
  Riccati-level transform, not of a Heston process. -/)]
  MathFinLib.Heston.tendsto_hestonTransform_smallVolOfVol_marketPrice

attribute [blueprint "thm:heston-pde"
  (title := "The explicit Heston transform solves the pricing equation")
  (statement := /-- For $0 < u < 1$ and $\xi \ne 0$, the profile $\Phi(t,x,v) = \exp(A(t) + ux +
  B(t)v)$ built from the explicit solutions $A(t) = \hat a(T-t)$, $B(t) = \hat b(T-t)$ of the
  Heston Riccati system satisfies the backward Heston pricing equation $\partial_t\Phi + L\Phi =
  0$, and $\Phi(T,x,v) = e^{ux}$ (`hestonTransform_terminal`). This node verifies the deterministic profile. The companion
  characteristic-function theorem constructs the state and identifies the terminal log-spot law. -/)]
  MathFinLib.Heston.hestonTransform_pde

attribute [blueprint "thm:heston-law"
  (title := "The Heston equation has one law for each start")
  (uses := ["thm:sde-holder-solution", "thm:yamada-watanabe"])
  (statement := /-- For all real parameters and every probability measure $\mu_0$ on the plane,
  exactly one measure on $C(\mathbb R_{\ge0},\mathbb R^2)$ is the law of a weak solution of
  $dX=(r-q-\tfrac12V)\,dt+\sqrt V\,(\rho\,dB^0+\sqrt{1-\rho^2}\,dB^1)$,
  $dV=\kappa(\theta-V)\,dt+\xi\sqrt V\,dB^0$ whose start has the law $\mu_0$. The square roots
  are zero where their argument is negative. On a filtration that contains the null sets at time zero
  there is a solution from every start that is known at time zero
  (`Heston.exists_solvesSDE`), and the equation has pathwise uniqueness
  (`Heston.sdePathwiseUnique`). The Feller condition is not assumed, and no moment of $\mu_0$. The
  variance is nonnegative when $\kappa\theta\ge0$ and its start is. -/)]
  MathFinLib.Heston.existsUnique_isWeakSolutionLaw

attribute [blueprint "thm:heston-cf"
  (title := "Heston log-price characteristic function")
  (statement := /-- Let $(X, V)$ solve the Heston equations on $[0,T]$ for a pair of independent
  Brownian motions with continuous paths on one filtration, from a constant start with $V_0\ge0$.
  For $\kappa,\theta\ge0$, $\xi>0$ and $|\rho| \le 1$, the characteristic function of $X_T$ at each
  real frequency is the principal-root little-Heston-trap formula. On a filtration that contains the
  null sets at time zero there is one such pair for all horizons (`Heston.exists_isHestonState`),
  and it is unique (`Heston.IsHestonState.ae_forall_eq`). The Feller condition is not assumed. -/)]
  MathFinLib.Heston.IsHestonState.charFun_logSpot_trap

attribute [blueprint "thm:bates-terminal-cf"
  (title := "Bates terminal log-price characteristic function")
  (uses := ["thm:heston-cf", "thm:jump-diffusion-law"])
  (statement := /-- At a fixed deterministic maturity, take a Heston state with nonnegative
  initial variance and mean-reversion parameters, positive volatility of variance and
  $|\rho| \le 1$, driven by a supplied independent continuous Brownian pair. Add a Poisson sum
  of iid Gaussian log-jumps. Assume the count is independent of the jump sequence and the
  sum is independent of the terminal Heston log-price. Subtract the exponential compensator.
  The resulting characteristic function is the principal-root Heston trap formula times the
  compensated Gaussian compound-Poisson factor.
  This is a terminal-law result; it does not construct a joint process or prove Fourier
  option pricing. -/)]
  MathFinLib.Heston.IsHestonState.charFun_bates

attribute [blueprint "thm:dupire-zero-rates"
  (title := "Dupire's formula at zero rates, from the conditional local variance")
  (statement := /-- For an Itô process whose local variance $\sigma_{loc}(K)^2 K^2$ is a
  continuous version of $E[\sum_j \delta_j(t)^2 \mid X_t = K]$ on a window of strikes, at every
  strike
  of the window with $\partial_K^2 C > 0$: $\sigma_{loc}(K)^2 = 2\,\partial_T C / (K^2
  \partial_K^2 C)$. Zero interest rate. -/)]
  MathFinLib.Dupire.dupire_pointwise

attribute [blueprint "thm:breeden-litzenberger"
  (title := "Breeden–Litzenberger formula")
  (statement := /-- For a price process whose time-$s$ marginal is integrable and any smooth
  compactly supported $\psi$, $\int \psi''(K)\,C(s,K)\,dK = E[\psi(X_s)]$, where $C(s,K) =
  E[(X_s - K)^+]$ is the call surface at zero rates: $\partial_K^2 C(s,\cdot)$ is the law of
  $X_s$ as a distribution. The weak form, for an arbitrary law. -/)]
  MathFinLib.Dupire.breedenLitzenberger_weak

attribute [blueprint "thm:market-call-surface"
  (title := "Breeden–Litzenberger for a market's call prices")
  (statement := /-- In a market with unit numéraire and a pricing measure $Q$ up to $T$, the price
  of the call at strike $K$ is the call surface $E_Q[(S_T - K)^+]$ of the asset, so for every
  smooth compactly supported $\psi$, $\int \psi''(K)\,\mathrm{price}(\mathrm{call}_K)\,dK =
  E_Q[\psi(S_T)]$: the second strike derivative of the market's call prices is the $Q$-law of
  $S_T$ as a distribution. -/)]
  MathFinLib.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall

attribute [blueprint "thm:market-dupire"
  (title := "Dupire's formula for a market's call prices, at zero rates")
  (statement := /-- In a market with unit numéraire whose asset is, under a probability measure
  $Q$, a path-continuous driftless Itô process $dS = \sum_j \delta_j\,dB^j$ of Brownian motions with
  continuous paths, with bounded path-continuous $\delta_j$, let $\sigma_{loc}(K)^2K^2$ be a continuous version of $E_Q[\sum_j \delta_j(t)^2 \mid
  S_t = K]$ on a window of strikes in $[0,\infty)$.
  If the market's call prices $C(T,K)$ have the strike derivatives $\partial_K C$,
  $\partial_K^2 C$ and the maturity derivative $\partial_T C$ on the window, then
  $\sigma_{loc}(K)^2 = 2\,\partial_T C/(K^2\partial_K^2 C)$ wherever $\partial_K^2 C > 0$. The
  derivatives of the price surface are hypotheses; the local-volatility SDE is not
  constructed. -/)]
  MathFinLib.Market.dupire_price_europeanCall

attribute [blueprint "thm:call-time-value-local-time"
  (title := "The time value of a call is half the mean local time at the strike")
  (uses := ["def:local-time", "thm:market-call-surface", "def:pricing-measure"])
  (statement := /-- In a market with unit numéraire and an asset $S$ with continuous paths, let $Q$ be
  a pricing measure up to $T$ for which the filtration is complete, and let $L$ be the local time
  under $Q$ of the asset frozen at $T$. For every strike $K$ the price of the call with the maturity
  $T$, less the mean $E_Q(S_0-K)^+$ of the intrinsic value, is $\tfrac12E_Q[L^K_T]$. For a price
  which is a continuous martingale the same is
  `Dupire.callSurface_sub_eq_integral_localTime`. -/)]
  MathFinLib.Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime

attribute [blueprint "thm:time-dependent-vol-market"
  (title := "Black–Scholes with a deterministic volatility clock is a market")
  (statement := /-- For a pre-Brownian motion $W$ and a monotone clock $v$ (the total variance
  $\int_0^t\sigma^2$ of a deterministic volatility), the asset $e^{rt}S_0e^{(\theta -
  1/2)v(t) + W_{v(t)}}$ with numéraire $e^{rt}$ and the information $W$ generates up to $v(t)$
  is a market, and the Girsanov measure of the constant price of risk $\theta$ at a horizon $H$
  is a pricing measure of it at every $T$ with $v(T) \le H$. Under it the European call is worth
  the Black–Scholes formula of the total variance $v(T)$ at the strike $Ke^{-rT}$ of the
  deflated asset (`price_europeanCall_constGirsanovMeasure`). The asset is defined, not derived
  from an SDE; a general $\sigma(t,S)$ and uniqueness of the pricing measure are not proved. -/)]
  MathFinLib.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure

attribute [blueprint "def:sabr-backbone"
  (title := "The SABR backbone")
  (statement := /-- $\alpha/f^{1-\beta}$: the leading term of the at-the-money volatility of the
  SABR model as a function of the forward $f$. -/)]
  MathFinLib.sabrBackbone

attribute [blueprint "def:sabr-implied-vol"
  (title := "The SABR implied volatility formula")
  (statement := /-- The closed formula of Hagan, Kumar, Lesniewski and Woodward for the Black
  volatility of a SABR model at strike $K$, with the higher-order terms of the expansion dropped. It
  is a formula: its distance to the implied volatility of the model is not estimated here. -/)]
  MathFinLib.sabrImpliedVol

attribute [blueprint "thm:sabr-atm-price"
  (title := "SABR call prices near the money")
  (statement := /-- At zero rate and fixed spot $S$, the Black--Scholes call at the SABR volatility
  of its own strike tends, as $K \to S$ with $K \ne S$, to the call struck at $S$ at the
  at-the-money volatility formula, when that volatility and the maturity are positive, $S > 0$,
  $\alpha, \nu \ne 0$ and $\rho \ne 1$. The formula is $0/0$ at $K = S$. -/)]
  MathFinLib.sabrImpliedVol_bsCallFormula_price_tendsto_atm

-- ===== valuation/jumps: Jump models =====

attribute [blueprint "thm:merton-risk-neutral-drift"
  (title := "Risk-neutral drift of a jump-diffusion")
  (statement := /-- For a jump-diffusion $X$ with drift $b$, volatility $\sigma$, jump
  intensity $\Lambda$ and a jump law $\nu$ with $\mathbb{E}[e^J] < \infty$, and $S_0 \ne 0$,
  the discounted price $e^{-rt}S_0e^{X_t}$ is a martingale if and only if $b = r - \sigma^2/2
  - \Lambda(\mathbb{E}[e^J] - 1)$. Merton's log-normal jumps have $\mathbb{E}[e^J] - 1 =
  \kappa$ (`integral_exp_mertonJump`), the compensation $r - \lambda\kappa$. -/)]
  MathFinLib.JumpDiffusionProcess.martingale_iff

attribute [blueprint "thm:variance-swap-jump-bias"
  (title := "The variance swap strip and the jump bias")
  (uses := ["thm:model-free-variance", "thm:jump-diffusion-market"])
  (statement := /-- In the jump-diffusion market under the Merton pricing measure ($\sigma \ne 0$,
  exponential moments near $0$ and at $1$) the strip quotes
  $\sigma^2 + 2\Lambda E[e^J - 1 - J]$ per unit time, and exceeds the variance of the log-return
  per unit time, $\sigma^2 + \Lambda E[J^2]$, by $2\Lambda E[e^J - 1 - J - J^2/2]$, which vanishes
  without jumps. -/)]
  MathFinLib.JumpDiffusion.varianceSwap_strip_sub_variance

attribute [blueprint "thm:jump-diffusion-mixing"
  (title := "Merton's formula")
  (uses := ["thm:jump-diffusion-market"])
  (statement := /-- In the one-date jump-diffusion market with any physical drift, the Merton
  pricing measure (compensated drift) prices the European call at the Poisson mixture of
  Black--Scholes prices for the jump law, and the discounted expected payoff of every realisation
  of the model (the mixing formula) is that price. The Esscher measures of
  \ref{thm:jump-diffusion-price} give the same mixture for tilted characteristics. -/)]
  MathFinLib.JumpDiffusionHyp.integral_call_eq_price_market

attribute [blueprint "thm:jump-diffusion-incompleteness"
  (title := "Incompleteness of jump-diffusion markets")
  (statement := /-- For a jump-diffusion with $\sigma \ne 0$, nontrivial jumps ($\Lambda > 0$,
  $\nu$ not the point mass at $0$) and exponential moments of the jump law, if the physical
  drift is not the compensated drift, then at every date $\tau > 0$ the Esscher law and the
  Merton law of the log return are both equivalent to the physical law and both compensated,
  and for positive spot there is a positive strike at which the discounted call prices under
  them differ. The conclusion concerns the log-return laws at that date. -/)]
  MathFinLib.exists_call_esscher_ne_merton

attribute [blueprint "thm:jump-diffusion-market"
  (title := "The jump-diffusion market at one date")
  (statement := /-- The log return over a date $\tau$ of a jump-diffusion, with its physical law as
  reference measure and the asset $Se^y$ at $\tau$ against the money market $e^{rt}$, is a
  market, and the Esscher law of an Esscher parameter $\theta$ (the physical law tilted by
  $e^{\theta y}$, with $\kappa(1 + \theta) - \kappa(\theta) = r$, for a jump law with
  exponential moments of the orders $\theta$ and $1 + \theta$) is a pricing measure of it. So is the
  Merton measure's law for $\sigma \ne 0$ and $\tau > 0$, which moves the drift to the compensated
  drift. -/)]
  MathFinLib.JumpDiffusion.isPricingMeasure_esscher

attribute [blueprint "thm:jump-diffusion-price"
  (title := "Jump-diffusion prices under the Esscher pricing measure")
  (statement := /-- In the one-date jump-diffusion market, under the Esscher pricing measure the
  European call of strike $K > 0$ is worth the $\mathrm{Poisson}(\Lambda m(\theta)\tau)$
  mixture of Black--Scholes values over jumps of law $\nu_\theta$. The statement assumes positive
  spot, volatility and maturity and the exponential moments of the Esscher parameter. -/)]
  MathFinLib.JumpDiffusion.price_europeanCall_esscher

attribute [blueprint "thm:jump-diffusion-market-incomplete"
  (title := "The jump-diffusion market has two pricing measures")
  (statement := /-- For $\sigma \ne 0$, nontrivial jumps, exponential moments of the jump law
  and a physical drift that is not the compensated drift, the Esscher law and the Merton law
  are two pricing measures of the one-date jump-diffusion market at every date $\tau > 0$, and
  at positive spot there is a positive strike with different European call prices. -/)]
  MathFinLib.JumpDiffusion.exists_isPricingMeasure_price_call_ne

attribute [blueprint "thm:esscher-emm-levy"
  (title := "The Esscher measure of a jump-diffusion process")
  (statement := /-- Let $X$ be a jump-diffusion process with drift $b$, volatility $\sigma$, jump
  rate $\Lambda$, jump law $\nu$ and Laplace exponent $\kappa$, and let
  $\int e^{\theta x}\,d\nu < \infty$. The law of the path of $X$ on $[0, T]$, tilted by
  $e^{\theta x_T}$, is the law of the path of a jump-diffusion with drift $b + \theta\sigma^2$,
  volatility $\sigma$, jump rate $\Lambda\int e^{\theta x}\,d\nu$ and jump law $\nu$ tilted by
  $e^{\theta x}$ (`JumpDiffusionProcess.map_path_tilted`). If also
  $\int e^{(1 + \theta)x}\,d\nu < \infty$, the probability tilted by $e^{\theta X_T}$ is a pricing
  measure up to $T > 0$ for the stock $S_0e^{X_t}$, $S_0 \ne 0$, and the interest rate $r$ if and
  only if $\kappa(1 + \theta) - \kappa(\theta) = r$
  (`JumpDiffusionProcess.isPricingMeasure_tilted_iff`). Let $\nu$ have exponential moments of every
  order. If $\sigma \ne 0$, or if there are jumps of both signs, exactly one $\theta$ has this
  property for each $r$; this is the tagged declaration. Under the same hypothesis on the moments,
  for every $\sigma$ and jumps of any sign, the market has a pricing measure if and only if one of
  these measures is one (`JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted`). In Kou's
  model the moments are finite only on $(-\eta_2,\eta_1)$. With $\Lambda>0$, jumps of both signs and
  $\eta_1>1$, still exactly one $\theta$ has the property for each $r$
  (`JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted_kou`). Nothing
  is said about the times after $T$. -/)]
  MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted

attribute [blueprint "def:jump-diffusion-log-return"
  (title := "Jump-diffusion log-return")
  (statement := /-- On the canonical space $\mathbb R \times \mathbb N \times \mathbb R^{\mathbb N}$,
  the log-return over a time $\tau$ of a jump diffusion with drift $b$ and volatility $\sigma$:
  $b\tau + \sigma\sqrt\tau\,\omega_1 + \sum_{i < \omega_2} \omega_{3,i}$, a Gaussian part and
  the sum of the first $\omega_2$ jumps. -/)]
  MathFinLib.jumpDiffusionLogReturn

attribute [blueprint "def:merton-spot"
  (title := "The compensated spot after n jumps")
  (statement := /-- $S_0\,e^{-k\Lambda}(1+k)^n$: the spot of Merton's jump-diffusion given $n$
  jumps, where $k$ is the mean relative jump and $\Lambda$ the mean number of jumps. -/)]
  MathFinLib.mertonSpot

attribute [blueprint "thm:merton-series"
  (title := "Merton's series for a call")
  (statement := /-- The jump-diffusion call price, the mean over a Poisson number of jumps of the
  Black--Scholes price given that number, is $\sum_{n\ge0} e^{-\Lambda}\Lambda^n/n!\;C_n$, with
  $C_n$ the Black--Scholes call at the compensated spot and the volatility $\sqrt{\sigma^2 +
  n\delta^2/T}$. -/)]
  MathFinLib.mertonCallFormula_eq_tsum

-- ===== valuation/term: Term structures =====

attribute [blueprint "thm:schwartz-commodity-futures"
  (title := "Schwartz commodity futures price")
  (statement := /-- With the log spot in its Ornstein–Uhlenbeck Wiener representation $\ln S_T
  = m_T + \sigma\int_0^T e^{-\kappa(T-s)}\,dB_s$ and $\kappa > 0$, the expected terminal spot
  is the closed form $\exp(m_T + v_T/2)$. For continuous Brownian paths the representation is almost
  surely the value at $T$ of the solution of $dx = \kappa(\theta - x)\,dt + \sigma\,dB$
  (`Rates.shortRate_ae_eq_gaussRatePath`). -/)]
  MathFinLib.schwartzFuturesPrice_eq_integral

attribute [blueprint "thm:interest-rate-parity"
  (title := "Covered interest-rate parity")
  (statement := /-- In a finite-state market whose prices value the domestic bond at
  $e^{-r_dT}$ and the foreign bond, in domestic currency, at $Se^{-r_fT}$, the forward paying
  $S_T - F$ at $T$ is worth zero if and only if $F = Se^{(r_d-r_f)T}$. Under the Garman–Kohlhagen
  lognormal law at drift $r_d - r_f$ this $F$ is also the expected terminal spot
  (`covered_eq_uncovered_interest_parity`). -/)]
  MathFinLib.market_covered_interest_parity

attribute [blueprint "def:fx-forward"
  (title := "The cost-of-carry forward")
  (statement := /-- $\mathsf{fxForward}(S, r_d, r_f, T) = Se^{(r_d-r_f)T}$: the forward, for
  delivery at $T$, of one unit of an asset at spot $S$ carrying a continuously compounded rate
  $r_d$ against a carry yield $r_f$. In its FX reading (the foreign rate in the yield slot) it
  is derived from no-arbitrage (`covered_interest_parity`) and equal to the risk-neutral
  expected terminal (`uncovered_interest_parity`); the commodity cost-of-carry forward with a
  continuous convenience yield $\delta$ is the same formula. -/)]
  MathFinLib.fxForward

attribute [blueprint "thm:futures-basis-convergence"
  (title := "Contango, backwardation and basis convergence")
  (statement := /-- For the cost-of-carry forward $F(T) = Se^{(r-\delta)T}$ with $S > 0$ — the
  library's `fxForward`, the convenience yield $\delta$ in the foreign-rate slot — the forward
  is above the spot exactly when $\delta < r$ (contango) and below it exactly when
  $r < \delta$ (backwardation, `fxForward_backwardation_iff`), the maturity curve is strictly
  increasing exactly when $r > \delta$ (`fxForward_strictMono_iff`), and the spot-minus-forward
  basis $S - F(T)$ vanishes at $T = 0$ and tends to $0$ as $T \to 0^+$
  (`fxForward_basis_tendsto_zero`). The curve is the deterministic-rate forward; futures agree
  with it only under deterministic rates (`thm:futures-forward-convexity` is the gap). -/)]
  MathFinLib.fxForward_contango_iff

attribute [blueprint "thm:key-rate-duration"
  (title := "Key-rate durations")
  (statement := /-- For a coupon bond on a curve of annually compounded key rates, at a flat
  curve $k \equiv y$ with $1 + y \ne 0$, the key-rate partial derivatives of the price sum to
  the derivative of the flat-yield price: $\sum_j \partial P/\partial k_j = dP/dy$ (dollar
  durations; divide by $-P$ for durations). -/)]
  MathFinLib.sum_deriv_keyRate_eq_deriv_bondPriceDisc

attribute [blueprint "thm:key-rate-grid-interpolation"
  (title := "Interpolation between key-rate tenors")
  (uses := ["thm:key-rate-duration"])
  (statement := /-- On a strictly increasing tenor grid the curve interpolates consecutive key
  rates affinely, with weight $(u-\tau_m)/(\tau_{m+1}-\tau_m)$ at date $u$. -/)]
  MathFinLib.TenorGrid.piecewiseLinear_rate_between

attribute [blueprint "def:hjm-model"
  (title := "Heath–Jarrow–Morton model")
  (statement := /-- An HJM model on $[0,H]$ over a Brownian motion $B$: forward rates $f(t,T)$
  with drift $\alpha$ and volatility $\sigma$ satisfying $f(t,T) = f(0,T) + \int_0^t
  \alpha(s,T)\,ds + \int_0^t \sigma(s,T)\,dB_s$ almost surely, for $t \le T$ and $t \le H$. -/)]
  MathFinLib.HJM.HJMModel

attribute [blueprint "thm:hjm-log-bond-dynamics"
  (title := "HJM log-bond dynamics")
  (uses := ["thm:stochastic-fubini-process", "def:hjm-model"])
  (statement := /-- In a regular HJM model, $d\log P(t,T) = (r_t - \alpha^*(t,T))\,dt -
  \sigma^*(t,T)\,dB_t$ on $[0,T]$: the integral equation holds almost surely for all $t \le T$ at
  once. -/)]
  MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_log_bond

attribute [blueprint "thm:hjm-bond-dynamics"
  (title := "HJM bond-price dynamics")
  (uses := ["thm:hjm-log-bond-dynamics", "thm:ito-formula-predictable-coefficients",
    "def:hjm-model"])
  (statement := /-- In a regular HJM model, $dP/P = (r - \alpha^* + \tfrac12\sigma^{*2})\,dt -
  \sigma^*\,dB$ up to maturity; the discounted bond has the drift without $r$
  (`hasItoDifferential_discountedBond`). -/)]
  MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bond

attribute [blueprint "thm:hjm-bond-market"
  (title := "The HJM bond market has a pricing measure")
  (uses := ["thm:hjm-bond-dynamics", "def:market", "def:pricing-measure"])
  (statement := /-- In a regular HJM model with $\alpha^*(s,T) = \tfrac12\sigma^*(s,T)^2$ for $s
  \le T$ and a bounded integrated volatility $\sigma^*(\cdot,T)$, for a maturity $T \le H$, the
  model's measure is a pricing measure of the market of the $T$-bond and the bank account. -/)]
  MathFinLib.HJM.HJMModel.IsRegular.isPricingMeasure_bondMarket

attribute [blueprint "thm:hjm-drift-condition"
  (title := "HJM drift condition")
  (uses := ["thm:hjm-bond-dynamics", "def:hjm-model",
    "thm:ito-process-local-martingale-iff-zero-drift"])
  (statement := /-- In a regular HJM model with drift and volatility continuous in the maturity,
  the discounted bonds of all maturities up to $H$, stopped at maturity, are local martingales of
  the completed filtration if and only if, outside one null set, $\alpha(s,u) =
  \sigma(s,u)\,\sigma^*(s,u)$ for $s < H$, $s \le u \le H$. -/)]
  MathFinLib.HJM.HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq

attribute [blueprint "thm:hjm-affine-models"
  (title := "HJM with exponential volatility gives the Hull–White bond")
  (uses := ["def:hjm-model", "thm:zero-coupon-bond-price"])
  (statement := /-- In an HJM model with exponential volatility, the integrated drift condition
  and a compatible initial curve, the bond has the Hull–White exponential-affine form
  almost surely at each observation in the model horizon. The deterministic forcing is
  continuous and the forward curve at that observation is jointly measurable. -/)]
  MathFinLib.HJM.HJMModel.HasExponentialVol.bond_affine

attribute [blueprint "thm:ho-lee-hjm"
  (title := "The Ho–Lee model in HJM form")
  (statement := /-- The Ho–Lee model, with constant forward volatility $\sigma$, is an HJM model on
  $[0,H]$, and its forward drift satisfies the drift condition $\alpha(s,u) =
  \sigma(s,u)\,\sigma^*(s,u)$ for $s \le u$. This verifies the condition for this model; the HJM
  theorem that no arbitrage forces it is `thm:hjm-drift-condition`. -/)]
  MathFinLib.HJM.hoLee_drift_condition

attribute [blueprint "thm:zero-coupon-bond-price"
  (title := "The zero-coupon bond price is a price")
  (statement := /-- In any market whose numéraire is the money market $e^{rt}$, under any
  probability measure, the flat-rate value $\sum_i w_i e^{-rT_i}$ of a zero-coupon portfolio
  is the market price of the schedule of fixed cash flows $w_i$ at $T_i$; and in any market whose
  numéraire is $(1+y)^{\lfloor t\rfloor}$ the annually compounded price $\sum_i c_i/(1+y)^{t_i}$
  of a coupon bond is the price of its cash flows. The numéraire is deterministic, so the
  deflator is a discount curve (`value_fixedFlows_deterministic`), and the deterministic bond
  market is a market priced by every probability measure
  (`isPricingMeasure_deterministicMarket`). Stochastic short rates are not covered. -/)]
  MathFinLib.Rates.bondPortfolioValue_eq_price

attribute [blueprint "thm:bond-immunization"
  (title := "Duration and immunization")
  (statement := /-- If the duration-weighted values of an asset and a liability bond portfolio
  agree at the rate $r$, the derivative in $r$ of their net value is zero there. -/)]
  MathFinLib.bondPortfolio_immunization_first_order

attribute [blueprint "thm:vasicek-short-rate-law"
  (title := "The Vasicek short rate is Gaussian")
  (statement := /-- For a pre-Brownian motion $B$ and $\kappa > 0$, the short rate in its Wiener
  representation $r_T = r_0e^{-\kappa T} + \theta(1 - e^{-\kappa T}) +
  \sigma\int_0^T e^{-\kappa(T-s)}\,dB_s$ has the law $N\big(r_0e^{-\kappa T} + \theta(1 -
  e^{-\kappa T}),\ \sigma^2(1 - e^{-2\kappa T})/(2\kappa)\big)$. For continuous paths it is
  almost surely the value at $T$ of the solution of the rate equation
  (`Rates.shortRate_ae_eq_gaussRatePath`). -/)]
  MathFinLib.vasicekShortRate_hasLaw_gaussian

attribute [blueprint "thm:vasicek-integrated-rate"
  (title := "The integral of the Gaussian short rate")
  (statement := /-- Let $B$ be a Brownian motion with continuous paths, $\theta$ continuous and
  $\kappa > 0$, and let $r$ be the solution of $dr = (\theta(t) - \kappa r)\,dt + \sigma\,dB$,
  $r_0$ constant. Then almost surely
  $\int_0^T r_s\,ds = \int_0^T \alpha(s)\,ds + \sigma\int_0^T \frac{1 -
  e^{-\kappa(T-u)}}{\kappa}\,dB_u$, with $\alpha$ the solution of $\alpha' = \theta -
  \kappa\alpha$, $\alpha(0) = r_0$. So the bond price, the conditional expectation of the discount
  factor of the solution, is the affine formula (`Rates.bondPrice_gaussRatePath`). The Ho–Lee
  rate, $\kappa = 0$, is `Rates.setIntegral_gaussRatePath_ae_eq_bondRate`. -/)]
  MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_integratedRate

attribute [blueprint "thm:vasicek-bond-pde"
  (title := "The Vasicek bond price solves the term-structure equation")
  (statement := /-- For $\kappa \ne 0$, $u(\tau, r) = A(\tau)e^{-B(\tau)r}$ with the Vasicek
  loadings satisfies $-\partial_\tau u + \kappa(\theta - r)\partial_r u +
  \tfrac12\sigma^2\partial_r^2 u - ru = 0$. -/)]
  MathFinLib.vasicekBondFormula_solves_pde

attribute [blueprint "thm:vasicek-market"
  (title := "The Vasicek bond market")
  (statement := /-- For a pre-Brownian motion $B$, the market of the bank account
  $N_t = \exp\int_0^t r$ of the Vasicek short rate as numéraire and the zero-coupon bond of
  maturity $T$ as the one asset, under the natural filtration of $B$, is priced by the reference
  measure at the horizon $T$: the deflated bond is $\mathbb{E}[\exp(-\int_0^T r) \mid
  \mathcal{F}_t]$ almost surely, a martingale; and the price of a unit payment at $T$ is
  $A(T)e^{-B(T)r_0}$. The model is specified under the pricing measure (no physical measure), the
  market uses $\mathcal{F}_t$-measurable representatives of the Wiener integrals, and uniqueness
  of the pricing measure is not proved. -/)]
  MathFinLib.Rates.isPricingMeasure_vasicekMarket

attribute [blueprint "thm:vasicek-price-solves-pde"
  (title := "The Vasicek market price solves the Vasicek PDE")
  (statement := /-- For $\kappa > 0$, let $u(\tau, r)$ be the value of one unit at maturity
  $\tau$ in the Vasicek market started at rate $r$. At every positive maturity it satisfies
  $-\partial_\tau u + \kappa(\theta-r)\partial_r u + \tfrac12\sigma^2\partial_r^2 u - ru = 0$.
  The derivatives are transported through the affine formula on a neighbourhood. -/)]
  MathFinLib.Rates.vasicekBondPrice_solves_pde

attribute [blueprint "thm:immunization-market-price"
  (title := "Immunization for market prices")
  (statement := /-- In a family of markets $M_r$ with numéraire $e^{rt}$, if two zero-coupon
  portfolios have equal duration-weighted values at $r$, the derivative in $r$ of the difference
  of the market prices of their cash-flow schedules is zero. -/)]
  MathFinLib.Rates.price_immunization_first_order

attribute [blueprint "thm:key-rate-market-price"
  (title := "Key-rate durations for market prices")
  (statement := /-- In a family of markets $M_y$ with numéraire $(1+y)^{\lfloor t\rfloor}$, at a
  flat curve $y$ with $1 + y \ne 0$ the key-rate partials of a coupon bond sum to the derivative
  in $y$ of the market price of its cash-flow schedule. -/)]
  MathFinLib.Rates.sum_deriv_keyRate_eq_deriv_price

attribute [blueprint "thm:lmm-forward-martingale"
  (title := "LIBOR market model forward martingale")
  (statement := /-- The rate $L_t=(P(t,S)/P(t,T)-1)/\delta$ frozen at fixing $S$
  is a martingale under the payment-date forward measure. The discount factors at
  fixing and payment are integrable, the payment discount is measurable, and the
  discount factors up to fixing and at payment are positive. Conditional payment
  discounts up to fixing are positive almost surely, and each rate multiplied by the
  payment discount is integrable. Lognormality is not required. -/)]
  MathFinLib.Contracts.martingale_forwardLibor

attribute [blueprint "thm:lmm-construction"
  (title := "Existence of a LIBOR market model")
  (uses := ["thm:lmm-forward-martingale", "thm:black76-caplet", "thm:forward-measure",
    "thm:girsanov-brownian-characterisation", "thm:ito-formula-family-c12"])
  (statement := /-- Let $B$ be a Brownian motion with continuous paths of a filtration whose
  time-zero $\sigma$-algebra contains the null sets. Given tenor dates $T_0<\dots<T_n$, positive
  accruals $\delta_k$, positive initial rates $L_k(0)$ and continuous deterministic volatilities
  $\sigma_k(t)$, there are a positive adapted deflator $D$ with $D(0)=1$, bond prices
  $P(t,T)=E[D(T)\mid\mathcal F_t]/D(t)$ and, for each rate, a Brownian motion $W_k$ of the same
  filtration under the forward measure of the payment date $T_{k+1}$, such that the bond-implied
  forward rate over $(T_k,T_{k+1}]$ is a martingale of that measure, equal before fixing to
  $L_k(0)\exp(\int_0^t\sigma_k\,dW_k-\tfrac12\int_0^t\sigma_k^2\,ds)$, and, if $\int_0^{T_k}\sigma_k^2\,ds>0$, the
  caplet on it with a positive strike is worth $P(0,T_{k+1})$ times Black's formula with total
  volatility $(\int_0^{T_k}\sigma_k^2\,ds)^{1/2}$, for every $k$ at once. The rates are built under the terminal measure by backward induction, each
  log rate an integral with a bounded drift that depends only on the later rates. One Brownian
  factor drives all rates. -/)]
  MathFinLib.Contracts.LiborMarketData.exists_liborMarketModel

attribute [blueprint "thm:black76-caplet"
  (title := "Black's caplet formula, given a lognormal forward rate")
  (statement := /-- If the simple rate $L(T_0,T_1)$ is lognormal under the $T_1$-forward
  measure (a hypothesis, not derived from a rate model), the caplet is worth
  $P(0,T_1)\,\delta\,[F\Phi(d_1) - K\Phi(d_2)]$. -/)]
  MathFinLib.Contracts.value_caplet_black76

attribute [blueprint "thm:hull-white-bond-option"
  (title := "Hull–White bond options and caplets")
  (statement := /-- In the Hull–White short-rate model ($\kappa > 0$, $\sigma \ne 0$, continuous
  target $\theta$, driven by a pre-Brownian motion), where the underlying of the option at $T_0 > 0$
  is the model's price of the zero-coupon bond maturing at $T_1 > T_0$, the European put on that
  bond with strike $k > 0$ is worth $k\,P(0,T_0)\,\Phi(-d_2) - P(0,T_1)\,\Phi(-d_1)$, with total
  volatility the Vasicek bond loading $B(T_1 - T_0)$ times the standard deviation of the short rate
  at $T_0$. The caplet on the simple rate of the same period is $1 + \delta K$ such puts at strike
  $1/(1+\delta K)$, given the model that ties the rate to the bond and integrability of the
  discounted payoff (`value_caplet_hullWhite`). The lognormality that `thm:black76-caplet` assumes
  is derived here. -/)]
  MathFinLib.Contracts.value_bondPut_hullWhite

attribute [blueprint "thm:jamshidian-swaption"
  (title := "Jamshidian: a Hull--White swaption is a portfolio of bond puts")
  (uses := ["thm:hull-white-bond-option"])
  (statement := /-- In the Hull--White model, for payment dates after the expiry and $K\delta \ge 0$,
  exactly one short rate $r^*$ puts the coupon bond at par, and the payer swaption is worth
  $\sum_i c_i$ puts on $P(T_0,T_i)$ struck at $P(T_0,T_i;r^*)$, with $c_i = K\delta$ before the last
  date and $1 + K\delta$ at it. -/)]
  MathFinLib.Contracts.value_payerSwaption_hullWhite

attribute [blueprint "thm:black-swaption"
  (title := "Black's swaption formula")
  (statement := /-- In a swap model, under the annuity measure, if the swap rate fixing at $T_0$ is
  lognormal with forward $F$ and volatility $\sigma'$, the European payer swaption with strike $K$
  is worth the annuity times $F\,\Phi(d_1) - K\,\Phi(d_2)$ (`blackPayerSwaption`). The lognormal law
  of the swap rate is a hypothesis; no short-rate model is shown to satisfy it. -/)]
  MathFinLib.Contracts.value_payerSwaption_black

attribute [blueprint "thm:affine-bond-pde"
  (title := "Affine bond prices solve the term-structure equation")
  (statement := /-- In a one-factor affine short-rate model with drift $\kappa(\theta - r)$ and
  variance $\alpha + \beta r$, if the loadings satisfy the Riccati equations
  $A' = -\kappa\theta B + \tfrac12\alpha B^2$ and $B' = 1 - \kappa B - \tfrac12\beta B^2$ at
  $\tau$, then $u(\tau, r) = \exp(A(\tau) - B(\tau)r)$ satisfies $-\partial_\tau u +
  \kappa(\theta - r)\partial_r u + \tfrac12(\alpha + \beta r)\partial_r^2 u - ru = 0$ at
  $(\tau, r)$. That the Riccati system characterises the bond price (Duffie--Kan) is not
  proved. -/)]
  MathFinLib.affineBondPrice_solves_pde

attribute [blueprint "thm:cir-bond-loadings"
  (title := "CIR bond-price loadings")
  (statement := /-- The closed-form CIR loadings $A$ and $B$ of the affine bond price
  $P(0,T) = \exp(A(T) - B(T)r_0)$ solve the Riccati system $B' = 1 - \kappa B - \tfrac12\sigma^2B^2$,
  $A' = -\kappa\theta B$, for $\sigma \ne 0$. They give the instantaneous forward rate
  $f(0,T) = -\partial_T\log P(0,T) = \kappa\theta B(T) + (1 - \kappa B(T) -
  \tfrac12\sigma^2B(T)^2)\,r_0$ (`hasDerivAt_neg_log_cirBondFormula`). The bond price is the affine
  closed form, checked against its equations; for $\kappa,\theta,r_0\ge 0$ it is the expectation of
  $\exp(-\int_0^T r)$ for the CIR process (`Rates.cirBondPrice_eq`). -/)]
  MathFinLib.hasDerivAt_cirBond_riccati

attribute [blueprint "thm:cir-bond-expectation"
  (title := "The CIR bond formula is a discounted expectation")
  (statement := /-- Let $V$ solve $dV=\kappa(\theta-V)\,dt+\xi\sqrt V\,dB$ on $[0,T]$ from a constant
  $V_0\ge0$, with $\kappa\theta\ge 0$ and $\xi\ne 0$. Then
  $\mathbb E[e^{-\int_0^T V_s\,ds}]=\exp(A(T)-B(T)V_0)$ with the CIR loadings at $\sigma=\xi$. The
  Feller condition is not assumed. Given the information at $t\le T$ the discount factor has the
  conditional expectation $e^{-\int_0^t V_s\,ds}\exp(A(T-t)-B(T-t)V_t)$
  (`Rates.cirBondPrice_condExp`). If $V$ solves the equation on every horizon, the formula is the
  price of the zero-coupon bond in the market of the CIR short rate
  (`Rates.price_zeroCouponBond_cir`). -/)]
  MathFinLib.Rates.cirBondPrice_eq

attribute [blueprint "thm:cir-bond-pde"
  (title := "The CIR bond price solves the CIR term-structure equation")
  (statement := /-- For $\sigma \ne 0$, $u(\tau, r) = \exp(A(\tau) - B(\tau)r)$ with the CIR
  loadings satisfies $-\partial_\tau u + \kappa(\theta - r)\partial_r u +
  \tfrac12\sigma^2r\,\partial_r^2 u - ru = 0$: the affine equation with $(\alpha, \beta) =
  (0, \sigma^2)$, as the Vasicek bond price is the instance $(\sigma^2, 0)$. -/)]
  MathFinLib.cirBondFormula_solves_pde

attribute [blueprint "thm:cms-convexity-adjustment"
  (title := "CMS convexity adjustment in the linear terminal swap-rate model")
  (statement := /-- In a swap model with a $T_p$-bond of the same discount factor, the expected swap
  rate under the $T_p$-forward measure exceeds today's par rate $S_0$ by
  $\frac{A(0)}{P(0,T_p)}\mathrm{Cov}^A(S, R)$, with $R = P(T_0,T_p)/A(T_0)$ and $\mathrm{Cov}^A$ the
  annuity-measure covariance (`cms_adjustment_eq_covariance`). If $R = a + \beta S$ (the linear
  terminal swap-rate model, a hypothesis, not derived from a term-structure model) and $S$ is
  square-integrable under the annuity measure, the gap is $\frac{A(0)\beta}{P(0,T_p)}
  \mathrm{Var}^A(S)$, nonnegative for $\beta \ge 0$. -/)]
  MathFinLib.Contracts.SwapModel.cms_adjustment_linear

attribute [blueprint "def:simple-forward-rate"
  (title := "Simple forward rate")
  (statement := /-- The rate $(P_1/P_2 - 1)/\delta$ that two discount factors imply for the period
  of length $\delta$ between their dates. -/)]
  MathFinLib.fraForwardRate

attribute [blueprint "def:payer-swap"
  (title := "Value of a payer swap")
  (statement := /-- $P_0 - P_n - K A$: the floating leg less the fixed rate $K$ times the annuity
  $A$ of the payment dates. -/)]
  MathFinLib.payerSwapValue

attribute [blueprint "thm:payer-swap-value"
  (title := "A payer swap priced as a contract")
  (statement := /-- On a deterministic discount curve $P$ with accrual $\delta \ne 0$, the contract
  that receives the simple forward rates of the curve and pays the fixed rate $K$ is worth $P(T_0) -
  P(T_n) - K\,\delta\sum_i P(T_i)$ under every probability measure. -/)]
  MathFinLib.Contracts.value_payerSwap

attribute [blueprint "def:level-annuity"
  (title := "Level annuity")
  (statement := /-- $\sum_{i=1}^n c\,e^{-r i\Delta t}$: the value of $n$ equal payments $c$ at the
  times $i\Delta t$, at the constant rate $r$. -/)]
  MathFinLib.annuityValue

attribute [blueprint "thm:level-annuity-value"
  (title := "A level annuity priced as a contract")
  (statement := /-- The contract paying $c$ at $\Delta t, \dots, n\Delta t$, discounted on the flat
  curve at the rate $r$, has the annuity as its present value along every scenario. -/)]
  MathFinLib.Contracts.pathPV_fixedFlows_zcbPrice

attribute [blueprint "def:bond-duration"
  (title := "Duration of a bond portfolio")
  (statement := /-- $\sum_i w_i (T_i - t)\,e^{-r(T_i-t)}$: minus the derivative of the value of the
  portfolio in the rate, that is its duration times its value. -/)]
  MathFinLib.bondPortfolioDur

attribute [blueprint "def:bond-convexity"
  (title := "Convexity of a bond portfolio")
  (statement := /-- $\sum_i w_i (T_i - t)^2 e^{-r(T_i-t)}$: the second derivative of the value of
  the portfolio in the rate, that is its convexity times its value. -/)]
  MathFinLib.bondPortfolioConv

attribute [blueprint "thm:second-order-immunization"
  (title := "Second-order immunization")
  (statement := /-- If the convexities times values of an asset and a liability portfolio agree at
  the rate $r$, the second derivative in the rate of the difference of their values is zero at $r$.
  Matching durations is the separate first-order condition. -/)]
  MathFinLib.bondPortfolio_immunization_second_order

attribute [blueprint "def:vasicek-bond-coefficient"
  (title := "The Vasicek bond coefficient")
  (statement := /-- $B(\tau) = (1 - e^{-\kappa\tau})/\kappa$: the sensitivity of the logarithm of a
  bond price to the short rate in a model with mean reversion $\kappa$. -/)]
  MathFinLib.vasicekBondB

-- ===== valuation/default: Credit =====

attribute [blueprint "thm:cva-is-price"
  (title := "CVA is the price of the default loss")
  (statement := /-- A default-loss claim pays loss given default times positive exposure at
  the first default by maturity. When the claim reads the default indicator and exposure from
  the market's assets, the market has the specified deterministic deflator, and the pricing
  law is the product of the exposure and default laws, the price of the integrable deflated
  loss is the product-space CVA. -/)]
  MathFinLib.CVA.price_defaultLoss_eq_cva

attribute [blueprint "def:net-ex-dividend-value"
  (title := "Ex-dividend mark of a finite netting set")
  (uses := ["def:ex-dividend-price"])
  (statement := /-- Sum the clean ex-dividend prices of a finite book of signed cashflow claims
  under one valuation law. The positive part of the aggregate signed mark is the exposure.
  The deflated aggregate mark is the conditional value of the aggregate deflated remaining
  payments when the individual deflated remainders are integrable. -/)]
  MathFinLib.Market.netExDividendValue

attribute [blueprint "thm:netting-exposure"
  (title := "Netting does not raise expected exposure")
  (uses := ["def:net-ex-dividend-value"])
  (statement := /-- If the ex-dividend marks of the trades of a finite book are integrable at a date
  under the scenario law, the expected exposure of the net mark at that date is at most the sum of
  the expected exposures of the trades. -/)]
  MathFinLib.Market.expectedExposure_netExDividendValue_le

attribute [blueprint "thm:contract-exposure-scenario-version"
  (title := "Scenario exposure is invariant across conditional pricing versions")
  (uses := ["def:net-ex-dividend-value"])
  (statement := /-- Let a scenario probability be absolutely continuous on the valuation-date
  information with respect to a finite valuation law. Assume the deflated trade remainders
  and deflated candidate mark are integrable under the latter law, with matching book
  integrals on known events. The candidate is known at valuation and scenario-integrable.
  It gives the same expected exposure and interior-level potential future exposure as the
  clean mark, allowing for a fixed collateral balance. -/)]
  MathFinLib.Market.exposureMeasures_netExDividendValue_eq_of_setIntegral_eq

attribute [blueprint "thm:joint-cva-grid"
  (title := "Default-loss valuation on exact default dates")
  (uses := ["def:contract-value", "thm:cva-is-price"])
  (statement := /-- On a common outcome space for market exposure and default, the default-loss
  claim pays at the first default by maturity, using the deflator and positive exposure on
  that date. If all defaults by maturity lie on a finite set, its value is loss given default
  times the sum of the integrals of the discounted positive exposures on their respective
  exact-date default events. The datewise discounted exposures must be integrable. -/)]
  MathFinLib.CVA.valueOfDefaultLoss_eq_grid

attribute [blueprint "thm:wrong-way-grid-cva"
  (title := "Wrong-way risk correction on a default grid")
  (uses := ["thm:joint-cva-grid"])
  (statement := /-- Under a probability law and square integrability of the datewise deflated
  positive exposures, each date term is its mean deflated exposure times its default mass
  plus the covariance of the deflated exposure and that date's default indicator. With a
  stochastic deflator the covariance includes any dependence of the deflator on default. -/)]
  MathFinLib.CVA.valueOfDefaultLoss_eq_grid_add_covariance

attribute [blueprint "thm:cds-spread-exposure-correction"
  (title := "One-period CDS spread and the dependence correction")
  (uses := ["thm:wrong-way-grid-cva"])
  (statement := /-- On one accrual period starting at zero, suppose all defaults through
  maturity occur at its end date. For deterministic discounting and nonzero risky annuity,
  the CDS par spread times risky annuity times expected exposure is the marginal CVA estimate.
  The exact value adds loss given default times the covariance of deflated positive exposure
  and the end-date default indicator. -/)]
  MathFinLib.CVA.valueOfDefaultLoss_eq_cdsParSpread_add_covariance

attribute [blueprint "thm:netted-first-to-default-closeout"
  (title := "First-to-default CVA and DVA from a cashflow book")
  (uses := ["def:net-ex-dividend-value", "thm:joint-cva-grid"])
  (statement := /-- The net collateral residual is the clean ex-dividend book value less signed
  collateral. At the counterparty's strict first default, the positive part of this residual
  contributes CVA; at the bank's strict first default the opposite sign contributes DVA.
  On a finite exact default grid, the signed adjustment is the difference of the two discounted
  loss sums on their first-default events. The deflated collateral and each trade's deflated
  remainder are integrable on each grid date. Simultaneous defaults give zero adjustment. -/)]
  MathFinLib.Market.counterpartyCloseout_eq_grid

attribute [blueprint "thm:counterparty-collateral-monotone"
  (title := "Collateral raises the signed counterparty adjustment")
  (uses := ["thm:netted-first-to-default-closeout"])
  (statement := /-- With nonnegative losses given default and integrable discounted losses, the
  signed first-to-default adjustment does not decrease when the signed collateral balance
  increases. -/)]
  MathFinLib.Market.counterpartyCloseout_mono_margin

attribute [blueprint "thm:unilateral-cva"
  (title := "Credit valuation adjustment")
  (statement := /-- With exposure $V_s = m(s) + \sigma(s)\sqrt s\,Z$, $Z \sim N(0,1)$,
  independent of a default time with continuous hazard $h \ge 0$ (no wrong-way risk), and $D$,
  $m$, $\sigma$ measurable and bounded with $\sigma > 0$, the default-loss claim has value
  $\mathrm{CVA} = \mathrm{LGD}\int_0^T
  D(s)\,[m(s)\Phi(d_s) + \sigma(s)\sqrt s\, \varphi(d_s)]\,h(s)Q(s)\,ds$, $d_s =
  m(s)/(\sigma(s)\sqrt s)$. Only the marginal laws of the exposure enter; no exposure dynamics
  are modelled. -/)]
  MathFinLib.CVA.cva_gaussian

attribute [blueprint "def:merton-default-probability"
  (title := "Merton's default probability")
  (statement := /-- The risk-neutral probability that a firm whose value follows the Black–Scholes
  dynamics with volatility $\sigma_V$ ends below its debt face value $F$ at maturity $T$:
  $\mathrm{PD} = \Phi(-d_2)$, with $d_2$ the distance to default, the same $\Phi(-d_2)$ that
  prices the cash-or-nothing put on the firm value. -/)]
  MathFinLib.kmvPD

attribute [blueprint "thm:merton-structural-default"
  (title := "Merton's structural model of default")
  (statement := /-- Under the Black–Scholes lognormal hypothesis for the firm value, $V_T =
  V_0\exp((r - \tfrac12\sigma_V^2)T + \sigma_V\sqrt{T}\,Z)$, the KMV default probability
  $\Phi(-d_2)$ equals $1 - Q(V_T > F)$, one minus the risk-neutral probability that the firm
  value exceeds the debt face value $F$ at maturity; equivalently $1 - \mathrm{PD} =
  \Phi(d_2)$ (`kmv_survival_eq_Phi_d2`). Default at maturity only: first passage (Black–Cox)
  is not covered. -/)]
  MathFinLib.kmvPD_eq_one_sub_survival_probability

attribute [blueprint "thm:merton-calibration"
  (title := "Unique Merton calibration from equity value and volatility")
  (statement := /-- For positive equity value $E_0$, initial relative equity volatility
  $\sigma_E$, debt face $F$ and maturity $T$, there is exactly one positive firm value and
  annualized volatility $(V_0,\sigma_V)$ whose Merton market equity price is $E_0$ and whose
  initial `equityVolatility` is $\sigma_E$. The rate and physical drift are arbitrary real
  numbers. The coefficient is $\sigma_V V_0\Phi(d_1)/E_0$; the companion equity-dynamics
  theorem derives its physical instantaneous-diffusion interpretation. -/)]
  MathFinLib.Contracts.Merton.calibration_existsUnique_market_equityVolatility

attribute [blueprint "thm:credit-portfolio-is-merton"
  (title := "The one-factor credit portfolio is Merton's")
  (statement := /-- With the standardised log firm value
  $\sqrt\rho\,M + \sqrt{1-\rho}\,\varepsilon$,
  $M$ measurable and $\varepsilon$ a standard normal independent of $M$, a Merton name
  defaults at $T$ when $V_T < F$; given $M$ it does so with probability
  $\Phi\big((\Phi^{-1}(\mathrm{PD}) - \sqrt\rho\,M)/\sqrt{1-\rho}\big)$, that is
  `oneFactorPD` of the Merton default probability $\mathrm{PD} = $ `kmvPD`
  (`condDefault_eq_oneFactorPD`, an almost-sure identity of the conditional expectation of the
  default indicator given $\sigma(M)$). One name; the loss of a pool or a tranche is not
  covered. -/)]
  MathFinLib.condDefault_eq_oneFactorPD

attribute [blueprint "def:hazard-survival"
  (title := "Survival curve of a hazard rate")
  (statement := /-- The survival probability $S(t) = e^{-\int_0^t h}$ of a deterministic hazard
  rate $h$: the credit curve that discounts the premium and protection legs of a default swap and
  the exposure of a counterparty. -/)]
  MathFinLib.survivalFromIntensity

attribute [blueprint "thm:intensity-default-model"
  (title := "Intensity model of default")
  (statement := /-- For a continuous positive hazard rate $h$ with $\int_0^\infty h = \infty$
  and a unit-exponential random variable $\xi$, the default time $\tau = \Lambda^{-1}(\xi)$
  with $\Lambda(t) = \int_0^t h$ has survival probability $P(\tau > t) = e^{-\Lambda(t)}$. The
  intensity is deterministic; `Cox.defaultTime` has the default time of a random one. -/)]
  MathFinLib.Cox.cox_survival_timeVarying

attribute [blueprint "def:cox-default-time"
  (title := "Default time of a hazard process")
  (statement := /-- For a cumulative hazard $\Lambda$ and a level $\xi$, the infimum of the times
  $t\ge 0$ with $\Lambda_t\ge\xi$, and $\infty$, no default, if there is none. In the Cox model
  $\Lambda$ is random, and $\xi$ is a unit exponential variable independent of the market. -/)]
  MathFinLib.Cox.defaultTime

attribute [blueprint "thm:cox-default-construction"
  (title := "Default times with a random intensity")
  (statement := /-- Let $\Lambda$ be adapted to $(\mathcal F_t)$ and almost surely nonnegative,
  nondecreasing and right-continuous, for instance $\Lambda_t=\int_0^t h_s\,ds$ for a progressive
  intensity $h\ge 0$ whose integral is finite at every date. Let the clock be unit exponential and
  independent of $\mathcal F_t$. The default time $\tau$ then satisfies
  $P(\tau>t\mid\mathcal F_t)=e^{-\Lambda_t}$. On the product of the market with a clock every such
  $\Lambda$ has a default time (`Cox.condExp_lt_defaultTime_prod`). Conditioning also on the default
  history up to $s\le t$ gives $1_{\{\tau>s\}}e^{-(\Lambda_t-\Lambda_s)}$
  (`Cox.IsHazardProcess.condExp_lt_sup_defaultHistory`). -/)]
  MathFinLib.Cox.IsHazardProcess.condExp_lt_defaultTime

attribute [blueprint "thm:defaultable-claim-value"
  (title := "A claim subject to default is discounted at the short rate plus the intensity")
  (statement := /-- Let $\tau$ be the default time of a progressive intensity $h\ge 0$ with integral
  finite at every date, from a unit exponential clock independent of $\mathcal F_T$. Let the short
  rate $r$ be progressive and almost surely integrable up to $T$, of any sign, and let $X$ be a
  terminal claim on assets known at $T$. Then
  $\mathbb E[e^{-\int_0^T r}X1_{\{\tau>T\}}]=\mathbb E[e^{-\int_0^T(r+h)}X]$, and the two
  integrands are integrable together (`Cox.IsIntensity.integrable_defaultable_iff`). -/)]
  MathFinLib.Cox.IsIntensity.value_defaultable

attribute [blueprint "thm:cir-intensity-survival"
  (title := "A CIR intensity survives with the CIR bond formula")
  (statement := /-- Let the intensity be a solution $V$ on every horizon of
  $dV=\kappa(\theta-V)\,dt+\xi\sqrt V\,dB$ from a constant $V_0\ge0$, with $\kappa\theta\ge 0$ and
  $\xi\ne 0$. On the
  product with a unit exponential clock the default time satisfies
  $P(\tau>t)=\exp(A(t)-B(t)V_0)$ with the CIR loadings. -/)]
  MathFinLib.Cox.cir_survival_prod

attribute [blueprint "thm:cds-par-spread"
  (title := "CDS value and par spread")
  (statement := /-- For a default time with survival function $S$, deterministic discounting and a
  payment grid with nonzero risky annuity, the credit default swap bought at spread $s$ with
  recovery $R$ is worth zero exactly when $s$ is $(1-R)$ times the discounted grid default losses
  divided by the grid annuity. Under the Cox default time built from a continuous positive intensity
  with divergent cumulative hazard, the contract is worth $(1-R)$ times the losses less $s$ times
  the annuity (`value_cdsBuyer_coxDefaultTime`). Default is observed on the grid and premium accrued
  at default is not included. -/)]
  MathFinLib.Contracts.value_cdsBuyer_eq_zero_iff

attribute [blueprint "thm:merton-credit-spread"
  (title := "Merton's credit spread")
  (statement := /-- In the Black–Scholes market of the firm, under the Girsanov pricing measure, the
  market price $D$ of the defaultable zero-coupon bond of face $F$ is $F e^{-rT}\Phi(d_2) +
  V_0\Phi(-d_1)$ (the riskless value less the Black–Scholes put), and its credit spread
  $-\frac1T\log\frac{D}{Fe^{-rT}}$ is $-\frac1T\log\bigl(\Phi(d_2) + \frac{V_0e^{rT}}{F}
  \Phi(-d_1)\bigr)$ and nonnegative. Default at maturity only: first passage is not
  covered. -/)]
  MathFinLib.Contracts.Merton.creditSpread_defaultableZCB

-- ===== valuation/insurance: Life and insurance contracts =====

attribute [blueprint "def:survival-function"
  (title := "Survival function")
  (statement := /-- $S_X(t) = P(X > t)$, the probability that the age at death $X$ exceeds
  $t$. -/)]
  MathFinLib.SurvivalModel.survivalFunction

attribute [blueprint "def:survival-probability"
  (title := "Survival probability of a life aged x")
  (statement := /-- ${}_tp_x = P(X > x + t \mid X > x)$, the probability that a life alive at age
  $x$ lives $t$ more years: a conditional probability of the age at death $X$. The curtate and
  complete expectations of life are a series and an integral of it. -/)]
  MathFinLib.SurvivalModel.survive

attribute [blueprint "thm:premium-is-price"
  (title := "The life annuity-due is a contract value")
  (statement := /-- For a lifetime $\tau$ with the survival probabilities of a force of mortality
  $\mu$ at the dates $k < n$, the life annuity-due is the value, on the flat-rate discount, of
  the contract paying one at each date $k < n$ while the default indicator $1_{\tau \le k}$ is
  still zero. -/)]
  MathFinLib.lifeAnnuityDue_eq_value

attribute [blueprint "thm:life-insurance-epv"
  (title := "Whole-life insurance and the life annuity-due: A = 1 − d ä")
  (statement := /-- For a lifetime $\tau$ that is positive almost surely, with survival function
  $S(k) = Q(\tau > k)$, a flat rate $r > 0$ and $d = 1 - e^{-r}$, the expected present value of one
  paid at the end of the year of death satisfies
  $\sum_{k \ge 0} e^{-r(k+1)}\,(S(k) - S(k+1)) = 1 - d \sum_{k \ge 0} e^{-rk} S(k)$, the right-hand
  series being the life annuity-due. The term form, term insurance plus pure endowment, holds for
  every $r$ (`termInsurance_add_pureEndowment_eq`). -/)]
  MathFinLib.wholeLife_epv_eq

attribute [blueprint "thm:thiele-reserve"
  (title := "Thiele's differential equation")
  (statement := /-- For continuous force of interest $\delta$, force of mortality $\mu$, premium rate
  $\pi$ and death benefit $b$ on $[0, T]$, the prospective reserve $V(t)$, the discounted future
  death benefits less premiums plus the terminal payment (discounted by $e^{-\int \delta}$ times the
  survival factor of the force $\mu$, a probability when $\mu \ge 0$), satisfies
  $V'(t) = (\delta + \mu) V(t) + \pi - \mu b$ for $0 < t < T$. The discrete one-step recursion
  is a separate theorem, `MathFinLib.SurvivalModel.netReserve_recursion`. -/)]
  MathFinLib.hasDerivAt_thieleReserve

attribute [blueprint "thm:survival-model"
  (title := "Survival model and life tables")
  (statement := /-- For a lifetime random variable $X$ with survival function $S(t) = P(X > t)$ and a
  life that can reach age $x$, the conditional survival probability $_tp_x = P(X > x + t \mid X > x)$
  is $S(x+t)/S(x)$ and composes, $_{s+t}p_x = {}_sp_x\,{}_tp_{x+s}$; the curtate future lifetime
  $K(x) = \lfloor X - x \rfloor$ has $P(K(x) \ge k) = {}_kp_x$ and mass ${}_kp_x q_{x+k}$ when
  $X$ has no atoms; the complete, curtate and temporary expectations of life are $\int_0^\infty
  {}_tp_x\,dt$, $\sum_{k \ge 1} {}_kp_x$ and $\int_0^n {}_tp_x\,dt$ (given integrability); and the
  force of mortality $\mu = -(\log S)'$ rebuilds the survival function,
  ${}_tp_x = \exp(-\int_x^{x+t}\mu)$ (this tag is the last, `MathFinLib.survive_eq_exp_neg_integral_force`;
  the others are in `Insurance/SurvivalRelations.lean` and `Insurance/LifeExpectancy.lean`). The
  life-table quantities $l_x$, $e_x$ of a general table are not covered. -/)]
  MathFinLib.survive_eq_exp_neg_integral_force

attribute [blueprint "thm:panjer-recursion"
  (title := "Panjer recursion")
  (statement := /-- Let the claim count $N$ have a mass function $P(N = n)$ in the $(a,b,0)$ class,
  $p_n = (a + b/n)\,p_{n-1}$ for $n \ge 1$, be independent of i.i.d. claims $X_i$ with values in
  $\mathbb N$ almost surely and $P(X_0 = 0) = 0$, with $f(j) = P(X_0 = j)$. Then the law of the
  aggregate loss $S = \sum_{i \le N} X_i$ (the library's compound sum) is
  $P(S = s) = \sum_n P(N = n) f^{*n}(s)$ for every $s$, and for $s \ge 1$
  $P(S = s) = \sum_{j=1}^{s}(a + bj/s)\,f(j)\,P(S = s-j)$. The count and the claims are measurable;
  the case $f(0) > 0$ is not covered, and the Poisson count is the instance proved
  (`MathFinLib.measureReal_compoundSum_poisson`); binomial and negative binomial counts are not. -/)]
  MathFinLib.measureReal_compoundSum_panjer

attribute [blueprint "thm:panjer-mean"
  (title := "The mean of Panjer's law is Wald's mean")
  (statement := /-- In the compound Poisson model, with i.i.d. integrable claims $X_i$ in
  $\mathbb N$ almost surely and $P(X_0 = 0) = 0$, the aggregate loss $S = \sum_{i<N} X_i$ has
  $\mathbb E[S] = \sum_s s\,P(S = s)$. The compound Poisson recursion
  $s\,g(s) = \Lambda\sum_{j=1}^{s} j f(j)\,g(s-j)$ summed over $s$ is a Cauchy product, so the
  series is $\Lambda\,\mathbb E[X_0]$, which is $\mathbb E[S]$ by Wald's identity. The mean
  only; the variance is not derived this way. -/)]
  MathFinLib.hasSum_mul_measureReal_compoundSum_poisson

attribute [blueprint "thm:esscher-premium-is-price"
  (title := "The Esscher premium is a price")
  (statement := /-- In a market with the unit numéraire, the claim paying the asset at $T$ is
  worth, under the Esscher tilt of the reference measure with parameter $h$ (density
  $e^{hX}/E[e^{hX}]$), the Esscher premium $E[Xe^{hX}]/E[e^{hX}]$ of the asset at $T$. -/)]
  MathFinLib.esscherPremium_eq_price

attribute [blueprint "thm:insured-market"
  (title := "The insured market and its Esscher pricing measure")
  (statement := /-- The market of a loss $X$ quoted at its Esscher premium until a date $T$ and
  equal to $X$ at $T$, with the unit numéraire, is priced up to $T$ by the Esscher tilt of the
  reference probability measure when $e^{hX}$ and $Xe^{hX}$ are integrable; under it the claim
  paying the loss is worth the Esscher premium. The market is built to quote the loss at that
  premium, with no dynamics before $T$. -/)]
  MathFinLib.isPricingMeasure_insuredMarket_tilted

attribute [blueprint "def:compound-mass"
  (title := "Law of the aggregate claims")
  (statement := /-- $g(s) = \sum_n p_n f^{*n}(s)$: the probabilities of the sum of a random number
  of independent claims on the integers, with claim number probabilities $p$ and claim size
  probabilities $f$. -/)]
  MathFinLib.compoundMass

-- ===== valuation/mechanisms: Market mechanisms =====

attribute [blueprint "thm:impermanent-loss"
  (title := "Impermanent loss")
  (statement := /-- For a price ratio $r \ge 0$, the impermanent loss $2\sqrt r/(1+r) - 1$ of
  a fee-free constant-product position is at most $0$ (`impermanentLoss_nonpos`). Priced: in a
  market with a positive price $P_T$ of $X$ in $Y$, under any measure $Q$ for which the deflated
  hold value $D_T(x_0P_T + y_0)$ is integrable, the constant-product position of invariant
  $x_0y_0$ paid at $T$ is worth at most the claim paying the deposit $x_0P_T + y_0$. -/)]
  MathFinLib.DeFi.price_constantProductPayoff_le_hodl

attribute [blueprint "thm:balancer-invariant"
  (title := "Balancer constant-mean AMM")
  (statement := /-- In a constant-mean pool with reserves $B_k > 0$ and weights $w_k > 0$, a
  swap of $\Delta$ of token $i$ in for the out-amount of token $j$ out preserves the weighted
  product $\prod_k B_k^{w_k}$ of the reserves (`swap_preserves_constantMean`), and the spot
  price of token $i$ in terms of token $j$ is the ratio of reserve-to-weight ratios
  $(B_j/w_j)/(B_i/w_i)$, derived as the marginal rate of the out-amount at zero trade
  (`hasDerivAt_swapOut_zero`). At two tokens with equal weights the invariant squared is the
  constant product $x \cdot y$, the spot price is the reserve ratio $y/x$ and the out-amount
  is $y\Delta/(x+\Delta)$ (`constantMeanInvariant_two_sq_eq`, `spotPrice_two_eq_internalPrice`,
  `swapOut_two_eq_swapOutput`). Priced: the two-token position of invariant $V$ and weight $w$
  on $X$, marked at the price $P$ of $X$ in $Y$, is worth $V P^w/(w^w (1-w)^{1-w})$ in $Y$
  (`constantMeanPayoff`, `eval_constantMeanPayoff`); at the pool's own spot price the mark is
  the reserves $xP + y$, the constant value distribution $B_Y/W_Y$
  (`eval_constantMeanPayoff_eq_reserves`); paying it at $T$ is worth the discounted
  expectation of the mark (`price_constantMeanPayoff`, the market's price of a payment
  unfolded); in a market whose price of $X$ in $Y$ at $T$ is the pool's own spot price almost
  surely, the position is priced as its reserves, the claim paying $xP_T + y$
  (`price_constantMeanPayoff_eq_hodl`, the tagged statement); and at $w = 1/2$ the position is
  the constant-product payoff of invariant $V^2$
  (`constantMeanPayoff_one_half_eq_constantProductPayoff`, for $V > 0$). -/)]
  MathFinLib.DeFi.price_constantMeanPayoff_eq_hodl

attribute [blueprint "def:v3-position-value"
  (title := "Value of a concentrated-liquidity position")
  (statement := /-- The value in token $Y$, at square-root price $s$, of a Uniswap v3 position with
  liquidity $L$ on the square-root price range $[a, b]$: only token $X$ below the range, only
  token $Y$ above it, and the real reserves of both inside it. -/)]
  MathFinLib.DeFi.v3PositionValue

attribute [blueprint "thm:uniswap-v3-covered-call"
  (title := "A concentrated-liquidity position is dominated by a covered call")
  (statement := /-- A v3 position with liquidity $L \ge 0$ on the range $[a, b]$ is worth at
  most $x_{\max}(s^2 - \max(s^2 - ab, 0))$: long its full $X$ holding and short a call struck
  at $ab$. Under the Black–Scholes model the discounted expected value of the position is
  accordingly at most $x_{max}(S_0 - C)$, where $C$ is the Black–Scholes call struck at the
  geometric-mean price $ab$ (`integral_discounted_v3PositionValue_le`). -/)]
  MathFinLib.DeFi.v3PositionValue_le_coveredCall

attribute [blueprint "thm:lp-position-price"
  (title := "An AMM liquidity position is a contract")
  (statement := /-- In a market with positive price of $X$ in $Y$ at $T$, under any measure $Q$, the
  concentrated-liquidity payoff (a payoff in $\sqrt P$) paid at $T$ is worth $\int D_T\,
  v_3(\sqrt{P_T})\,dQ$ for the position value $v_3$ of Uniswap v3, and the constant-product
  payoff of invariant $x_0y_0$ is worth the discounted expectation of the rebalanced reserves
  valued at $P_T$. It is a price in the sense of a pricing measure when $Q$ is one; its closed
  form under Black--Scholes is not stated. -/)]
  MathFinLib.DeFi.price_lpPayoff

attribute [blueprint "def:constant-mean-invariant"
  (title := "Invariant of a constant-mean pool")
  (statement := /-- The weighted product $\prod_k B_k^{w_k}$ of the reserves of a pool, which a
  trade without fees leaves unchanged. For two tokens of equal weight its square is the constant
  product. -/)]
  MathFinLib.DeFi.constantMeanInvariant

attribute [blueprint "def:stableswap-invariant"
  (title := "The StableSwap invariant")
  (statement := /-- The equation $A n^n \sum_i x_i + D = A D n^n + D^{n+1}/(n^n \prod_i x_i)$ that
  ties the total $D$ of a pool of $n$ coins to its balances $x_i$, for an amplification $A \ge 0$.
  The declaration is the difference of the two sides. -/)]
  MathFinLib.DeFi.stableswapResidual

attribute [blueprint "thm:stableswap-invariant"
  (title := "StableSwap between constant product and constant sum")
  (statement := /-- For positive balances of $n \ge 2$ coins and $A \ge 0$ the equation has exactly
  one positive total $D$ (`stableswap_root_exists`, `stableswap_root_unique`), and $n^n\prod_i x_i
  \le D^n$ and $D \le \sum_i x_i$ (`stableswap_root_mem_limits`). At $A = 0$ the first is an
  equality, so with two coins $D$ is twice the constant-mean invariant of the pool with equal
  weights (the tagged statement); the distance to the constant sum is at most a constant over $A
  n^n$ (`stableswap_sum_deviation_le`). -/)]
  MathFinLib.DeFi.stableswap_two_zero_eq_constantMean

attribute [blueprint "def:lending-exchange-rate"
  (title := "Exchange rate of a lending pool")
  (statement := /-- What one deposit token of a lending pool redeems: cash plus loans less reserves,
  divided by the number of tokens. -/)]
  MathFinLib.DeFi.Compound.exchangeRate

attribute [blueprint "thm:lending-rate-continuous-bound"
  (title := "Interest accrual in a lending pool")
  (statement := /-- Loans accrue at the rate $r$ over $n$ periods of length $t$, and the pool keeps
  a share $\varphi$ of the interest as reserves. For $rt \ge -1$ and a nonnegative share of the
  loans per token, the exchange rate is at most its initial value plus $(1-\varphi)$ times the loans
  per token times $e^{rnt} - 1$, the interest of a continuously compounded account. -/)]
  MathFinLib.DeFi.Compound.exchangeRate_accrued_le_inv_zcbPrice

-- ===== valuation/model-free: Model-free =====

attribute [blueprint "thm:carr-madan"
  (title := "Carr–Madan spanning identity")
  (statement := /-- A payoff $f$ twice differentiable on $[L,U]$ with continuous $f''$
  decomposes, at every spot in $[L,U]$, as cash, a forward, and a static book of OTM options
  on the strikes in $[L,U]$ weighted by its convexity $f''$ — one integration by parts plus a
  positive-part case split. A pathwise identity; its reading as prices is
  `thm:market-carr-madan`. The unbounded-strike form is not proved. The log payoff
  specializes to the variance-swap $1/K^2$ strip. -/)]
  MathFinLib.carrMadan_spanning

attribute [blueprint "thm:market-carr-madan"
  (title := "Carr–Madan replication in a market")
  (statement := /-- In a market with unit numéraire, let $Q$ be a pricing measure up to $T$
  under which $S_T \in [L,U]$ almost surely. For a payoff $f$ twice differentiable on $[L,U]$
  with continuous $f''$ and $\kappa \in [L,U]$, $E_Q[f(S_T)] = f(\kappa) + f'(\kappa)(E_Q[S_T]
  - \kappa) + \int_L^\kappa f''(K)\,P(K)\,dK + \int_\kappa^U f''(K)\,C(K)\,dK$, where $P(K)$ and
  $C(K)$ are the market's prices of the European put and call at strike $K$ and maturity $T$.
  Bounded strike range and zero rates only. -/)]
  MathFinLib.Market.IsPricingMeasure.integral_eq_carrMadan

attribute [blueprint "thm:static-replication"
  (title := "Static replication of a piecewise-linear payoff")
  (statement := /-- In a market whose asset is nonnegative at $T$, the claim paying a
  piecewise-linear function of the asset at $T$ has, under any measure, the price of its static
  hedge, a portfolio of a bond, a forward and finitely many calls. No pricing measure is needed.
  -/)]
  MathFinLib.Market.price_pay_eq_price_staticHedge

attribute [blueprint "thm:model-free-variance"
  (title := "Model-free implied variance as a $1/K^2$ strip of options")
  (statement := /-- With the numéraire $e^{rt}$, let $Q$ be a pricing measure up to $T$ under which
  the asset is positive, with forward $F = E_Q[S_T]$, and suppose the strips of put and call prices
  weighted by $1/K^2$ are integrable. Then
  $E_Q[\log(F/S_T)] = e^{rT}(\int_0^F P(K)K^{-2}\,dK + \int_F^\infty C(K)K^{-2}\,dK)$. -/)]
  MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip_of_numeraire_exp

attribute [blueprint "thm:carr-lee-moment"
  (title := "Lee's moment formula for implied variance at large strikes")
  (statement := /-- In a market with the money-market numéraire, a pricing measure $Q$, a
  nonnegative asset of price $S_0 > 0$ and the implied volatility $I$ of its calls at large
  strikes, let $\tilde p = \sup\{p > 0 : E_Q[S_T^{1+p}] < \infty\}$, assumed nonempty and bounded
  above. Then $\limsup_{K\to\infty} I(K)^2T/(\log(K/S_0) - rT) = \psi(\tilde p)$ with
  $\psi(p) = 2 - 4(\sqrt{p^2+p} - p)$. Markov's inequality on the call and the Black--Scholes call
  at total variance $\beta x$ give the upper bound; the Chernoff bound
  $\mathrm{BS} \le S\exp(-x(2-\beta)^2/(8\beta))$ and the layer cake formula give the converse.
  The right wing only; $\tilde p = \infty$ is not covered. -/)]
  MathFinLib.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope

attribute [blueprint "thm:market-call-price-normalized"
  (title := "A pricing measure gives a normalised call price function")
  (statement := /-- In a market with unit numéraire and a positive asset $S$, priced at $T$ by a
  pricing measure $Q$, the asset is a $Q$-martingale, so its forward is $F = \mathbb E_Q[S_T]$.
  The calls at the strikes $kF$, in units of $F$, are the call prices
  $k \mapsto \mathbb E_Q[(S_T/F - k)^+]$ of a positive mean-one variable, and these are convex
  and nonincreasing, between $(1-k)^+$ and $1$, with limits $1$ at $0^+$ and $0$ at infinity.
  This is the forward direction of Roper's theorem; the converse, a market from a call price
  function, is `thm:smile-no-arbitrage`. -/)]
  MathFinLib.Market.IsPricingMeasure.isNormalizedCallPrice

attribute [blueprint "thm:smile-no-arbitrage"
  (title := "Roper's converse: every normalised call price function is a market's")
  (statement := /-- Every normalised call price function $C$ (convex and nonincreasing, between
  $(1-k)^+$ and $1$, with limits $1$ at $0^+$ and $0$ at infinity) is the call price function, at
  maturity one, of a market with unit numéraire, a nonnegative asset of forward one and a pricing
  measure: the call at every strike $k > 0$ is worth $C(k)$. The law is the Breeden--Litzenberger
  measure $\mu(k, \infty) = -C'_+(k)$, and may carry an atom at $0$, so the asset is nonnegative
  rather than positive. The left wing and calendar spreads are not stated here. -/)]
  MathFinLib.exists_market_of_isNormalizedCallPrice

attribute [blueprint "thm:svi-market-realisation"
  (title := "A butterfly-free SVI slice is a market")
  (statement := /-- If the raw SVI parameters satisfy the butterfly-free sign formula, the
  SVI-smiled Black call is the call price function at maturity one of a market with unit
  numéraire, a nonnegative asset of forward one and a pricing measure: the formula makes the smile
  a normalised call price function, and Roper's converse realises it. -/)]
  MathFinLib.SVI.exists_market_of_butterflyFreeFormula

-- The SVI tower: the parametrisation, the polynomial-sign certificate, Durrleman's condition and
-- its Black--Scholes bridge, the zero-scale slice, and the market.

attribute [blueprint "def:raw-svi"
  (title := "Raw SVI total variance")
  (statement := /-- For five real parameters $(a, b, \rho, m, \sigma)$ (`Params`, with no sign
  condition built in), the raw SVI total variance at log-strike $k$ is $w(k) = a + b(\rho(k - m) +
  \sqrt{(k-m)^2 + \sigma^2})$ (`variance`). For $\sigma > 0$ its slope and curvature are the
  explicit first and second derivatives of $w$ in $k$ (`variance_hasDerivAt`,
  `slope_hasDerivAt`). -/)]
  MathFinLib.SVI.variance

attribute [blueprint "def:svi-durrleman-function"
  (title := "Durrleman's function of an SVI slice")
  (statement := /-- With $w$ the raw SVI total variance and $w'$, $w''$ its explicit slope and
  curvature, Durrleman's function is $g(k) = (1 - k w'(k)/(2w(k)))^2 - (w'(k)^2/4)(1/w(k) + 1/4) +
  w''(k)/2$ (`durrleman`). For $\sigma > 0$ and positive variance, $g \ge 0$ is exactly the
  convexity of the Black call in strike (`thm:svi-durrleman-call-convexity`). -/)]
  MathFinLib.SVI.durrleman

attribute [blueprint "thm:svi-positive-variance"
  (title := "Positivity of the raw SVI total variance")
  (statement := /-- For $\sigma > 0$, $b \ge 0$ and $\rho^2 \le 1$, the polynomial gate
  `varianceGate` ($b = 0$ and $0 < a$, or $0 < b$ and ($0 \le a$ or $a^2 < b^2\sigma^2(1 -
  \rho^2)$)) holds if and only if the raw SVI total variance is positive at every log-strike
  (`varianceGate_iff`). The cases $b = 0$ and $\rho = \pm 1$ are included. -/)]
  MathFinLib.SVI.varianceGate_iff

attribute [blueprint "thm:svi-polynomial-sign-certificate"
  (title := "Polynomial-sign certificate for butterfly-free raw SVI")
  (statement := /-- Robert Martin's certificate, a port of ButterflyFreeSVI. The finite Boolean
  combination `fullCertificateFormula` of signs of polynomials in the five raw SVI parameters
  evaluates to true if and only if $\sigma > 0$, $b \ge 0$, $\rho^2 \le 1$, the total variance is
  positive at every log-strike and Durrleman's function $g(k)$ is nonnegative for every $k$
  (`fullCertificateFormula_iff`). Behind it: the variance gate, the rationalised Durrleman
  numerator as a degree-ten polynomial, a count of its positive critical points with negative
  value by four Tarski queries evaluated as signatures of explicit determinant matrices, and a
  finite sign program. Only the smooth case $\sigma > 0$; the zero-scale slice is
  `thm:svi-sigma-zero-certificate`. -/)]
  MathFinLib.SVI.fullCertificateFormula_iff

attribute [blueprint "thm:svi-durrleman-call-convexity"
  (title := "Durrleman's condition is the convexity of the call in strike")
  (statement := /-- For $\sigma > 0$ and positive total variance at every log-strike, the
  forward-normalised Black call whose total variance is the raw SVI slice, as a function of the
  strike, is convex on $(0,\infty)$ if and only if Durrleman's function $g(k) \ge 0$ for every $k$
  (`blackCall_convex_iff`). The second strike derivative is a positive Gaussian factor times $g$.
  Spot, maturity and discount factor are normalised to one. -/)]
  MathFinLib.SVI.blackCall_convex_iff

attribute [blueprint "thm:svi-sigma-zero-certificate"
  (title := "Convexity of the SVI call including the zero-scale slice")
  (statement := /-- The extended sign formula, the smooth formula or the zero-scale branch (two
  quadratic sign tests on each wing, for the piecewise-linear variance at $\sigma = 0$), holds if
  and only if $\sigma \ge 0$, $b \ge 0$, $\rho^2 \le 1$, the total variance is positive and
  `bsSmile` is convex on $(0,\infty)$ (`extendedCertificateFormula_iff_bsSmile_convex`). At
  $\sigma = 0$ the Black call has a kink at $\log K = m$, with a nonnegative jump of the first
  derivative and no smoothness assumed there, and convexity is equivalent to $g(k) \ge 0$ for $k
  \ne m$. -/)]
  MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex

attribute [blueprint "thm:svi-tail-condition"
  (title := "The tail condition for raw SVI and butterfly-free slices")
  (statement := /-- The strike-convexity formula with one more sign atom, $2 - b(1+\rho) > 0$
  (`butterflyFreeFormula`), holds if and only if $\sigma \ge 0$, $b \ge 0$, $\rho^2 \le 1$, the
  total variance is positive and the SVI-smiled Black--Scholes call is a normalised call price
  function (`IsNormalizedCallPrice`: convex, nonincreasing, between $(1 - K)^+$ and $1$, with
  limit $1$ at $0^+$ and $0$ at large strikes) (`butterflyFreeFormula_iff_isNormalizedCallPrice`).
  The atom is the large-strike condition of Gatheral and Jacquier: for $b \ge 0$ and positive
  variance, $d_+ \to -\infty$ and the call tends to $0$ exactly when $b(1+\rho) < 2$. The left
  wing needs no atom. -/)]
  MathFinLib.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice

attribute [blueprint "thm:ssvi-slice-is-raw-svi"
  (title := "An SSVI slice is a raw SVI slice")
  (statement := /-- For $\varphi > 0$ and $\rho^2 \le 1$, the SSVI total variance of a slice with
  at-the-money variance $\theta$, $(\theta/2)(1 + \rho\varphi k + \sqrt{(\varphi k + \rho)^2 + 1 -
  \rho^2})$, is the raw SVI variance at $a = \theta(1-\rho^2)/2$, $b = \theta\varphi/2$, $\rho$,
  $m = -\rho/\varphi$, $\sigma = \sqrt{1-\rho^2}/\varphi$ (`ssviVariance_eq_variance`), so every
  result for raw SVI slices applies to it. One slice at a time: the surface, the dependence of
  $\varphi$ on $\theta$ and its calendar-spread conditions are not formalised. -/)]
  MathFinLib.SVI.ssviVariance_eq_variance

attribute [blueprint "thm:implied-vol-large-strike"
  (title := "Gulisashvili's formula: implied volatility at large strikes and the tail index")
  (statement := /-- In a market with the money-market numéraire $e^{rt}$ and a pricing measure
  $Q$ up to $T > 0$, let $\rho$ be the $Q$-law of the asset at $T$, let the asset delivered at
  $T$ have a positive price, and let $I$ be a Black--Scholes implied volatility of the calls at
  all large strikes. For every scale $w$ that is nondecreasing on $(0,\infty)$ with $w(K)/\log K
  \to \infty$, $\limsup_{K\to\infty} I(K)\sqrt{w(K)}/\log K = 1/\sqrt{2T\hat p_w}$, with $\hat
  p_w$ the tail index of $\rho$; the identity is in $[0,\infty]$ and includes $\hat p_w = 0$ and
  $\hat p_w = \infty$. This is Gulisashvili's Theorem 4.2, Piterbarg's formula with $\hat p_w$ in
  place of $\tilde p_w$. Its Black--Scholes half, for a call price that decays like $e^{-\ell
  w(K)}$ at a rate $\ell \in [0,\infty]$, is `MathFinLib.limsup_impliedVol_eq_piterbargValue`. -/)]
  MathFinLib.Market.limsup_impliedVol_eq_piterbargValue

attribute [blueprint "thm:piterbarg-criterion"
  (title := "Piterbarg's formula in Gulisashvili's class: exactly the scales with no sharp rises")
  (statement := /-- For a scale $w$ that is nondecreasing and nonnegative on $(0,\infty)$ with
  $w(K)/\log K \to \infty$, formula (55), $\limsup_{K\to\infty} I(K)\sqrt{w(K)}/\log K =
  1/\sqrt{2T\tilde p_w}$, holds in every stock-price model (`def:stock-price-model`) at a rate
  $r \ge 0$, at every maturity $T > 0$ at which the asset has all moments finite, for every
  implied volatility $I$ at large strikes, if and only if $w$ has no sharp rises, Gulisashvili's
  condition (57). In a given market the formula holds exactly when $\tilde p_w = \hat p_w$
  (`Market.piterbargFormula_iff`), and under (57) it holds for every pricing measure up to $T$
  with a nonnegative asset at $T$ of positive price (`Market.piterbargFormula_of_hasNoSharpRises`).
  -/)]
  MathFinLib.forall_piterbargFormula_iff_hasNoSharpRises

attribute [blueprint "thm:piterbarg-counterexample"
  (title := "A law and a continuous scale for which formula (55) fails")
  (statement := /-- There are a law $\rho$ on the positive reals with a density, all moments
  finite and unbounded support, and a continuous, strictly increasing, positive scale $w$ with
  $w(K)/\log K \to \infty$ that has sharp rises (it violates (57)), with $e^{p\,w}$ $\rho$-integrable exactly
  for $p < 1$ (its tail index is $3$, `TriplingScale.tailExpMomentIndex_spreadLaw_of_two_le`),
  such that at every rate $r$ and maturity $T > 0$ a stock-price model
  (`def:stock-price-model`) has the law $\rho$ at $T$, an implied volatility exists at large
  strikes, and every such $I$ has $\limsup_{K\to\infty} I(K)\sqrt{w(K)}/\log K = 1/\sqrt{6T}$,
  not the $1/\sqrt{2T}$ of formula (55). The witness market is a pure-law model (the value
  revealed at one random time, deterministic before), so nothing is claimed for diffusion or
  local-volatility models. -/)]
  MathFinLib.exists_not_piterbargFormula

attribute [blueprint "thm:raw-filtration-mimicking-martingale"
  (title := "Kellerer's theorem on ℝᵈ for the raw filtration")
  (uses := ["def:convex-order", "def:markov-martingale", "thm:strassen-martingale-kernel"])
  (statement := /-- Let $(\mu_t)_{t \in [0,1]}$ be laws with a first moment on a finite-dimensional
  space, weakly continuous in $t$ and increasing in convex order. Then some martingale has law
  $\mu_t$ at each $t$ and is Markov for the filtration it generates, before completion and
  right-continuity (Liu 2026; MF-OP-011, the question of Pammer, Robinson and Schachermayer). The
  martingale laws with these marginals form a nonempty compact set stable under pasting at
  a date, and every such set, when its laws are uniformly continuous in probability in time,
  contains a Markov law. An existence statement: no generator, no path regularity and no
  uniqueness. -/)]
  MathFinLib.IsPeacock.exists_isMarkovMartingale

attribute [blueprint "def:interpolation-knots"
  (title := "Quotes at finitely many strikes")
  (statement := /-- Values at $n+1$ strictly increasing nodes: the data that the cubic-spline smile
  and the arbitrage-free call interpolation read. -/)]
  MathFinLib.Knots

-- ===== choice/preferences: Preferences =====

attribute [blueprint "thm:expected-utility-axioms"
  (title := "Expected utility satisfies independence and continuity")
  (statement := /-- A preference defined by finite expected utility, $p \succeq q$ iff $\sum_i
  p_iu_i \ge \sum_i q_iu_i$, satisfies independence: if $p \succeq q$ then $\alpha p +
  (1-\alpha)r \succeq \alpha q + (1-\alpha)r$ for every weight $\alpha \in [0,1]$; it also
  satisfies continuity (`prefersEU_continuity`). This is the easy direction of the
  representation theorem `thm:von-neumann-morgenstern`. -/)]
  MathFinLib.prefersEU_independence

attribute [blueprint "thm:von-neumann-morgenstern"
  (title := "von Neumann–Morgenstern representation theorem")
  (uses := ["thm:expected-utility-axioms", "def:expected-utility"])
  (statement := /-- A preference on the probability vectors over a finite set of outcomes that is
  complete, transitive, satisfies independence at every weight in $(0,1]$ and continuity ($p \succ
  q \succ r$ gives $\alpha, \beta \in (0,1)$ with $\alpha p + (1-\alpha) r \succ q \succ \beta p +
  (1-\beta) r$) is represented by expected utility: there is $u$ with $p \succeq q$ iff
  $\sum_i p_iu_i \ge \sum_i q_iu_i$, and the representing utilities are exactly the $au + b$ with
  $a > 0$. Finitely many outcomes; the proof calibrates against a best and a worst point mass
  (Herstein–Milnor). -/)]
  MathFinLib.vnm_representation

attribute [blueprint "def:expected-utility"
  (title := "Expected utility")
  (statement := /-- The expected utility $E_p[u] = \sum_{i \in s} p_iu_i$ of a lottery $p$
  over a finite support $s$ under the utility $u$. -/)]
  MathFinLib.expectedUtility

attribute [blueprint "thm:utility-state-price-density"
  (title := "Marginal utility is a state-price density")
  (statement := /-- In the finite-state market with payoff matrix $A$ and prices $\pi$, let the
  portfolio $\theta$ cost $w_0>0$, with payoff $W = A^\top\theta > 0$, probabilities $p>0$ and
  marginal utility $u'(W_\omega)>0$, and let it be stationary for $\sum_\omega p_\omega
  u(W_\omega)$ on the budget set: $\sum_\omega p_\omega u'(W_\omega) W^d_\omega = 0$ for every
  portfolio $d$ of zero cost. Then there is $\mu>0$ with $\sum_\omega p_\omega u'(W_\omega)
  A_{k\omega} = \mu\,\pi_k$ for every asset $k$: the normalised marginal utility
  $p_\omega u'(W_\omega)/\mu$ is a state-price vector (the Euler equation). A local maximum on the
  budget set is stationary, and on a finite probability space charging every state the state prices
  give an equivalent martingale measure (`exists_isEMM_of_isLocalMaxOn`). -/)]
  MathFinLib.exists_pos_smul_eq_of_stationary

-- ===== choice/portfolio: Portfolio choice =====

attribute [blueprint "def:portfolio-variance"
  (title := "Portfolio variance")
  (statement := /-- $\mathrm{Var}(w) = \sum_{i,j} w_i w_j \sigma_{ij}$, the variance of an
  $N$-asset portfolio with weights $w$ and covariance $\sigma$, written `w ⬝ᵥ (Σ *ᵥ w)`; it
  is the variance of the portfolio return $\sum_i w_i R_i$ when $\sigma$ is the covariance
  matrix of the square-integrable returns $R_i$. -/)]
  MathFinLib.dotProduct_mulVec_covariance_eq_variance

attribute [blueprint "thm:uncorrelated-portfolio-diversification"
  (title := "Diversification of uncorrelated returns")
  (statement := /-- For $d \ge 1$ square-integrable returns of common variance $v$ with zero
  pairwise covariances, the equally weighted portfolio has variance $v/d$. -/)]
  MathFinLib.variance_equal_weights_of_uncorrelated

attribute [blueprint "def:equicorrelation-matrix"
  (title := "Equicorrelation matrix")
  (statement := /-- The finite matrix $C_\rho$ has unit diagonal and every off-diagonal entry equal
  to $\rho$. An equally weighted index of assets with volatilities $\sigma_i$ and this correlation
  has variance $((1-\rho)\sum_i \sigma_i^2 + \rho(\sum_i\sigma_i)^2)/d^2$
  (`indexVar_equicorrelation_flat_weights`), and with a common variance $v \ge 0$ and $\rho \le 1$
  every fully invested portfolio has variance at least $\rho v$
  (`mul_le_dotProduct_mulVec_equicorrelated`). -/)]
  MathFinLib.equicorrelationMatrix

attribute [blueprint "thm:equicorrelation-psd"
  (title := "Admissible equicorrelation")
  (statement := /-- For $d \ge 2$, the $d \times d$ equicorrelation matrix is positive
  semidefinite exactly when $-1/(d-1) \le \rho \le 1$. -/)]
  MathFinLib.posSemidef_equicorrelationMatrix_iff

attribute [blueprint "def:marchenko-pastur-law"
  (title := "The Marchenko–Pastur law")
  (statement := /-- For $\sigma \ne 0$ and aspect ratio $c > 0$, with
  $\lambda_\pm = \sigma^2 (1 \pm \sqrt c)^2$, the probability measure on $[0,\infty)$ with
  density $\sqrt{(\lambda_+ - x)(x - \lambda_-)}/(2\pi\sigma^2 c x)$ on
  $[\lambda_-, \lambda_+]$ and an atom of mass $\max(0, 1 - 1/c)$ at $0$
  (`isProbabilityMeasure_mpMeasure`). Its mean is $\sigma^2$ (`integral_id_mpMeasure`). Its
  support is $[\lambda_-, \lambda_+]$ when $c \le 1$, and that interval together with $0$ when
  $c > 1$ (`support_mpMeasure_of_le_one`, `support_mpMeasure_of_one_lt`). That the spectra of
  sample covariance matrices converge to it is not proved. -/)]
  MathFinLib.mpMeasure

attribute [blueprint "thm:marchenko-pastur-mean"
  (title := "The mean of the Marchenko–Pastur law")
  (statement := /-- For $\sigma = 1$ and every $c > 0$ the mean of the law is the average
  eigenvalue of every equicorrelation matrix, whatever its size and its $\rho$: both are $1$.
  Only the means agree. -/)]
  MathFinLib.integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix

attribute [blueprint "thm:equicorrelated-gaussian-es-minimum"
  (title := "Equal weights minimize expected shortfall under equicorrelation")
  (statement := /-- For a nonempty set of jointly Gaussian losses of common mean, common
  variance $v$ and common pairwise covariance $\rho v$ with $\rho\le1$, the equal-weight
  portfolio minimizes expected shortfall among fully invested portfolios at every
  $\alpha\in(0,1)$. -/)]
  MathFinLib.isMinOn_expectedShortfall_equal_weight_equicorrelated

attribute [blueprint "def:latent-mixture"
  (title := "Claims that are independent given a risk parameter")
  (statement := /-- The law on $\Theta \times \Xi^n$ with the weight $p(\theta)\prod_i w_\theta(x_i)$:
  the parameter $\Theta$ has the weights $p$, and given $\Theta = \theta$ the $n$ observations are
  independent with the weights $w_\theta$. Both $\Theta$ and $\Xi$ are finite. -/)]
  MathFinLib.mixtureLaw

attribute [blueprint "def:split-loss"
  (title := "The excess loss of a claim")
  (statement := /-- For a split point $K$ and a cap $C$, the excess loss of the claim $x$ is
  $\min(x, C) - \min(x, K)$. What is left of the capped claim, $\min(x, K)$, is its primary loss.
  For $K < C$ the excess loss is the loss of the tranche $[K, C]$. -/)]
  MathFinLib.excessLoss

attribute [blueprint "thm:split-loss-correlation"
  (title := "The primary loss of one claim and the excess loss of another")
  (statement := /-- For claims that are independent given a risk parameter, the correlation of the
  primary loss of one claim with the excess loss of another is in general monotone neither in the cap
  $C$ nor in the split point $K$. With two classes of risk and three sizes of a claim it is $9/11$ at
  $(K, C) = (1, 2)$, below $1/5$ at $(1, 10)$ and $0$ at $(2, 10)$. This refutes the monotonicity in
  Conjecture 5.1 of Hong (MF-OP-117). The sign of the correlation is not treated. -/)]
  MathFinLib.exists_primaryExcessCorrelation_not_monotone

attribute [blueprint "thm:buhlmann-credibility"
  (title := "Bühlmann credibility")
  (statement := /-- In the finite latent mixture, with observations $X_1,\dots,X_n$ iid given a latent
  parameter $\Theta$, hypothetical mean $m(\Theta)$ with variance $a\ne0$, expected process
  variance $s^2$ and $\kappa=s^2/a$: the credibility premium $\mu+Z(\bar X-\mu)$ with
  $Z=n/(n+\kappa)$ (the regression coefficient $\mathrm{Cov}(m,\bar X)/\mathrm{Var}\,\bar X$) has the
  least mean squared error, as a predictor of $m(\Theta)$, among all affine functions of the sample
  mean $\bar X$. The model is Sharpe's single-index model, with $m(\Theta)$ the factor and
  $X_i-m(\Theta)$ the shocks, and $\mathrm{Var}\,\bar X=a+s^2/n$ is its equal-weight portfolio
  variance. Finite alphabet and finite parameter set only; companion results show the credibility
  factor lies in $[0,1]$ and $n/(n+\kappa)\to1$. -/)]
  MathFinLib.buhlmann_mse_le

attribute [blueprint "thm:mack-chain-ladder"
  (title := "Mack's model: the chain-ladder predictions are a martingale")
  (statement := /-- For one accident year, let the cumulative claims $C_j$ after $j$ development
  years be adapted and integrable with $\mathbb E[C_{j+1}\mid\mathcal F_j]=f_j C_j$ (Mack's
  model). Then the reference measure is an equivalent martingale measure, up to the ultimate date
  $N$, of the prediction $m\mapsto(\prod_{m\le k<N}f_k)\,C_m$ of the ultimate $C_N$; this
  prediction is $\mathbb E[C_N\mid\mathcal F_m]$, and the claims development result from $m$ to
  $m+1$ has conditional mean zero. The chain-ladder completion of a triangle is this prediction
  with the selected factors $\hat f_j$ in place of $f_j$; their unbiasedness and the standard error
  of the reserve are not covered. -/)]
  MathFinLib.IsMackRow.isEMM_chainPrediction

attribute [blueprint "def:chain-ladder-prediction"
  (title := "Chain-ladder prediction")
  (statement := /-- The prediction $(\prod_{m\le k<N} f_k)\,c_m$ of the value at $N$ of a
  development row $c$ from its value at $m$, by development factors $f$. With the selected factors
  of a triangle it is the chain-ladder completion of an unobserved cell
  (`chainComplete_eq_chainPrediction`); with the factors of Mack's model it is the conditional
  expectation of the ultimate. -/)]
  MathFinLib.chainPrediction

attribute [blueprint "thm:markowitz-lagrangian"
  (title := "Markowitz mean–variance optimality")
  (statement := /-- For a positive-semidefinite covariance $\Sigma$, a portfolio with $\sum
  w_i = 1$, mean return $m$ and $(\Sigma w)_i = \lambda_1 + \lambda_2\mu_i$ for every asset
  has the least variance among all portfolios with $\sum v_i = 1$ and mean return $m$
  (`dotProduct_mulVec_le_of_lagrangian_FOC`). For square-integrable returns $R_i$ with $\Sigma_{ij}
  = \mathrm{Cov}(R_i, R_j)$ the same holds for the variance $\mathrm{Var}(\sum_i w_iR_i)$ of
  the portfolio return itself, the positive semidefiniteness of $\Sigma$ being derived; and for
  two assets the closed-form weight $w^*$ minimises the variance when $D = \sigma_1^2 -
  2\rho\sigma_1\sigma_2 + \sigma_2^2 > 0$ (`dotProduct_mulVec_minVarWeightTwo_le`). Sufficiency of
  the first-order condition only; necessity is `thm:markowitz-kkt-necessity`. -/)]
  MathFinLib.variance_le_of_lagrangian_FOC

attribute [blueprint "thm:markowitz-kkt-necessity"
  (title := "Markowitz first-order conditions are necessary")
  (statement := /-- For square-integrable returns $R_i$ with covariance matrix $\Sigma_{ij} =
  \mathrm{Cov}(R_i, R_j)$ and a portfolio $w$ with $\sum w_i = 1$ and mean return $m$ whose
  return $\sum w_iR_i$ has the least variance among all such portfolios, $(\Sigma w)_i =
  \lambda_1 + \lambda_2\mu_i$ for every asset and some $\lambda_1, \lambda_2$, that is $\Sigma w \in
  \mathrm{span}\{1, \mu\}$; for any symmetric $\Sigma$ in place of the covariance matrix, with
  the quadratic form $w^\top\Sigma w$ in place of the variance, this is `lagrangian_FOC_of_isMin`.
  With sufficiency (`thm:markowitz-lagrangian`) the first-order
  conditions characterise the minimum-variance portfolio when $\Sigma$ is positive semidefinite
  (`isMin_iff_lagrangian_FOC`). The constraints are affine, so no constraint qualification is
  needed; long-only constraints are not covered. -/)]
  MathFinLib.lagrangian_FOC_of_variance_isMin

attribute [blueprint "thm:two-fund"
  (title := "The two-fund theorem")
  (statement := /-- Let the covariance matrix of the square-integrable returns $R_i$ be positive
  definite, and let $w_1$, $w_2$ have the least variance among the fully invested portfolios with
  expected returns $m_1 \ne m_2$. The fully invested portfolio of least variance with expected return
  $m$ is $w_1 + \frac{m - m_1}{m_2 - m_1}(w_2 - w_1)$, for every $m$, and there is no other. Short
  positions are allowed. -/)]
  MathFinLib.isMinOn_variance_iff_eq_two_fund

attribute [blueprint "thm:purged-cv-independence"
  (title := "Purged cross-validation: σ-algebra independence")
  (statement := /-- For a pre-Brownian motion and labels that are measurable functions of its
  increments over their own deterministic spans, the $\sigma$-algebra generated by any set of
  training labels that survive purging against every test span is independent of the
  $\sigma$-algebra generated by all test labels. Test spans may lie on both sides of a training
  span: the increments inside the two groups of spans are jointly Gaussian and uncorrelated. -/)]
  MathFinLib.indep_iSup_of_purged

attribute [blueprint "def:risk-contribution"
  (title := "Risk contribution")
  (statement := /-- The contribution $w_i(\Sigma w)_i$ of asset $i$ to the variance $w^\top\Sigma w$
  of a portfolio $w$ with covariance matrix $\Sigma$; the contributions sum to the variance
  (`sum_riskContribution_eq_variance`). -/)]
  MathFinLib.riskContribution

attribute [blueprint "thm:risk-parity-foc"
  (title := "The log-barrier first-order condition gives risk parity")
  (statement := /-- If every asset's marginal variance equals $c / w_i$ for one constant $c$
  (the uniform-budget log-barrier first-order condition), all risk contributions are equal. -/)]
  MathFinLib.isRiskParity_of_uniform_log_barrier_FOC

attribute [blueprint "thm:risk-parity-n-asset"
  (title := "N-asset risk parity exists and is unique")
  (statement := /-- For a positive definite covariance matrix $\Sigma$ on finitely many assets
  there is exactly one portfolio with $w_i > 0$, $\sum w_i = 1$ and equal risk contributions
  $w_i(\Sigma w)_i$. Existence: the log-barrier objective $\tfrac12 x^\top\Sigma x - \sum
  \log x_i$ is continuous and coercive in the coordinates $x_i = e^{u_i}$, and a minimiser has
  $x_i(\Sigma x)_i = 1$; uniqueness: $(x-y)^\top\Sigma(x-y) = -\sum (x_i-y_i)^2/(x_iy_i)$ for two
  such solutions. Equal risk budgets only. -/)]
  MathFinLib.existsUnique_isRiskParity_budget

attribute [blueprint "thm:two-asset-risk-parity"
  (title := "Risk parity for two assets")
  (statement := /-- For a two-asset covariance kernel with volatility parameters $\sigma_1$,
  $\sigma_2$ and correlation parameter $\rho$, the weights
  $(\sigma_2/(\sigma_1+\sigma_2),\sigma_1/(\sigma_1+\sigma_2))$ have equal variance
  contributions whenever $\sigma_1+\sigma_2\ne0$. -/)]
  MathFinLib.isRiskParity_riskParityWeightTwo

attribute [blueprint "thm:tangent-portfolio-efficient"
  (title := "Tangent portfolio")
  (statement := /-- For square-integrable returns $R_i$ with covariance matrix $\Sigma_{ij} =
  \mathrm{Cov}(R_i, R_j)$, a fully invested portfolio with $\Sigma w = \lambda(\mu - r_f)$ is a
  tangent portfolio and its return $\sum w_iR_i$ has the least variance among the fully invested
  portfolios with the same expected return. For a positive semidefinite $\Sigma$ in general, with
  $w^\top\Sigma w$ for the variance, this is `isTangentPortfolioN_and_dotProduct_mulVec_le`. -/)]
  MathFinLib.isTangentPortfolioN_covariance_and_variance_le

attribute [blueprint "thm:kkt-sufficiency"
  (title := "Karush–Kuhn–Tucker sufficiency for convex quadratic programs")
  (statement := /-- For the program $\min\, c^\top x + \tfrac12 x^\top C x$ with $C$ positive
  semidefinite subject to $a_k^\top x \le b_k$, a feasible point $x_0$ with multipliers $u_k
  \ge 0$ satisfying stationarity, $c + Cx_0 = -\sum_k u_ka_k$, and complementary slackness is
  a global minimiser. Sufficiency only; uniqueness for positive definite $C$ is
  `kkt_point_unique_of_posDef`. -/)]
  MathFinLib.kkt_sufficient

attribute [blueprint "thm:cml-risk-free-mix"
  (title := "A unique risky and risk-free blend at each Capital Market Line volatility")
  (statement := /-- For a square-integrable fund return $R$ with $\sigma_R = \sqrt{\mathrm{Var}(R)} > 0$
  and a constant risk-free rate $r_f$, every $\sigma \ge 0$ is attained by a unique nonnegative fund
  weight in $\alpha R + (1-\alpha)r_f$ at mean $r_f + \sigma (E[R] - r_f)/\sigma_R$. The companion
  identity `cml_weight_unique` gives $\alpha = \sigma/\sigma_R$ from the standard deviation
  formula for the blend. -/)]
  MathFinLib.existsUnique_cml_mix

attribute [blueprint "thm:black-litterman-scalar-mixed-estimation"
  (title := "Gaussian conditioning and mixed estimation for a single view")
  (statement := /-- Let $X$ and $\epsilon$ be jointly Gaussian and uncorrelated, with
  positive variances $s_0^2,s_1^2$ and $E[\epsilon]=0$. For the view $Q=X+\epsilon$ the
  conditional mean $E[X\mid Q]$ almost surely minimizes
  $\tfrac12((y-E[X])^2/s_0^2+(y-Q)^2/s_1^2)$ over $y\in\mathbb R$. Gaussian regression
  gives the scalar Black–Litterman mean. It solves the normal equation, so the matrix
  mixed-estimation theorem gives optimality. -/)]
  MathFinLib.isMinOn_blLoss_condExp

attribute [blueprint "thm:capm-from-sharpe-stationarity"
  (title := "CAPM from stationary squared Sharpe in a two-asset market")
  (statement := /-- For two square-integrable asset returns with the two-asset covariance matrix,
  suppose the market weights $(w,1-w)$ have nonzero variance and expected excess return. If the
  squared Sharpe ratio has derivative zero in $w$, each asset's expected excess return equals
  its covariance beta against the market times the market's expected excess return. The derivative
  condition implies tangency, which gives the covariance CAPM relation. -/)]
  MathFinLib.capm_covariance_of_sharpeSqTwo_critical

attribute [blueprint "thm:sdf-capm-hansen-jagannathan"
  (title := "CAPM from a discount factor affine in the market return")
  (statement := /-- If $m = a - bR_m$ prices a return $R_i$, the market return $R_m$ and the
  riskless return $r_f$ ($E[mR_i] = E[mR_m] = 1$, $r_f E[m] = 1$) and
  $\operatorname{Var}R_m \ne 0$, then $E[R_i] = r_f + \beta_i (E[R_m] - r_f)$ with
  $\beta_i = \operatorname{Cov}(R_i, R_m) / \operatorname{Var} R_m$. -/)]
  MathFinLib.capm_of_affine_discountFactor

attribute [blueprint "thm:hansen-jagannathan-bound"
  (title := "The Hansen–Jagannathan bound")
  (statement := /-- If a discount factor $m$ with $E[m] > 0$ prices a gross return $R$ with
  $\operatorname{Var} R > 0$ ($E[mR] = 1$) and the riskless return $r_f$ ($r_f E[m] = 1$), then the
  Sharpe ratio of $R$ satisfies $|E[R] - r_f| / \sigma(R) \le \sigma(m) / E[m]$, by
  Cauchy–Schwarz for $\operatorname{Cov}(m, R)$. -/)]
  MathFinLib.abs_sharpeRatio_le_of_discountFactor

attribute [blueprint "thm:market-hansen-jagannathan"
  (title := "The Hansen–Jagannathan bound for a market with a pricing measure")
  (statement := /-- Let $Q$ be a pricing measure up to $T$ of a market, $\mathrm{sdf} =
  \frac{d(Q|\mathcal F_T)}{d(P|\mathcal F_T)}\,\frac{N_0}{N_T}$, and let asset $i$ have a
  deterministic initial price $c \ne 0$ and a gross return $R_i = S_i(T)/S_i(0)$ with $R_i$ and
  $\mathrm{sdf}$ square integrable under $P$ and $\operatorname{Var}_P R_i > 0$. If
  $r_f\,E_P[\mathrm{sdf}] = 1$, then $|E_P[R_i] - r_f| / \sigma_P(R_i) \le
  \sigma_P(\mathrm{sdf}) / E_P[\mathrm{sdf}]$. The bound is the one for an abstract discount
  factor, applied to $\mathrm{sdf}$, which prices $R_i$ because $Q$ prices $S_i$. -/)]
  MathFinLib.Market.IsPricingMeasure.abs_sharpeRatio_le

attribute [blueprint "thm:market-sdf-capm"
  (title := "The security market line for a market with a pricing measure")
  (statement := /-- In the market of `thm:market-hansen-jagannathan`, if $\mathrm{sdf} = a - b R_j$
  is affine in the gross return of an asset $j$ with deterministic nonzero initial price, if $r_f
  E_P[\mathrm{sdf}] = 1$ and $\operatorname{Var}_P R_j \ne 0$, then every asset $i$ with a
  deterministic nonzero initial price and square-integrable return has $E_P[R_i] = r_f + \beta_i
  (E_P[R_j] - r_f)$, $\beta_i = \operatorname{Cov}_P(R_i, R_j)/\operatorname{Var}_P R_j$. -/)]
  MathFinLib.Market.IsPricingMeasure.capm_of_affine_sdf

attribute [blueprint "thm:marginal-utility-is-sdf"
  (title := "Marginal utility is the stochastic discount factor of a complete market")
  (statement := /-- Let a market on a finite sample space have a pricing measure $Q$ up to $T$, a
  reference measure $P$ charging every state, deterministic initial prices $\pi_k$, and terminal
  payoffs that span the states. At a portfolio $\theta$ of cost $w_0 > 0$ with terminal wealth
  $W > 0$, $u'(W) > 0$, and $\sum_\omega P\{\omega\}\,u'(W_\omega)\,W^d_\omega = 0$ for every
  budget-neutral $d$, there is $\mu > 0$ with $u'(W_\omega) = \mu\,\mathrm{sdf}(\omega)$ for every
  state $\omega$. A local maximum of $\int u(W)\,dP$ on the budget set is stationary
  (`exists_deriv_eq_mul_sdf_of_isLocalMaxOn`). Global optimality and incomplete markets are not
  covered. -/)]
  MathFinLib.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary

attribute [blueprint "thm:log-optimal-numeraire-one-period"
  (title := "A stationary log portfolio is the numéraire portfolio, one period")
  (statement := /-- In the market of `thm:marginal-utility-is-sdf` with $u = \log$, a stationary
  portfolio of cost $w_0 > 0$ and wealth $W > 0$ has $\mathrm{sdf}(\omega) = w_0 / W_\omega$ in
  every state, so $E_P[S_k(T)/W] = S_k(0)/w_0$ for every asset $k$
  (`integral_div_logOptimal_mul`): prices
  deflated by that wealth are $P$-martingales over the one period. The continuous-time
  statement is `thm:log-optimal-numeraire`. -/)]
  MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal

attribute [blueprint "thm:expected-utility-integral"
  (title := "Expected utility is the integral against the lottery")
  (statement := /-- For non-negative weights $p$ on a finite set $s$, the expected utility
  $\sum_{i \in s} p_i u_i$ is $\int u \, d\mu$ for $\mu = \sum_{i \in s} p_i \delta_i$
  (`Measure.ofWeights s p`). -/)]
  MathFinLib.expectedUtility_eq_integral

attribute [blueprint "thm:finite-utility-marginal-pricing"
  (title := "Optimal utility in a finite gains market is equivalent to marginal-utility pricing")
  (uses := ["def:finite-gain-pricing", "def:expected-utility"])
  (statement := /-- In a finite nonempty state space with positive physical weights, an
  attainable wealth on an open statewise domain of a concave utility is optimal exactly when
  its normalized weighted positive marginal utilities give a pricing probability vector. -/)]
  MathFinLib.isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains

attribute [blueprint "thm:finite-utility-affine-duality"
  (title := "Statewise affine dual bounds attain the finite utility optimum")
  (uses := ["thm:finite-utility-marginal-pricing"])
  (statement := /-- Suppose an interior attainable wealth maximizes expected concave utility
  with positive marginal utility in each state. The optimal value minimizes affine utility
  majorant costs over the pricing probability vectors and positive multipliers. The tangent
  at the optimum supplies the intercepts and gives equality. -/)]
  MathFinLib.isLeast_expectedUtility_affine_bounds

attribute [blueprint "thm:finite-log-optimal-wealth"
  (title := "A finite gains market admits a unique positive log-optimal wealth")
  (uses := ["def:finite-gain-pricing", "def:expected-utility"])
  (statement := /-- With positive physical weights, positive capital and a strictly positive
  pricing vector, a finite gains market admits a unique wealth maximizing expected log utility
  among the attainable positive wealths. Redundant holdings can produce the same wealth. -/)]
  MathFinLib.existsUnique_isMaxOn_logUtility

attribute [blueprint "def:one-period-optimal-portfolio"
  (title := "Optimal portfolio in one period")
  (statement := /-- In a one-period market with discounted excess return $Y$ on any probability
  space, a portfolio $\theta$ is optimal from the capital $w$ for the utility $u$ when
  $u(w+\langle\theta,Y\rangle)$ is integrable and its expectation is the largest among the
  portfolios for which it is integrable. For $u$ bounded above the others have expected utility
  $-\infty$ (`isOptimalPortfolio_iff_lintegral`). -/)]
  MathFinLib.OnePeriodVector.IsOptimalPortfolio

attribute [blueprint "thm:one-period-utility-maximisation"
  (title := "An optimal portfolio exists exactly when there is no arbitrage")
  (uses := ["def:one-period-optimal-portfolio"])
  (statement := /-- In a one-period market with finitely many assets on any probability space, let
  $u$ be a concave, strictly increasing utility on the real line, bounded above. From every initial
  capital an optimal portfolio exists if and only if there is no arbitrage. The returns need not be
  integrable and assets may be redundant. For a strictly concave $u$ two optimal portfolios differ
  by one whose gain is almost surely zero (`IsOptimalPortfolio.iff_sub_mem_gainsKernel`). -/)]
  MathFinLib.OnePeriodVector.exists_isOptimalPortfolio_iff_noArbitrage

attribute [blueprint "thm:one-period-marginal-utility-pricing"
  (title := "Marginal utility at the optimal wealth is a pricing density")
  (uses := ["def:one-period-optimal-portfolio", "def:emm"])
  (statement := /-- Let $S$ be the adapted discounted price of finitely many assets at the dates $0$
  and $1$ on any probability space, with trivial information at $0$, and $u$ a concave, strictly
  increasing and differentiable utility on the real line. Let every portfolio near $\theta$ have
  finite expected utility. Then $\theta$ is optimal from the capital $w$ if and only if
  $u'(w+\langle\theta,S_1-S_0\rangle)$, normalised, is the density of an equivalent martingale
  measure. Integrability of $u'(w+\langle\theta,S_1-S_0\rangle)(S_1-S_0)$ at an optimal $\theta$
  does not suffice: the worked example `HeavyTailedClaims` has a counterexample. -/)]
  MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isEMM

attribute [blueprint "thm:finite-dynamic-log-optimal-ftap"
  (title := "Absence of arbitrage is equivalent to unique finite dynamic log-optimal wealth")
  (uses := ["thm:dmw-ftap", "thm:finite-log-optimal-wealth"])
  (statement := /-- For an adapted discounted price process on a finite full-support state space
  and finite horizon, no arbitrage is equivalent to the existence of a unique positive log-optimal
  terminal wealth from positive cash using bounded predictable trading. -/)]
  MathFinLib.noArbitrage_iff_existsUnique_dynamicLogOptimal

attribute [blueprint "thm:finite-dynamic-log-numeraire"
  (title := "The dynamic log optimum is a numéraire under the physical law")
  (uses := ["thm:change-of-numeraire", "thm:finite-dynamic-log-optimal-ftap"])
  (statement := /-- An attained positive log-optimal terminal wealth, formed by bounded
  predictable trading on a finite state space with full support, has a positive wealth
  process at each date up to the horizon. Every such trading wealth, divided by that process
  and frozen at the horizon, is a physical martingale. -/)]
  MathFinLib.martingale_div_dynamicLogOptimal
-- ===== choice/equilibrium: Equilibrium =====

attribute [blueprint "thm:capm-equilibrium"
  (title := "CAPM from market clearing")
  (statement := /-- Mean--variance investors with risk tolerances $t_k>0$ and a common
  covariance matrix of square-integrable returns hold optimal positions adding up to the market
  portfolio $w_M$ with $\mathrm{Var}(R_M)\ne0$. Then every excess return is $m_i = \beta_i\,(w_M\cdot m)$ with
  $\beta_i=\mathrm{Cov}(R_i,R_M)/\mathrm{Var}(R_M)$; the excess returns are
  $\Sigma w_M/\sum_k t_k$. -/)]
  MathFinLib.capm_of_market_clearing

attribute [blueprint "def:single-index-covariance"
  (title := "Covariance of the single-index model")
  (statement := /-- In Sharpe's single-index model $R_i = \beta_i R_M + \epsilon_i$ the covariance of
  two returns is $\beta_i\beta_j\sigma_M^2$, plus $\operatorname{Var}(\epsilon_i)$ when $i = j$. -/)]
  MathFinLib.covariance_singleIndex

attribute [blueprint "thm:single-index-variance-by-beta"
  (title := "Single-index variance decomposition by portfolio beta")
  (statement := /-- In a single-index model $R_i = b_iR_M + \epsilon_i$ with square-integrable
  returns and shocks, let the shocks be uncorrelated with the market and with one another, and
  let $\mathrm{Var}(R_M) \ne 0$. Then for $R_p = \sum_i w_i R_i$,
  $\mathrm{Var}(R_p) = \beta(R_p,R_M)^2\mathrm{Var}(R_M) + \sum_i w_i^2\mathrm{Var}(\epsilon_i)$,
  where $\beta(R_p,R_M)=\mathrm{Cov}(R_p,R_M)/\mathrm{Var}(R_M)$. The proof evaluates the
  portfolio beta from `beta_covariance_finset` and `beta_singleIndex`. -/)]
  MathFinLib.variance_singleIndex_portfolio_eq_beta

attribute [blueprint "thm:apt-pricing"
  (title := "APT exact-factor pricing")
  (statement := /-- In a market with $K$ factors whose assets $i$ pay $a_i + \sum_k
  \beta_{ik} F_k$ at $T$ under a pricing measure with a deterministic numéraire, the constant
  parts $a_i$ of the payoffs are affine in the loadings at the asset prices: there are
  $\lambda_0$ and $\lambda_k$ with
  $a_i = p_i \lambda_0 + \sum_k \beta_{ik} \lambda_k$ on the asset set, where $p_i$ is the
  price of the claim paying asset $i$ at $T$. The pricing measure delivers the exact-factor
  no-arbitrage condition (`exactFactorNoArbitrage_of_pricingMeasure`), and the condition
  yields the decomposition by finite-dimensional duality. Companion results, proved as
  separate theorems and not part of the tagged statement: at unit prices the decomposition is
  `exists_premia_of_exactFactorNoArbitrage`, with $\lambda_0$ the payoff of a zero-loading
  asset $i_0$ on the set (`lam0_eq_of_zeroLoadingAsset`); in the one-factor case with the
  market portfolio as the factor, the loading the CAPM beta, the tangency first-order
  condition, and a zero-loading and a nonzero-loading asset on the set, every premia
  decomposition of the excess returns takes the security market line's form
  (`factorPremium_eq_marketPremium`). -/)]
  MathFinLib.exists_premia_of_isPricingMeasure

attribute [blueprint "def:market-beta"
  (title := "Market beta")
  (statement := /-- The covariance of the return of an asset with the market return, divided by the
  variance of the market return. -/)]
  MathFinLib.beta

-- ===== choice/dynamic: Dynamic choice =====

attribute [blueprint "thm:kelly-criterion"
  (title := "The Kelly fraction is a critical point of the growth rate")
  (statement := /-- For win probability $p \in (0,1)$ and odds $b > 0$, the expected log
  growth of one bet, $g(f) = p\log(1+fb) + (1-p)\log(1-f)$, has derivative zero at the Kelly
  fraction $f^* = (pb - q)/b$, $q = 1-p$: the first-order condition of growth-optimal betting.
  Over $n$ repeated bets the growth is $n\,g$, with the same stationary fraction
  (`kelly_n_periods_deriv_at_kelly`). With $\log x \le x - 1$ the condition gives the global
  form, Kelly's inequality: $f^*$ maximises $g$ among the fractions with positive wealth in both
  states (`kelly_log_le`). In continuous time with constant coefficients the best fraction for the
  logarithm is in \ref{thm:merton-adapted-strategies}. That its wealth is a numéraire is not proved
  (`thm:log-optimal-numeraire`). -/)]
  MathFinLib.kellyGrowth_deriv_at_kelly

attribute [blueprint "thm:kelly-fixed-fraction-horizon"
  (title := "The Kelly fraction maximizes log growth across iid repetitions")
  (statement := /-- Repeat a fixed fraction $f$ over $n$ iid bets with win probability
  $p\in(0,1)$ and odds $b>0$. When both one-period multipliers are positive, the
  expected log of compounded wealth is $n$ times the one-bet objective. Among
  these fixed fractions the one-period Kelly fraction maximizes the expected log
  of compounded wealth for every finite horizon. -/)]
  MathFinLib.kellyGrowth_prod_n_periods_le

attribute [blueprint "thm:kelly-position-pricing-probability"
  (title := "The physical and pricing probabilities determine the Kelly position")
  (statement := /-- In the two-state Kelly market with $p\in(0,1)$ and $b>0$, let
  $Q$ be a pricing measure up to date one. The Kelly fraction is positive exactly
  when the physical probability of a win exceeds its $Q$ probability and is zero
  exactly when the two agree. The bond and bet span the states, so every pricing
  measure is the fair-odds law. -/)]
  MathFinLib.kellyMarket_position_of_isPricingMeasure

attribute [blueprint "thm:kelly-even-money-sigmoid-pricing"
  (title := "The sigmoid Kelly stake makes the even-money bet fair")
  (statement := /-- With even-money odds and $0<p<1$, consider a stake $f$ with
  $1+f>0$ and $1-f>0$. The weights $p/(1+f)$ and $(1-p)/(1-f)$ price the bet at zero
  exactly when $f=m_w(\sqrt w\,z)$, where $w>0$, $m_w(x)=x/\sqrt{w+x^2}$ and
  $z=(p-1/2)/\sqrt{p(1-p)}$. -/)]
  MathFinLib.kellyEvenMoney_pricesBet_iff_betSize

attribute [blueprint "thm:kelly-is-log-optimal"
  (title := "The Kelly wealth is the numéraire portfolio of the betting market")
  (statement := /-- In the two-state market of a bond (price $1$) and a bet of odds $b > 0$ won with
  probability $p \in (0,1)$, the portfolio of one bond and the fraction $f^* = (pb - q)/b$ on the
  bet is a local maximum of the expected log wealth on the budget set (`kelly_isLocalMaxOn`, from
  Kelly's inequality, the global form of `thm:kelly-criterion`), hence stationary, so by
  `thm:log-optimal-numeraire-one-period` its terminal wealth $W$ satisfies $\mathrm{sdf} = 1/W$
  under the fair-odds pricing measure $q_+ = 1/(b+1)$, $q_- = b/(b+1)$, and
  $E_P[S_k(1)/W] = S_k(0)$ for the bond and the bet (price $0$). The market is complete. -/)]
  MathFinLib.kellyMarket_numeraire_portfolio

attribute [blueprint "thm:hjb-verification"
  (title := "Verification for the Hamilton–Jacobi–Bellman equation")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable",
    "thm:ito-formula-predictable-coefficients"])
  (statement := /-- Run $dX = b(t,X,u)\,dt + \sigma(t,X,u)\,dB$, with measurable coefficients and a
  predictable control $u$, from $x$ at $t_0<T$ until the state leaves an open domain $D$ or until
  $T$. The reward is $\int f\,dt$ until then plus $g$ at the end. Let $V$ be $C^{1,2}$ on an open set
  that contains $[0,T)\times D$ and continuous up to the end, with
  $\partial_tV + \sup_a(b\cdot\nabla V + \tfrac12\mathrm{tr}(\sigma\sigma^\top\nabla^2V) + f)\leq0$,
  and $V\geq g$ where control ends. If $V$ plus the collected rewards has an integrable lower bound
  along a control, its expected reward is at most $V(t_0,x)$. What the expression falls short of zero
  along the control, integrated over time, has an expectation of at most the difference
  (`lintegral_gap_le`). A control attains $V(t_0,x)$ if it makes the expression zero along its path,
  collects $g=V$ at its end and has $\nabla V^\top\sigma$ in $L^2(dt\otimes P)$. So $V(t_0,x)$ is the
  greatest of the integrable expected rewards over any class of controls with such lower bounds that
  contains it. -/)]
  MathFinLib.StochasticControl.ControlProblem.IsSupersolution.isGreatest

attribute [blueprint "thm:hjb-verification-infinite-horizon"
  (title := "Verification for a discounted problem on an infinite horizon")
  (uses := ["thm:hjb-verification"])
  (statement := /-- Run the controlled diffusion of \ref{thm:hjb-verification}, with continuous
  Brownian paths, from $x\in D$ for ever or until its state $X$ leaves the open domain $D$. It earns
  a running reward $f$, and a payoff $g$ at the exit, both discounted at the rate $\delta$, which
  may have any sign. Let $v$ be $C^2$ in $D$ and continuous on the admissible states, with
  $\delta v\geq b\cdot\nabla v+\tfrac12\mathrm{tr}(\sigma\sigma^\top\nabla^2v)+f$ in $D$ for every
  control value and $v\geq g$ on the admissible states outside $D$. A nonnegative function of time
  and state is transversal along a control if for every $T$ its values at the stopping times up to
  $T$ and the exit are uniformly integrable and its mean over the paths still in $D$ at the time $T$
  has the lower limit $0$ for $T\to\infty$. A control for which the negative part of
  $e^{-\delta t}v(X_t)$ is transversal has an expected discounted reward of at most $v(x)$. The
  reward is a number in $[-\infty,\infty]$, and no integrability is asked. The control reaches
  $v(x)$ only if it attains equality at almost all times (`hamiltonian_ae_eq`). In any class of such
  controls $v(x)$ is the greatest reward if one of them attains equality at almost all times, has
  $v\leq g$ at its exit, a transversal positive part and a reward that is not $-\infty$. For
  $\delta>0$ and a bounded $v$ both parts are transversal along every control
  (`isGreatest_of_bounded`). They also are if a majorant of $|v|$ stays, up to each time, below an
  integrable variable along the control and its mean there grows at a rate below $\delta$
  (`isTransversal_discount_of_moment`). If a control attains equality at almost all times
  and $v=g$ at its
  exit, both parts are transversal and its reward is not $-\infty$, then the reward is $v(x)$,
  optimal or not (`expectedReward_discount_eq`). -/)]
  MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest

attribute [blueprint "thm:hjb-stationary-viscosity"
  (title := "The value of a discounted problem is the only bounded viscosity solution")
  (uses := ["thm:hjb-verification-infinite-horizon", "thm:hjb-viscosity-comparison"])
  (statement := /-- Let $v$ be a bounded $C^2$ solution on $\mathbb R^n$ of
  $\delta v=\sup_a(b_a\cdot\nabla v+\tfrac12\mathrm{tr}(\sigma_a\sigma_a^\top\nabla^2v)+f_a)$ with
  $\delta>0$, for coefficients that satisfy the hypotheses of \ref{thm:hjb-viscosity-comparison}.
  Then every bounded viscosity solution of the equation is $v$. If an admissible control from $x$
  attains the maximum along its path and its reward is not $-\infty$, then $v(x)$ is the greatest
  expected discounted reward. That a $C^2$ solution exists is a hypothesis. -/)]
  MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_isViscositySolution

attribute [blueprint "thm:merton-portfolio-fraction"
  (title := "The Merton fraction")
  (uses := ["def:brownian-motion"])
  (statement := /-- An investor with $U'(z)=z^{-\gamma}$, $\gamma>0$, that is power utility or, for
  $\gamma=1$, the logarithm, holds the constant fraction $\pi$ of the wealth $w$ in a stock with the
  return $m\,dt+\sigma\,dB$, $\sigma\neq0$, and the rest at the rate $r$. Let $w>0$ and $T>0$. The
  expected utility after the time $T$ is that of the sure wealth
  $w\exp((r+\pi(m-r)-\tfrac12\gamma\sigma^2\pi^2)T)$ (`integral_utility_fractionWealth`). Over all
  real $\pi$ it is greatest at $\pi^*=(m-r)/(\gamma\sigma^2)$ and at no other fraction. -/)]
  MathFinLib.MertonPortfolio.isMaxOn_integral_utility_fractionWealth_iff

attribute [blueprint "thm:merton-adapted-strategies"
  (title := "Merton's portfolio problem over adapted strategies")
  (uses := ["def:local-ito-pathwise-square-integrable", "thm:ito-formula-predictable-coefficients",
    "thm:hjb-verification", "thm:merton-portfolio-fraction"])
  (statement := /-- The investor of \ref{thm:merton-portfolio-fraction} may hold any predictable amount
  $\varphi$ of finite energy in the stock, so that $dX=(rX+\varphi(m-r))\,dt+\sigma\varphi\,dB$, as
  long as the wealth $X$ is never negative. For $\gamma\geq1$, where the utility tends to $-\infty$
  at zero, the terminal wealth has to be positive. The greatest expected utility of $X_T$ is
  $U(w\,e^{\kappa T})$ with $\kappa=r+(m-r)^2/(2\gamma\sigma^2)$, and the constant fraction $\pi^*$
  attains it. Every optimal strategy has $\varphi=\pi^*X$ at almost all times
  (`IsWealth.ae_eq_mertonFraction_mul`). The upper bound is that of \ref{thm:hjb-verification},
  applied to the wealth plus a small bank deposit. For $0<\gamma<1$ and wealth that stays positive
  the result is an instance of the whole theorem (`isGreatest_integral_reward_crraUtility`). A
  portfolio with a nonnegative value that is self-financing in the sense of
  \ref{def:self-financing-portfolio} is such a strategy
  (`exists_isWealth_of_isSelfFinancingPortfolio`). -/)]
  MathFinLib.MertonPortfolio.isGreatest_integral_utility

-- ===== choice/trading: Strategic trading =====

attribute [blueprint "thm:glosten-milgrom-quote"
  (title := "Glosten–Milgrom bid and ask quotes")
  (statement := /-- On a finite measure space, the conditional expectation of the asset value given
  the trade direction equals almost everywhere the ask $\int V\,d\mu[\cdot\mid B]$ on the buy event
  and the bid $\int V\,d\mu[\cdot\mid B^c]$ on the sell event (`condExp_payoff_eq_quote`). In the
  sequential model these are the dealer's quotes after the first order: almost surely the ask if it
  is a buy and the bid if it is a sell. In the one-trade model with value prior in $(0,1)$, a
  positive share of informed traders and two asset values $V_L < V_H$, the spread is strictly
  positive (`Execution.spread_pos_of_model`). -/)]
  MathFinLib.Execution.gmQuote_one_ae_eq_quote

attribute [blueprint "thm:conditional-expectation-pricing-measure"
  (title := "Efficient prices are martingales")
  (statement := /-- For a probability measure $P$, a filtration $\mathcal G$ on $\mathbb N$ and a
  value $V$, $P$ is a pricing measure, at every horizon, of the discrete market with unit numéraire
  whose asset is $n \mapsto \mathbb E_P[V \mid \mathcal G_n]$. Two microstructure models supply such
  prices: the sequential Glosten–Milgrom dealer's quote after $n$ orders is $\mathbb E_P[V \mid
  \mathcal G_n]$ (`gmQuote_isPricingMeasure`), and the one-period Kyle market maker's price is the
  conditional expectation of the value given the order flow (`kyleMarket_isPricingMeasure`). -/)]
  MathFinLib.Execution.isPricingMeasure_toMarket_condExp

attribute [blueprint "thm:kyle-equilibrium"
  (title := "Kyle single-period equilibrium")
  (statement := /-- In the one-period Kyle model with Gaussian fundamental value $V \sim N(m, \tau^2)$
  and independent Gaussian noise trading $U \sim N(0, \sigma^2)$, the strategy $\varphi(v) =
  (\sigma/\tau)(v - m)$ and the pricing rule $p(y) = m + (\tau/(2\sigma))\,y$ form an
  equilibrium: $\varphi(v)$ maximises the expected profit $\mathbb E[(v - p(x + U))\,x]$ over the
  orders $x$ at every value $v$, and $p(\varphi(V) + U) = \mathbb E[V \mid \varphi(V) + U]$
  almost surely; the price impact is $\lambda = \tau/(2\sigma)$. That no other equilibrium
  exists is `thm:kyle-equilibrium-unique`. -/)]
  MathFinLib.kyleEquilibrium_exists

attribute [blueprint "thm:kyle-equilibrium-unique"
  (title := "Uniqueness of the Kyle equilibrium")
  (statement := /-- In the one-period Kyle model with Gaussian fundamental value $V \sim N(m, \tau^2)$
  and independent Gaussian noise trading $U \sim N(0, \sigma^2)$, $\tau, \sigma > 0$, a Borel
  strategy $\varphi$ and a Borel pricing rule $p$ form an equilibrium ($\varphi(v)$ maximises
  $\mathbb E[(v - p(x + U))\,x]$ over the orders $x$ at every value $v$, and
  $p(\varphi(V) + U) = \mathbb E[V \mid \varphi(V) + U]$ almost surely) if and only if
  $\varphi(v) = (\sigma/\tau)(v - m)$ at every $v$ and the price is
  $m + (\tau/(2\sigma))(\varphi(V) + U)$ almost surely (Monteiro–Tourky 2026).
  An earlier Lean proof is Ali Shehral's (November 2026); the proof here is by Alfredo Garcia. -/)]
  MathFinLib.kyleEquilibrium_iff

attribute [blueprint "thm:kyle-sequential"
  (title := "Kyle's sequential auctions")
  (uses := ["thm:kyle-equilibrium-unique"])
  (statement := /-- In Kyle's model with $N$ auctions, a normal value $V \sim N(p_0, \sigma_v^2)$ and
  independent normal noise orders of variances $\sigma_u^2\,\Delta t_n > 0$, the difference
  equations for $(\lambda_n, \beta_n, \alpha_n, \delta_n, \Sigma_n)$ have exactly one solution with
  $\lambda_n(1 - \alpha_n\lambda_n) > 0$. The linear rule with the slopes $\lambda_n$ is part of an
  equilibrium. In every equilibrium with square-integrable orders that depend on the value and the
  past prices, and whose price is affine in the current order flow with constant slope and Borel in
  the past order flow, almost surely the insider orders $\beta_n \Delta t_n (V - p_{n-1})$, the
  price moves by $\lambda_n$ times the order flow, the conditional variance of $V$ after auction $n$
  is $\Sigma_n$, and the conditional expected profit from auction $n$ on is
  $\alpha_{n-1}(V - p_{n-1})^2 + \delta_{n-1}$ (Kyle 1985; the number of the theorem was not checked
  against the paper). The pricing rule is the linear one at almost every order flow. -/)]
  MathFinLib.KyleSequential.kyleSequentialEquilibrium

attribute [blueprint "def:glosten-milgrom-posterior"
  (title := "Belief after a buy order")
  (statement := /-- The probability $\theta(1+p)/(1+p(2\theta-1))$ that the value is high after a
  buy order, for the prior $\theta$ and the share $p$ of informed traders. -/)]
  MathFinLib.Execution.postBuy

-- ===== risk/measures: Risk measures =====

attribute [blueprint "def:pricing-functional" (title := "The pricing functional")
  (statement := /-- A market is a filtered space with traded assets and a positive numéraire. A
  pricing measure up to $T$ is a probability measure equivalent to the reference measure on
  $\mathcal F_T$ under which every deflated asset, frozen at $T$, is a martingale, and the price of
  a contract under it is the expectation of its deflated cash flows. State-price pricing, the
  change of numéraire, the conditional bond price, superreplication and gains-neutral measures are
  instances. -/)]
  MathFinLib.Market.price

attribute [blueprint "def:market-upper-price" (title := "The upper market price")
  (statement := /-- The upper price of a claim is the supremum of its market values over
  the pricing measures in the specified family. The range of prices is required to be
  nonempty and bounded above for the supremum to give an upper price. -/)]
  MathFinLib.Market.superPrice

attribute [blueprint "thm:market-upper-price-coherent"
  (title := "The upper market price is a coherent risk measure")
  (uses := ["def:market-upper-price", "def:coherent-risk-measure"])
  (statement := /-- On a finite state space, with a reference measure charging every state and a
  nonempty family of pricing measures, the upper price of a contract is a coherent risk measure
  of its deflated payoff. -/)]
  MathFinLib.Market.exists_coherentRisk_eq_superPrice

attribute [blueprint "thm:superhedging-duality"
  (title := "Superhedging duality, one period and finitely many states")
  (statement := /-- In the one-period finite-state market with a martingale probability vector,
  the superhedging price of a claim $Y$ is the least upper bound of $\sum_n q_n Y_n$ over the
  martingale probability vectors $q$. The supremum is over all martingale probability vectors,
  which may vanish on states, and whether it is attained is not claimed.
  For a reference measure charging every state it is a coherent risk measure of the claim,
  represented by the martingale probability vectors (`isCoherentRiskMeasure_superhedgingPrice`,
  `representingSet_superhedgingPrice`). -/)]
  MathFinLib.superhedgingPrice_isLUB

attribute [blueprint "thm:hedged-coherent-risk-duality"
  (title := "Coherent risk after hedging is a supremum over pricing scenarios")
  (uses := ["thm:coherent-risk-representation", "def:finite-gain-pricing"])
  (statement := /-- On a finite state space, for a coherent risk measure $\rho$ and a linear
  space $G$ of zero-cost gains, if some representing vector of $\rho$ gives every gain mean zero
  then $\inf_{g\in G}\rho(H-g)$ is the largest $E_q[H]$ over those vectors; otherwise it is
  not bounded below. Attainment of the infimum is not claimed. -/)]
  MathFinLib.isGreatest_hedgedRisk

attribute [blueprint "thm:hedged-expected-shortfall"
  (title := "Hedged expected shortfall is a good-deal price")
  (uses := ["thm:hedged-coherent-risk-duality", "thm:expected-shortfall-coherent"])
  (statement := /-- On a finite probability space, if some pricing vector has density at most
  $(1-\alpha)^{-1}$, the least $\mathrm{ES}_\alpha(H-g)$ is the largest $E_q[H]$ over the
  pricing vectors with that cap. -/)]
  MathFinLib.isGreatest_hedgedRisk_expectedShortfall

attribute [blueprint "thm:market-grid-superhedging"
  (title := "Superhedging duality on a one-period market grid")
  (uses := ["thm:dmw-ftap", "thm:superhedging-duality"])
  (statement := /-- In a finite-state market with finitely many assets, trivial information
  at the first of two trading dates, deterministic initial prices in numéraire units, a
  full-support reference probability and no joint arbitrage, the infimum of initial capital
  to superhedge a measurable terminal asset payoff is the supremum of its prices under the
  sampled market's pricing measures.
  Both the holdings' payoffs and the claim are expressed in numéraire units. -/)]
  MathFinLib.Market.superPrice_onGrid_eq_superhedgingPrice

attribute [blueprint "thm:discrete-superhedging-duality"
  (title := "Superhedging duality in discrete time on any probability space")
  (uses := ["def:emm", "thm:dmw-multi-asset"])
  (statement := /-- In an arbitrage-free market with finitely many assets and dates on any
  probability space, a number $x$ and the gains of predictable positions, bounded or not, dominate a
  measurable claim almost surely if and only if every equivalent martingale measure that integrates
  the claim gives it a price of at most $x$. Hence the infimum of the constant superhedging capitals
  of a nonnegative measurable claim is the supremum of its prices in $[0,\infty]$
  (`iInf_superhedgingCapital_eq_iSup_lintegral`), and a finite supremum is the least such capital
  (`isLeast_superhedgingCapital_iSup_lintegral`). -/)]
  MathFinLib.predictablySuperhedges_const_iff_forall_integral_le

attribute [blueprint "thm:discrete-optional-decomposition"
  (title := "Optional decomposition in discrete time on any probability space")
  (uses := ["def:emm", "thm:dmw-multi-asset"])
  (statement := /-- In an arbitrage-free market with finitely many assets and dates on any
  probability space, an adapted process is a supermartingale up to the horizon under every
  equivalent martingale measure if and only if each of them integrates it at every date and it is,
  almost surely, its initial value plus the gains of predictable positions less one adapted
  increasing process that starts at zero. -/)]
  MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition

attribute [blueprint "thm:dynamic-superhedging"
  (title := "Dynamic superhedging on a finite state space")
  (uses := ["def:emm", "thm:discrete-superhedging-duality"])
  (statement := /-- In a finite-state market over a finite horizon with an equivalent
  martingale measure and a full-support reference law, the infimum of the cash needed to hedge a
  claim by bounded predictable trading equals the supremum of its equivalent martingale
  prices. -/)]
  MathFinLib.dynamicSuperhedgingPrice_isLUB_emmPriceRange

attribute [blueprint "thm:dynamic-superhedge-attainment"
  (title := "Attainment of the dynamic hedging cost")
  (uses := ["thm:dynamic-superhedging"])
  (statement := /-- With an equivalent martingale measure for a finite full-support
  state space, there is a bounded predictable strategy whose terminal wealth at the
  infimum superhedging capital dominates the claim at every state. -/)]
  MathFinLib.exists_dynamicSuperhedge_at_price

attribute [blueprint "thm:dynamic-market-grid-superhedging"
  (title := "Dynamic superhedging in the sampled market")
  (uses := ["thm:dynamic-superhedging", "def:market-upper-price", "thm:dmw-ftap"])
  (statement := /-- On a finite arbitrage-free grid with a full-support reference law, the
  upper price of a terminal asset payoff in the sampled market equals the dynamic hedging
  cost. Both the asset prices and the payoff are quoted in units of the numéraire. -/)]
  MathFinLib.Market.superPrice_onGrid_eq_dynamicSuperhedgingPrice

attribute [blueprint "thm:finite-optional-decomposition"
  (title := "Optional decomposition on a finite state space")
  (uses := ["thm:discrete-optional-decomposition"])
  (statement := /-- On a finite state space with a full-support reference law and an
  equivalent martingale measure, a process that is a supermartingale under every
  equivalent martingale measure equals its initial value plus its predictable trading
  gains less adapted increasing consumption. The identities hold in every state at
  every date through the horizon. -/)]
  MathFinLib.exists_optionalDecomposition

attribute [blueprint "thm:finite-complete-superhedging"
  (title := "Superhedging at the unique price in a finite complete market")
  (uses := ["thm:superhedging-duality"])
  (statement := /-- With deterministic initial prices and numéraire, full support and
  terminal assets spanning the finite state space, a pricing measure's value of a
  single payment equals its buy-and-hold superhedging cost. The payoff span forces all
  martingale probability vectors to coincide. -/)]
  MathFinLib.Market.IsPricingMeasure.price_pay_eq_superhedgingPrice

attribute [blueprint "thm:superhedging-price-lower-bound"
  (title := "The superhedging price dominates every martingale price")
  (statement := /-- For every martingale probability vector $q$ and every claim $Y$,
  $\sum_n q_n Y_n$ is at most the superhedging price of $Y$. -/)]
  MathFinLib.le_superhedgingPrice

attribute [blueprint "def:convex-risk-measure"
  (title := "Convex risk measure")
  (statement := /-- A functional on the integrable losses of $(\Omega, P)$ that is monotone,
  translation invariant, $\rho(X + m) = \rho(X) + m$, and convex. Every coherent risk measure is
  one: `IsCoherentRiskMeasure` extends it. -/)]
  MathFinLib.IsConvexRiskMeasure

attribute [blueprint "def:coherent-risk-measure"
  (title := "Coherent risk measure")
  (statement := /-- The Artzner–Delbaen–Eber–Heath axioms for a functional on the integrable
  losses of $(\Omega, P)$: monotonicity, translation invariance, positive homogeneity and
  subadditivity. -/)]
  MathFinLib.IsCoherentRiskMeasure

attribute [blueprint "thm:coherent-risk-representation"
  (title := "Robust representation of coherent risk measures on a finite space")
  (statement := /-- On a finite state space a coherent risk measure $\rho$ of losses is the
  least upper bound of the expected losses $\sum_i q_i L_i$ over its representing set of
  probability vectors. The general representation on $L^\infty(\Omega,P)$ uses the Fatou
  property. On a finite space the property follows from coherence. -/)]
  MathFinLib.coherentRisk_isLUB

attribute [blueprint "thm:coherent-risk-contributions"
  (title := "Risk contributions are unique at almost every portfolio")
  (uses := ["def:coherent-risk-measure", "thm:coherent-risk-representation", "thm:alexandrov"])
  (statement := /-- Let $\rho$ be a coherent risk measure on a finite state space and $X$ the matrix
  of the losses of one unit of each line in each state. A worst-case scenario of a loss $L$ is a
  representing probability vector $q$ with $\sum_i q_iL_i = \rho(L)$, and $\rho$ has the gradient $q$
  at $L$ if and only if $q$ is the only one (`IsCoherentRiskMeasure.hasGradientAt_iff`). At almost
  every vector $w$ of sizes all worst-case scenarios of $wX$ give the lines the same expected
  losses $Xq$. They are the gradient of $w \mapsto \rho(wX)$, the Euler allocation, and are
  differentiable at $w$ for every choice of the scenarios. Nothing is said about a given $w$. -/)]
  MathFinLib.IsCoherentRiskMeasure.ae_exists_contribution_eq

attribute [blueprint "thm:convex-risk-representation"
  (title := "Representation of convex risk measures")
  (uses := ["def:convex-risk-measure", "def:fatou-property"])
  (statement := /-- Let $\rho$ be a function of the losses in $L^\infty(\Omega,P)$ that is monotone,
  cash additive and convex (the axioms of a convex risk measure, for bounded losses) and has the
  Fatou property. Then $\rho(X)=\sup_Q(E_Q[X]-\alpha(Q))$ over the probability measures $Q\ll P$,
  with the penalty $\alpha(Q)=\sup_X(E_Q[X]-\rho(X))$. Its values at these measures are in
  $(-\infty,\infty]$. No smaller penalty represents $\rho$
  (`IsRepresentedByPenalty.leastPenalty_le`), and every function represented by a penalty has the
  four properties (`isConvexOnBoundedLosses_and_hasFatouProperty_iff`). -/)]
  MathFinLib.convexRisk_representation

attribute [blueprint "thm:delbaen-representation"
  (title := "Delbaen's representation of coherent risk measures")
  (uses := ["thm:convex-risk-representation"])
  (statement := /-- For a coherent risk measure of losses on $L^\infty(\Omega,P)$ the following
  are equivalent: the Fatou property along bounded almost surely convergent sequences; the same
  along convergence in probability; continuity along losses increasing to their limit; weak-star
  closedness of the acceptance cone; representation as the least upper bound of $E_Q[X]$ over
  probabilities $Q \ll P$; representation by a convex, $L^1$-closed family of densities. -/)]
  MathFinLib.tfae_hasFatouProperty

attribute [blueprint "def:risk-representing-densities"
  (title := "The stress densities a risk measure admits")
  (statement := /-- For a function $\rho$ of bounded losses, the densities $z \in L^1(P)$ with
  $z \ge 0$, $E[z] = 1$ and $E[zX] \le \rho(X)$ for every bounded loss $X$. -/)]
  MathFinLib.riskRepresentingDensities

attribute [blueprint "thm:expected-shortfall-densities"
  (title := "The stress densities of expected shortfall are those bounded by $1/(1-\\alpha)$")
  (statement := /-- For $\alpha \in (0,1)$ the stress densities admitted by expected shortfall
  at level $\alpha$ are exactly the probability densities with $z \le (1-\alpha)^{-1}$ almost
  surely. -/)]
  MathFinLib.riskRepresentingDensities_expectedShortfall

attribute [blueprint "thm:es-continuity-from-below"
  (title := "Expected shortfall is continuous along increasing losses")
  (uses := ["thm:delbaen-representation", "thm:expected-shortfall-densities"])
  (statement := /-- For bounded losses $X_n \uparrow Y$ almost surely and $\alpha \in (0,1)$,
  $\mathrm{ES}_\alpha(X_n) \to \mathrm{ES}_\alpha(Y)$. -/)]
  MathFinLib.tendsto_expectedShortfall_of_monotone

attribute [blueprint "thm:quantile-elicitability"
  (title := "Elicitability of the quantile")
  (statement := /-- For $\alpha \in (0,1)$ the pinball loss strictly elicits the
  $\alpha$-quantile on the laws with finite mean and a unique $\alpha$-quantile: there the
  quantile is the unique minimiser of the expected pinball loss. -/)]
  MathFinLib.strictlyElicits_pinballLoss

attribute [blueprint "thm:expected-shortfall-not-elicitable"
  (title := "Expected shortfall is not elicitable")
  (statement := /-- For every $\alpha \in (0,1)$, no scoring function elicits
  $\mathrm{ES}_\alpha$ on a class of laws containing $\delta_0$, the witness law
  `esLevelWitness` and their mixture `esLevelMixture` (Gneiting 2011). -/)]
  MathFinLib.not_isElicitable_expectedShortfall

attribute [blueprint "thm:fissler-ziegel"
  (title := "A strictly consistent score for value at risk and expected shortfall")
  (statement := /-- For $\alpha \in (0,1)$, in the profit sign convention, the pair of the lower
  $\alpha$-quantile and the lower-tail expected shortfall
  $\alpha^{-1}\int_0^\alpha q_\mu(u)\,du$ is elicitable on the laws with finite mean and a unique
  $\alpha$-quantile: the member $G_1 = 0$, $\mathcal G_2 = G_2 = \exp$ of the Fissler–Ziegel
  family strictly elicits it (Fissler and Ziegel 2016, Corollary 5.5). The lower-tail shortfall
  is $-\mathrm{ES}_{1-\alpha}$ of the negated position
  (`lowerExpectedShortfall_eq_neg_expectedShortfall`). Only this member of the family is proved
  strictly consistent, and the loss-convention pair is not treated. -/)]
  MathFinLib.isElicitable_quantile_lowerExpectedShortfall

attribute [blueprint "def:systemic-risk-set"
  (title := "Systemic risk as a set of capital vectors")
  (statement := /-- For a system of firms with random gains $Y$, a nondecreasing aggregation
  $\Lambda$ of the gains and a scalar risk measure $\rho$ of laws of gains, the systemic risk is the
  set of capital vectors that make the aggregated system acceptable,
  $R^\rho(Y) = \{k : \rho(\Lambda(Y + k)) \le 0\}$. -/)]
  MathFinLib.systemicRiskSet

attribute [blueprint "thm:systemic-var-es-level-sets"
  (title := "The sets of systemic value at risk and expected shortfall have no convex level sets")
  (statement := /-- For every $\alpha \in (0,1)$ and every system with two firms or more there are a
  nondecreasing aggregation and two laws of the gains with the same pair
  $(R^{\mathrm{VaR}_\alpha}, R^{\mathrm{ES}_\alpha})$ of closed sets, and no mixture of the two laws
  has that pair. So no scoring function elicits the pair on all probability laws. This proves a
  conjecture of Fissler, Hlavinová and Rudloff (MF-OP-105). The aggregation is a step function and
  the laws have atoms; continuous aggregations and laws with densities are not treated. -/)]
  MathFinLib.exists_systemicRiskSet_pair_mixture_ne

attribute [blueprint "thm:log-utility-acceptance"
  (title := "Acceptance sets from expected utility")
  (statement := /-- On a fair two-state coin at unit wealth, no coherent risk measure has the
  log-utility acceptance set: log utility accepts the Kelly bet $X = (1/2, -1/4)$ and rejects
  $3X$, so the acceptance set is not a cone. A two-state bet is acceptable under log utility
  iff its Kelly growth is nonnegative (`acceptableUnderUtility_log_iff_kellyGrowth`). -/)]
  MathFinLib.not_exists_isCoherentRiskMeasure_log_acceptance

attribute [blueprint "thm:entropic-risk-certainty-equivalent"
  (title := "Entropic risk is the certainty equivalent of exponential utility")
  (statement := /-- On a finite probability space with the weights $p_i = P\{i\}$, the position
  $-L$ is acceptable under the exponential utility $u(x) = -e^{-\gamma x}$ at wealth $0$ if and
  only if the entropic risk $\gamma^{-1}\log E[e^{\gamma L}]$ of the loss $L$ is at most $0$.
  The entropic risk measure is a convex risk measure on a finite probability space
  (`isConvexRiskMeasure_entropicRisk`) and is not coherent
  (`not_isCoherentRiskMeasure_entropicRisk`: positive homogeneity fails on a fair coin). -/)]
  MathFinLib.acceptableUnderUtility_exp_iff

attribute [blueprint "def:hedged-entropic-risk"
  (title := "Entropic risk after trading")
  (uses := ["thm:entropic-risk-certainty-equivalent"])
  (statement := /-- For a liability $H$, risk aversion $\gamma>0$, and a real subspace $G$ of
  gains, take the infimum of $\rho_\gamma(H-g)$ over those $g\in G$ for which
  $e^{\gamma(H-g)}$ is integrable. -/)]
  MathFinLib.hedgedEntropicRisk

attribute [blueprint "thm:entropic-gibbs-gap"
  (title := "Relative entropy gap in the Gibbs bound")
  (uses := ["thm:entropic-risk-certainty-equivalent"])
  (statement := /-- For $\gamma>0$, suppose $X$ has a finite $\gamma$-exponential moment under
  $P$ and is integrable under a probability $Q$ of finite relative entropy against $P$.
  The gap from $E_Q[X]-H(Q\mid P)/\gamma$ to entropic risk is
  $H(Q\mid P^{\gamma X})/\gamma$, where $P^{\gamma X}$ is the Esscher tilt. -/)]
  MathFinLib.entropicRisk_sub_dual_eq_klDiv_tilted

attribute [blueprint "thm:entropic-least-penalty"
  (title := "The least penalty of the entropic risk measure")
  (uses := ["thm:convex-risk-representation", "thm:entropic-gibbs-gap"])
  (statement := /-- For $\gamma>0$ and every probability measure $Q\ll P$, the supremum of
  $E_Q[X]-\gamma^{-1}\log E_P[e^{\gamma X}]$ over the bounded losses $X$ is $H(Q\mid P)/\gamma$, with
  the value $\infty$ on both sides if the relative entropy is infinite. This is the least penalty that
  represents the entropic risk measure on $L^\infty(\Omega,P)$. The proof uses the
  Donsker–Varadhan formula (`isLUB_klDiv_donskerVaradhan`). -/)]
  MathFinLib.leastPenalty_entropicRisk

attribute [blueprint "thm:finite-exponential-wealth"
  (title := "Unique optimal terminal wealth for exponential utility")
  (uses := ["def:expected-utility", "def:finite-gain-pricing",
    "thm:exponential-hedge-attained"])
  (statement := /-- In a finite market, assume that the physical law charges every state
  and a strictly positive probability prices every available gain at zero. At any
  initial capital and liability, expected exponential utility at positive risk aversion
  has a unique maximizing terminal wealth after settlement. -/)]
  MathFinLib.existsUnique_max_caraUtility_wealth_of_finite

attribute [blueprint "thm:discrete-exponential-hedge-duality"
  (title := "Exponential hedge duality at an attained discrete optimum")
  (uses := ["def:emm", "def:hedged-entropic-risk", "thm:entropic-gibbs-gap"])
  (statement := /-- Let an exponential hedge attain the least entropic residual risk
  over the bounded predictable gains of a finite-horizon discrete market. Assume the
  adapted discounted prices and the claim are integrable under the residual tilt and
  that each trading direction has an exponential moment on a neighborhood of zero under
  that tilt. The tilt is an equivalent martingale law attaining the maximum of
  $E_Q[H]-H(Q\mid P)/\gamma$ over the finite-entropy equivalent martingale laws
  integrating the claim. -/)]
  MathFinLib.exponentialHedge_duality_tradedGains_of_isMinOn

attribute [blueprint "thm:exponential-indifference-equation"
  (title := "Cash equalizing exponential utility with and without a liability")
  (uses := ["def:hedged-entropic-risk", "def:expected-utility"])
  (statement := /-- Given attained optimal entropic risks with and without a liability,
  the seller's incoming cash makes the two maximized expected exponential utilities
  equal exactly when it equals the difference of the two optimal risks. -/)]
  MathFinLib.eq_exponentialSellerPrice_iff

attribute [blueprint "thm:exponential-indifference-low-aversion"
  (title := "The common indifference price at vanishing risk aversion")
  (uses := ["thm:exponential-indifference-equation"])
  (statement := /-- In a finite market with full physical support and a strictly
  positive pricing probability, the exponential bid and ask converge as
  $\gamma\downarrow0$ to the value of every claim under the minimum-entropy
  pricing law. -/)]
  MathFinLib.exists_tendsto_exponentialIndifferencePrices_zero

attribute [blueprint "thm:exponential-indifference-superhedging-limit"
  (title := "The seller's high-risk-aversion limit is superhedging")
  (uses := ["thm:exponential-indifference-equation", "thm:superhedging-duality"])
  (statement := /-- In a finite market with full physical support and a strictly
  positive pricing probability, the exponential seller's indifference price tends,
  as risk aversion increases to infinity, to the least superhedging capital. -/)]
  MathFinLib.tendsto_exponentialSellerPrice_atTop

attribute [blueprint "thm:risk-measure-families"
  (title := "Entropic, distortion and expectile risk measures")
  (uses := ["def:coherent-risk-measure", "thm:entropic-risk-certainty-equivalent"])
  (statement := /-- On a finite probability space the Wang distortion risk measure
  $\rho_\lambda(X) = \int X\, d(g_\lambda \circ P)$, the Choquet integral of the capacity
  $g_\lambda\circ P$ for $g_\lambda(u) = \Phi(\Phi^{-1}(u) + \lambda)$, is a coherent risk
  measure for $\lambda \ge 0$: the transform is increasing and concave, so the capacity is
  submodular and the Choquet integral is subadditive (`isCoherentRiskMeasure_distortionRisk` for
  every concave distortion). The Choquet integral is treated on a finite space only, so the
  Gaussian value $m + \lambda\sigma$ of the Wang measure is not proved. Proved beside it, in
  their own declarations and not through this node: the expectile at level $\tau \ge 1/2$ is
  coherent (`isCoherentRiskMeasure_expectile`); the entropic risk measure is convex
  (`thm:entropic-risk-certainty-equivalent`). -/)]
  MathFinLib.isCoherentRiskMeasure_distortionRisk_wangTransform

-- ===== risk/law-invariant: Value at risk and expected shortfall =====

attribute [blueprint "thm:expected-utility-risk-aversion"
  (title := "Arrow–Pratt risk aversion gives the Gaussian CARA risk premium")
  (uses := ["def:expected-utility", "thm:entropic-risk-certainty-equivalent"])
  (statement := /-- For CARA utility $u(x)=-e^{-ax}$ with $a>0$ and Gaussian
  wealth $X$, the risk premium $E[X]-\mathrm{CE}_u(X)$ is exactly
  $A_u(E[X])\operatorname{Var}(X)/2$, where $A_u=-u''/u'$ is absolute
  Arrow–Pratt risk aversion. Here $A_u=a$ and the certainty equivalent of
  $N(m,v)$ is $m-av/2$. -/)]
  MathFinLib.sub_certaintyEquivalent_caraUtility_eq_riskAversion_mul_variance

attribute [blueprint "def:law-invariant"
  (title := "Law-invariant risk functional")
  (statement := /-- A functional $\rho$ of losses on $(\Omega, P)$ such that measurable losses
  with the same law have the same risk. Value-at-risk, expected shortfall, the spectral risk
  measures, expectiles and the entropic risk measure are law invariant. -/)]
  MathFinLib.IsLawInvariant

attribute [blueprint "thm:law-invariant-gaussian-portfolio"
  (title := "Gaussian losses: a law-invariant, cash-additive, homogeneous risk measure is mean plus deviation")
  (uses := ["def:law-invariant"])
  (statement := /-- Let $\rho$ be law invariant, cash additive and positively homogeneous, with
  value $\kappa$ on standard normal losses. For a jointly Gaussian vector $X$, singular covariance
  included, $\rho(w\cdot X) = w\cdot E X + \kappa\sqrt{w^\top\Sigma w}$. Value-at-risk and expected
  shortfall are instances; for $\kappa>0$ minimising $\rho$ at a fixed mean is minimising
  variance. -/)]
  MathFinLib.IsLawInvariant.portfolio_gaussian

attribute [blueprint "thm:mean-deviation-kkt-optimality"
  (title := "A mean–variance KKT point minimizes the matching mean plus deviation risk")
  (statement := /-- For square-integrable losses with covariance $\Sigma$, let
  $F(v) = v\cdot E X + \kappa\sqrt{v^\top\Sigma v}$ and let $w$ satisfy the KKT conditions of
  the mean–variance problem with penalty $t/2 \ge 0$ under linear constraints. If
  $\kappa = t\sqrt{w^\top\Sigma w}$, then $F(w) \le F(v)$ for every feasible $v$. Value-at-risk
  and expected shortfall of Gaussian portfolios are instances. -/)]
  MathFinLib.le_of_kkt_of_meanStdDev

attribute [blueprint "thm:law-invariant-hedge-ratio"
  (title := "One hedge ratio for every law-invariant risk measure")
  (statement := /-- For a jointly Gaussian exposure $Y$ and a mean-zero hedging instrument $Z$ of
  nonzero variance, $h = \mathrm{Cov}(Y,Z)/\mathrm{Var}(Z)$ minimizes $\rho(Y - hZ)$ for every
  law-invariant, cash-additive, positively homogeneous $\rho$ that is nonnegative on standard
  normal losses. -/)]
  MathFinLib.IsLawInvariant.isMinOn_hedged_beta

attribute [blueprint "thm:comonotone-worst-case"
  (title := "The comonotone coupling is the worst case for expected shortfall")
  (uses := ["def:copula", "def:expected-shortfall", "thm:expected-shortfall-coherent"])
  (statement := /-- For integrable margins $\mu,\nu$ and $\alpha\in(0,1)$, the largest
  $\mathrm{ES}_\alpha(X+Y)$ over all couplings is $\mathrm{ES}_\alpha(\mu)+\mathrm{ES}_\alpha(\nu)$,
  attained by the comonotonicity copula pushed through the two quantile functions. -/)]
  MathFinLib.isGreatest_expectedShortfall_add

attribute [blueprint "def:value-at-risk"
  (title := "Value-at-risk")
  (statement := /-- $\mathrm{VaR}_\alpha(X) = \inf\{x \mid \alpha \le P(X \le x)\}$, the
  $\alpha$-quantile of the law of the loss $X$. -/)]
  MathFinLib.valueAtRisk

attribute [blueprint "def:lambda-value-at-risk"
  (title := "Lambda value at risk for a capacity")
  (statement := /-- For a set function $w$ (a capacity) and $\Lambda : \mathbb{R} \to [0,1]$,
  $\Lambda\mathrm{VaR}^w(X) = \inf\{x \mid w(X > x) \le \Lambda(x)\}$, an infimum in the extended
  reals. -/)]
  MathFinLib.lambdaValueAtRisk

attribute [blueprint "thm:lambda-var-constant-level"
  (title := "Lambda value at risk with a constant level is value at risk")
  (statement := /-- For a probability $P$ and $\alpha \in (0,1)$,
  $\Lambda\mathrm{VaR}^P(X) = \mathrm{VaR}_\alpha(X)$ when $\Lambda = 1 - \alpha$. -/)]
  MathFinLib.lambdaValueAtRisk_const

attribute [blueprint "thm:lambda-var-inf-convolution"
  (title := "Sharing a loss between two Lambda values at risk need not give a third")
  (statement := /-- The inf-convolution of $\rho_1$ and $\rho_2$ at $X$ is
  $\inf\{\rho_1(X_1) + \rho_2(X_2) \mid X_1 + X_2 = X\}$. There are two probabilities with bounded
  densities and two functions $\Lambda_i$ with values in $[1/20, 1/5]$ such that the inf-convolution
  of the two Lambda values at risk is $\Lambda\mathrm{VaR}^w$ for no set function $w$ and no $\Lambda$.
  This answers a question of Liu and Schied (MF-OP-101): they prove that it is one when both
  $\Lambda_i$ are increasing, or both decreasing. -/)]
  MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne

attribute [blueprint "def:expected-shortfall"
  (title := "Expected shortfall")
  (statement := /-- $\mathrm{ES}_\alpha(X) = (1-\alpha)^{-1}\int_\alpha^1
  \mathrm{VaR}_u(X)\,du$, the average value-at-risk over the levels above $\alpha$. -/)]
  MathFinLib.expectedShortfall

attribute [blueprint "thm:rockafellar-uryasev"
  (title := "Rockafellar–Uryasev formula")
  (statement := /-- For an integrable loss $X$ and $\alpha \in (0,1)$, $\mathrm{ES}_\alpha(X)$
  is the least value of $c \mapsto c + (1-\alpha)^{-1}E[(X-c)^+]$. No continuity of the law is
  assumed. The same minimisation holds for a compound-Poisson loss $L = \sum_{i<N}X_i$ with $N
  \sim \mathrm{Poisson}(\lambda)$ independent of identically distributed integrable claims
  (`isLeast_rockafellarUryasev_compoundPoisson`). -/)]
  MathFinLib.isLeast_rockafellarUryasev

attribute [blueprint "def:convex-order"
  (title := "Convex order")
  (statement := /-- $\mu \le_{cx} \nu$ when $\int \varphi\,d\mu \le \int \varphi\,d\nu$ for every
  convex $\varphi$ integrable under both laws, on any real vector space. Ordered laws with a first
  moment have equal means. On the line, for laws of the same mass with a first moment, the order says
  that the means agree and the call prices are ordered at every strike
  (`convexOrder_iff_callTransform_le`). When the call or put at $t$ is integrable under both laws,
  $\mu$ lives in every half-line bounded by $t$ that $\nu$ lives in
  (`ConvexOrder.ae_le_of_ae_le`). -/)]
  MathFinLib.ConvexOrder

attribute [blueprint "thm:es-convex-order"
  (title := "Expected shortfall respects convex order")
  (statement := /-- If the law of $X$ is below the law of $Y$ in convex order, then
  $\mathrm{ES}_\alpha(X) \le \mathrm{ES}_\alpha(Y)$ for every $\alpha \in (0,1)$: the
  Rockafellar–Uryasev objective of $X$ at $c = \mathrm{VaR}_\alpha(Y)$ is below that of $Y$. -/)]
  MathFinLib.expectedShortfall_le_of_convexOrder

attribute [blueprint "def:complete-mixability"
  (title := "Complete mixability")
  (statement := /-- A law $\mu$ is $n$-completely mixable when some coupling of $n$ copies of
  $\mu$ has an almost surely constant sum. Measure-preserving maps whose values add up to a
  constant give such a coupling, and mixes concatenate. The uniform law on a simplex with $n$
  vertices is $n$-completely mixable through the cyclic shifts of its vertices, and the uniform
  law on a centrally symmetric set is $2k$-completely mixable for every $k \ge 1$. -/)]
  MathFinLib.CompletelyMixable

attribute [blueprint "thm:complete-mix-convex-order-minimum"
  (title := "A complete mix is the convex-order minimum of the sum")
  (statement := /-- If an integrable law $\mu$ on $\mathbb R$ is $n$-completely mixable, the
  complete mix's sum is below, in convex order, the sum under every coupling of $n$ copies of
  $\mu$ (`convexOrder_sum_of_completelyMixable`): the constant is the common mean, and Jensen's
  inequality (`ConvexOrder.dirac_integral_le`) compares it with any law of that mean. -/)]
  MathFinLib.CompletelyMixable.exists_convexOrder_min

attribute [blueprint "thm:bounded-law-complete-mixability"
  (title := "Complete mixability of bounded absolutely continuous laws")
  (statement := /-- If $F$ is an absolutely continuous probability law carried by a bounded
  interval, then $F$ is $n$-completely mixable for all large $n$ (Wang 2015, Open Problem 7). The
  convolution $F * F$ contains a uniform piece (`exists_uniform_le_conv_self`); many copies of a
  law with a uniform piece, with one extra law, are jointly mixable (`jointlyMixable_of_uniform_piece`,
  a quantile grid, a rotation and half-interval pairs); and splitting $F$ into pairs gives odd
  $n$, whose sums give even $n$. -/)]
  MathFinLib.eventually_completelyMixable_of_absolutelyContinuous

attribute [blueprint "thm:expected-shortfall-coherent"
  (title := "Expected shortfall is a law-invariant coherent risk measure")
  (statement := /-- For $\alpha \in (0,1)$, expected shortfall is a coherent risk measure on
  the integrable losses (`expectedShortfall_isCoherentRiskMeasure`) and is law invariant. Kusuoka's
  theorem, the converse, is not proved. -/)]
  MathFinLib.expectedShortfall_isCoherentRiskMeasure_and_isLawInvariant

attribute [blueprint "thm:expectile-mean-shortfall"
  (title := "Upper expectiles lie between the mean and expected shortfall")
  (statement := /-- For every integrable loss $Y$ and $1/2 \le \alpha < 1$,
  $E[Y]\le e_\alpha(Y)\le \mathrm{ES}_\alpha(Y)$. The lower bound follows from
  monotonicity in the level. The stronger upper bound of Tadese and Drapeau,
  $\alpha(e_\alpha(Y)-E[Y])\le (2\alpha-1)(\mathrm{ES}_\alpha(Y)-E[Y])$,
  compares the expected call payoff at the expectile with that at the quantile.
  Raising the strike lowers the payoff, and lowering it increases the payoff by
  at most the change in strike. -/)]
  MathFinLib.integral_le_expectile_le_expectedShortfall

attribute [blueprint "thm:spectral-step-coherence"
  (title := "Coherence of finite mixtures of expected-shortfall spectra")
  (statement := /-- For $w_k\ge0$ with $\sum_k w_k=1$ and $0<\alpha_k<1$, the
  spectral risk measure with spectrum
  $\sum_k w_k(1-\alpha_k)^{-1}\mathbf 1_{(\alpha_k,1)}$ is coherent on integrable
  losses. Its quantile integral is a finite mixture of expected shortfalls. -/)]
  MathFinLib.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum

attribute [blueprint "thm:expected-shortfall-dual"
  (title := "Dual representation of expected shortfall")
  (statement := /-- For an integrable loss $X$ and $\alpha \in (0,1)$, $\mathrm{ES}_\alpha(X)$
  is the greatest value of $E[DX]$ over densities $0 \le D \le (1-\alpha)^{-1}$ with $E[D]=1$.
  On a finite probability space the representing set of $\mathrm{ES}_\alpha$ in the
  Artzner–Delbaen–Eber–Heath representation is exactly the probability vectors $q$ with $q_i
  \le (1-\alpha)^{-1}P\{i\}$ (`representingSet_expectedShortfall`). -/)]
  MathFinLib.isGreatest_integral_mul_expectedShortfall

attribute [blueprint "thm:hedged-position-risk"
  (title := "Risk of a hedged position")
  (statement := /-- In the binomial tree under no arbitrage, a seller of a European contract
  who receives its value and follows the hedge loses $\mathrm{pathPV} - (\mathrm{value} +
  \mathrm{gains}) = 0$ on every path; so under every law $P$ of the coin flips, physical or
  not, the hedged position has zero value-at-risk and zero expected shortfall at every level
  $\alpha \in (0,1)$. -/)]
  MathFinLib.Contracts.Binomial.valueAtRisk_hedged_eq_zero

attribute [blueprint "thm:discrete-hedge-expected-shortfall"
  (title := "Expected shortfall of a discretely rebalanced delta hedge")
  (statement := /-- Take $S_0,K,\sigma,T>0$. Under the risk-neutral Black--Scholes law, a seller
  who receives the call's value and rebalances the delta hedge at $n$ equally spaced dates has a
  discounted terminal loss whose expected shortfall at every level $\alpha\in(0,1)$ is at most
  $\sqrt{\sigma^2S_0^2e^{\sigma^2T}T}\,\sqrt{\alpha/(1-\alpha)}/\sqrt n$. -/)]
  MathFinLib.Contracts.BlackScholes.expectedShortfall_callGridLoss_le

attribute [blueprint "def:gaussian-value-at-risk"
  (title := "Gaussian value at risk")
  (statement := /-- The formula $\mu + \sigma z$. At the quantile $z = \Phi^{-1}(\alpha)$ of a
  level $\alpha \in (0,1)$ it is the value at risk of a loss $L \sim N(\mu, \sigma^2)$
  (`valueAtRisk_of_hasLaw_gaussianReal`). -/)]
  MathFinLib.gaussianVaR

attribute [blueprint "def:gaussian-expected-shortfall"
  (title := "Gaussian expected shortfall")
  (statement := /-- The formula $\mu + \sigma\,\varphi(z)/(1 - \alpha)$, $\varphi$ the standard
  normal density. At a level $\alpha \in (0,1)$ and its quantile $z = \Phi^{-1}(\alpha)$ it is
  the expected shortfall of a loss $L \sim N(\mu, \sigma^2)$ with $\sigma > 0$
  (`expectedShortfall_of_hasLaw_gaussianReal`); at $\alpha = 1$ it divides by zero. -/)]
  MathFinLib.gaussianCVaR

attribute [blueprint "thm:gaussian-expected-shortfall"
  (title := "Expected shortfall of a Gaussian loss")
  (statement := /-- For a loss $X \sim N(m, v)$ with $v \ne 0$ and a level $\alpha \in (0,1)$,
  the expected shortfall is $\mathrm{ES}_\alpha(X) = m + \sqrt v\,\varphi(\Phi^{-1}(\alpha))
  /(1 - \alpha)$. -/)]
  MathFinLib.expectedShortfall_of_hasLaw_gaussianReal

attribute [blueprint "thm:student-t-expected-shortfall"
  (title := "Expected shortfall of a Student-t loss")
  (statement := /-- For $T$ of Student-t law with $\nu > 1$, $\sigma \ge 0$, $\alpha \in (0,1)$ and
  $q$ the $\alpha$-quantile of that law, $ES_\alpha(\mu + \sigma T) = \mu +
  \sigma\,\frac{g_\nu(q)}{1-\alpha}\,\frac{\nu+q^2}{\nu-1}$, where $g_\nu$ is the density. -/)]
  MathFinLib.expectedShortfall_of_hasLaw_studentT

-- ===== risk/aggregation: Aggregation =====

attribute [blueprint "thm:gaussian-portfolio-var"
  (title := "Value-at-risk of a Gaussian portfolio")
  (statement := /-- For a Gaussian vector $X$ and $\alpha \in (0,1)$,
  $\mathrm{VaR}_\alpha(\sum_i w_i X_i) = \sum_i w_i E X_i + \sqrt{w^\top \Sigma
  w}\,\Phi^{-1}(\alpha)$ with $\Sigma$ the covariance matrix of $X$. -/)]
  MathFinLib.valueAtRisk_portfolio_gaussian

attribute [blueprint "thm:expected-shortfall-mean-equality"
  (title := "Expected shortfall equals the mean only for a constant loss")
  (statement := /-- If $L$ is integrable and $0<\alpha<1$, then
  $E[L]\le\mathrm{ES}_\alpha(L)$, with equality exactly when $L=E[L]$ almost surely.
  The constant density gives the lower bound. At the quantile, the pointwise
  Rockafellar–Uryasev bound is strict away from that quantile. -/)]
  MathFinLib.expectedShortfall_eq_integral_iff

attribute [blueprint "thm:expected-shortfall-perfect-hedge"
  (title := "A perfect hedge uniquely minimizes expected shortfall")
  (statement := /-- Let two square-integrable losses have equal means, positive standard
  deviations $\sigma_1,\sigma_2$ and correlation $-1$. For $0<\alpha<1$, the expected
  shortfall of $wY+(1-w)Z$ is minimal over $w\in\mathbb R$ exactly at the
  minimum-variance weight $\sigma_2/(\sigma_1+\sigma_2)$. The portfolio loss is then
  constant almost surely. No Gaussian assumption is needed. -/)]
  MathFinLib.isMinOn_expectedShortfall_iff_of_perfect_anticorr

attribute [blueprint "thm:var-not-subadditive"
  (title := "Value-at-risk is not subadditive")
  (statement := /-- For $d$ independent Bernoulli($p$) losses $Y_i$ and $\alpha \in (0,1)$,
  $\sum_i \mathrm{VaR}_\alpha(Y_i) < \mathrm{VaR}_\alpha(\sum_i Y_i)$ if and only if $(1-p)^d
  < \alpha \le 1-p$. For independent Pareto losses with $F(x) = 1 - x^{-1/2}$ the inequality
  $\mathrm{VaR}_\alpha(L_1) + \mathrm{VaR}_\alpha(L_2) < \mathrm{VaR}_\alpha(L_1 + L_2)$ holds
  at every level (`valueAtRisk_add_gt_of_paretoHalf`). -/)]
  MathFinLib.valueAtRisk_sum_bernoulli_superadditive_iff

attribute [blueprint "thm:gaussian-var-subadditive"
  (title := "When Gaussian value at risk is subadditive")
  (statement := /-- For a jointly Gaussian pair of losses with $\mathrm{Cov}(X_1,X_2) <
  \sigma_1\sigma_2$ and $\alpha \in (0,1)$, $\mathrm{VaR}_\alpha(X_1+X_2) \le
  \mathrm{VaR}_\alpha(X_1) + \mathrm{VaR}_\alpha(X_2)$ holds if and only if $\alpha \ge 1/2$. -/)]
  MathFinLib.valueAtRisk_add_le_iff_of_hasGaussianLaw

attribute [blueprint "thm:var-dual-bound"
  (title := "The dual bound for value at risk under dependence uncertainty")
  (statement := /-- Given losses with known marginal laws and nonnegative integrable functions $f_i$
  with $\sum_i f_i(x_i) \ge 1$ whenever $\sum_i x_i > s$ and $\sum_i \int f_i\,d\mu_i \le 1-\alpha$,
  the value at risk of the sum is at most $s$ under every dependence. This is the weak half of
  Rüschendorf's duality; that the best such bound is the worst-case value at risk is not proved.
  -/)]
  MathFinLib.valueAtRisk_sum_le_of_dual

attribute [blueprint "thm:worst-case-var-complete-mixability"
  (title := "The worst-case value at risk of a sum with completely mixable tails")
  (uses := ["def:complete-mixability", "def:expected-shortfall"])
  (statement := /-- Let $\mu$ be an integrable law whose tail above the level $\alpha$ is
  $n$-completely mixable. Over all joint laws of $n$ losses with law $\mu$, the largest $x$ with
  $x\le\mathrm{VaR}_\beta(X_1+\dots+X_n)$ at every $\beta\in(\alpha,1)$ is
  $n\,\mathrm{ES}_\alpha(\mu)$, and some joint law attains it. -/)]
  MathFinLib.isGreatest_valueAtRisk_sum

attribute [blueprint "thm:euler-allocation"
  (title := "Euler allocation of Gaussian value at risk")
  (statement := /-- For a Gaussian vector $X$, weights $w$ with positive portfolio variance
  and $\alpha \in (0,1)$, the component VaRs $\mathrm{CVaR}_i = w_i\cdot$marginal VaR$_i$ at
  the multiplier $\Phi^{-1}(\alpha)$ sum to the portfolio VaR in excess of its mean: $\sum_i
  \mathrm{CVaR}_i = \mathrm{VaR}_\alpha(\sum_i w_iX_i) - \sum_i w_iEX_i$. Gaussian losses
  only. -/)]
  MathFinLib.sum_componentVaR_eq_valueAtRisk_sub

attribute [blueprint "thm:gaussian-portfolio-var-gradient"
  (title := "The gradient of Gaussian portfolio value at risk")
  (statement := /-- For jointly Gaussian losses $X_i$, a portfolio $w$ of positive variance
  and $\alpha\in(0,1)$, portfolio VaR is Fréchet differentiable in its weights. The $i$th
  component of its gradient is $E[X_i]+\Phi^{-1}(\alpha)(\Sigma w)_i/\sqrt{w^\top\Sigma w}$. -/)]
  MathFinLib.hasFDerivAt_valueAtRisk_portfolio_gaussian

attribute [blueprint "thm:variance-var-risk-parity"
  (title := "Variance risk parity and centered component value at risk")
  (statement := /-- At positive portfolio variance and a nonzero quantile multiplier, the
  centered component VaRs are equal if and only if the variance contributions $w_i(\Sigma w)_i$
  are equal. -/)]
  MathFinLib.isRiskParity_iff_componentVaR_eq

attribute [blueprint "def:signed-graph-balance"
  (title := "Balanced signed graph")
  (statement := /-- A signed graph is a graph whose edges carry a sign $\pm1$. It is balanced if the
  product of the signs along every cycle is positive, and antibalanced if it is balanced after all
  signs are reversed. -/)]
  MathFinLib.SignedGraph.IsBalanced

attribute [blueprint "thm:single-index-network-balanced"
  (title := "The correlation network of a one-factor market is balanced")
  (statement := /-- Let $R_i = \beta_i R_M + \epsilon_i$ with square-integrable returns and shocks
  uncorrelated with the market return and with one another. Join two assets when the covariance of
  their returns is not zero, with its sign. The signed graph is balanced: the sign of an edge is
  that of $\beta_i\beta_j$. -/)]
  MathFinLib.SignedGraph.isBalanced_correlationSigns_singleIndex

attribute [blueprint "thm:signed-graph-conditioning-balance"
  (title := "Equal conditioning of a signed network does not force balance")
  (statement := /-- For a matrix $A$ of signs let $R(A) = \operatorname{tr} e^{A}
  \operatorname{tr} e^{-A} / (\operatorname{tr} e^{|A|} \operatorname{tr} e^{-|A|})$. There are nine
  square-integrable returns whose correlation network is connected and has $R(A) = 1$, and which is
  neither balanced nor antibalanced: the product of a positive and a negative triangle. This refutes
  a conjecture of Bartesaghi, Diaz-Diaz, Grassi and Uberti (MF-OP-119). For complete graphs, where
  every pair of returns is correlated, the question is not settled here. -/)]
  MathFinLib.SignedGraph.exists_returns_conditioningRatio_eq_one_not_isBalanced

-- ===== risk/credit: Credit portfolio risk =====

attribute [blueprint "thm:tranche-leg-price"
  (title := "A CDO tranche leg is a contract")
  (statement := /-- The tranche leg, the tranche loss $((L-a)^+ - (L-d)^+)/(d-a)$ paid at $T$ as a
  contract on the portfolio loss fraction $L$, is worth on a deterministic discount curve $D$
  the discounted expected tranche loss $D_T\,\mathbb E_Q[\mathrm{tranchePayoff}(L_T)]$. The law
  of the loss fraction is not part of the statement. -/)]
  MathFinLib.Contracts.value_trancheLeg

attribute [blueprint "thm:large-pool-loss"
  (title := "Large homogeneous pool loss law")
  (statement := /-- In the one-factor Gaussian model with a standard normal factor $F$ and $0 < \rho <
  1$, the loss of the large homogeneous pool, the limit $p(F)$ of the loss fraction
  (`tendsto_oneFactorLossFraction_ae`), has the Vasicek distribution function $P(p(F) \le x) =
  \Phi\bigl((\sqrt{1-\rho}\,\Phi^{-1}(x) - \Phi^{-1}(\pi))/\sqrt\rho\bigr)$ for $x \in (0,1)$. The
  expected loss of a tranche $[a,d]$ is the integral of the tranche payoff against that law,
  $(N_2(\Phi^{-1}\pi,\Phi^{-1}d;\sqrt{1-\rho}) - N_2(\Phi^{-1}\pi,\Phi^{-1}a;\sqrt{1-\rho}))/(d-a)$
  (`integral_tranchePayoff_oneFactorPD`), and the finite-pool tranche loss converges to it
  (`tendsto_integral_tranchePayoff_oneFactorLossFraction`); `value_trancheLeg_oneFactorPD` prices
  the leg. Zero recovery here; convergence of the loss fraction is almost sure, not stated as
  weak convergence of the laws. -/)]
  MathFinLib.measureReal_oneFactorPD_le

attribute [blueprint "thm:bernoulli-mixture"
  (title := "Joint default in a Bernoulli mixture")
  (statement := /-- Obligor $i$ defaults when $U_i\le Q_i$, where the $U_i$ are independent uniforms on
  $(0,1)$ and independent of the mixing variables $Q_i\in[0,1]$. A group $s$ of obligors defaults
  jointly with probability $E\bigl[\prod_{i\in s}Q_i\bigr]$. With one mixing variable $Q$ this is the
  moment $E[Q^{|s|}]$ (`measureReal_iInter_default_eq_integral_pow`). -/)]
  MathFinLib.measureReal_iInter_default_eq_integral_prod

attribute [blueprint "thm:one-factor-copula-default"
  (title := "One-factor Gaussian copula default")
  (statement := /-- In the one-factor Gaussian model, a name defaults when its latent variable
  $\sqrt\rho F + \sqrt{1-\rho}\,\varepsilon_i$ falls below a threshold $c_i$, and its default
  probability given the factor is $p(F) = \Phi((c_i - \sqrt\rho F)/\sqrt{1-\rho})$. The vector
  $(F, \varepsilon_1, \dots, \varepsilon_n)$ of independent standard normals has the law
  `stdNormalFactors` of the Gaussian factor copula (`hasLaw_factors_stdNormalFactors`), and the
  probability that all names default is $\int \prod_i \Phi((c_i - \sqrt\rho x)/\sqrt{1-\rho})\,
  d\mathcal N(0,1)(x)$ for any thresholds (`oneFactor_measureReal_iInter_default_of_thresholds`).
  Zero-recovery limits extend to a common recovery by rescaling the tranche
  (`tendsto_integral_tranchePayoff_oneFactorLossFraction_recovery`), and two obligors' joint
  rating migration is the bivariate normal mass of the product of their buckets, with the two
  migration rows as marginals (`sum_jointMigration_right`). Weak convergence of the loss laws and
  the Heaviside limit at $\rho \to 1$ are not stated. -/)]
  MathFinLib.oneFactor_measureReal_iInter_default_of_thresholds

attribute [blueprint "thm:aave-liquidation-kmv"
  (title := "Liquidation of a lending position is Merton default")
  (statement := /-- With lognormal collateral, liquidation threshold $LT > 0$ and debt $B + F
  > 0$, the probability that the single-collateral (v1) health factor is below $1$ at the
  horizon is the Merton–KMV default probability with barrier $(B+F)/LT$. -/)]
  MathFinLib.prob_healthFactorV1_lt_one_eq_kmvPD

attribute [blueprint "thm:aave-health-factor-bound"
  (title := "Aave multi-asset health factor: a liquidation bound")
  (statement := /-- For collateral values with lognormal marginals (no joint law), positive
  liquidation thresholds $LT_i$ and total debt $D > 0$, the probability at the horizon that the
  multi-asset health factor $\sum_i C_i LT_i / D$ is below $1$ is at most the Merton--KMV default
  probability of any single asset $i$ with barrier $D/LT_i$, and at least $1 - \mathbb
  E[\sum_i LT_i C_i]/D$ (Markov). The ratio of a sum of lognormals has no closed form, so these
  are bounds. A check at $T$ only. -/)]
  MathFinLib.prob_healthFactorV2_lt_one_le_kmvPD

attribute [blueprint "thm:kyle-permanent-impact-no-manipulation"
  (title := "Kyle's equilibrium slope, as a constant propagator, admits no price manipulation")
  (statement := /-- In the one-period Gaussian Kyle model there is an equilibrium whose pricing
  rule is $p(y) = m + \lambda y$ with $\lambda > 0$, and the constant propagator kernel
  $G \equiv \lambda$ admits no price manipulation: a constant kernel has cost
  $\tfrac{\lambda}{2}(\sum_i x_i)^2$, nonnegative iff $\lambda \ge 0$. It joins
  `thm:kyle-equilibrium` to `thm:propagator-no-arbitrage`. Reading Kyle's one-period slope as a
  permanent propagator is an interpretation, not a theorem. With several auctions
  (`thm:kyle-sequential`) the slope depends on the auction, and this theorem does not treat that
  case. -/)]
  MathFinLib.kyleEquilibrium_noPriceManipulation

attribute [blueprint "thm:black-cox-default"
  (title := "Black–Cox first-passage default")
  (uses := ["thm:running-minimum-drift", "def:standard-normal-cdf"])
  (statement := /-- For a firm value $V_s = V_0 \exp((m - \sigma^2/2)s + \sigma B_s)$ and a barrier
  $K e^{\gamma s}$ with $K < V_0$, the probability that $V$ reaches the barrier by time $T > 0$ is
  the Merton default probability $\Phi(-d_2)$ plus the reflection term
  $(K/V_0)^{2\mu}\,\Phi(d_2')$, with $r = m - \gamma$, $\mu = (r - \sigma^2/2)/\sigma^2$ and $d_2'$
  the $d_2$ of the reflected image $(K, V_0)$. -/)]
  MathFinLib.prob_exists_pathAssets_le_eq_blackCoxPD

attribute [blueprint "thm:liquidation-first-passage"
  (title := "Liquidation before maturity as first passage")
  (uses := ["thm:black-cox-default", "thm:aave-liquidation-kmv"])
  (statement := /-- With lognormal collateral driven by a Brownian motion, liquidation threshold
  $LT > 0$, debt $B + F > 0$ and a position that starts healthy, the probability that the
  single-collateral (v1) health factor is below $1$ at some time before $T$ is the Black–Cox
  first-passage default probability with barrier $(B + F)/LT$. -/)]
  MathFinLib.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD

attribute [blueprint "thm:large-portfolio-limit"
  (title := "Vasicek's large-portfolio limit")
  (statement := /-- In the one-factor model with pairwise independent standard normal
  idiosyncratic terms and $\rho < 1$, the loss fraction converges almost surely to the
  conditional default probability $p(F)$, for any systematic factor $F$. The joint default
  probability is the Gaussian factor copula's value: with $\pi \in (0,1)$ and $0 \le \rho <
  1$, the probability that every name defaults is $C(\pi, \dots, \pi)$
  (`oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula`). -/)]
  MathFinLib.tendsto_oneFactorLossFraction_ae

attribute [blueprint "thm:irb-value-at-risk"
  (title := "The large-portfolio value at risk (Vasicek–Gordy)")
  (statement := /-- In the one-factor Gaussian model with common default probability and asset
  correlation $\rho < 1$, idiosyncratic factors pairwise independent, the value at risk at level
  $\alpha \in (0,1)$ of the default fraction of $m$ names tends, as $m \to \infty$, to the
  asymptotic single-risk-factor quantile (`asrfQuantile`), the quantile inside the Basel IRB
  formula; it is also the value at risk of the conditional default probability
  (`valueAtRisk_oneFactorPD`). Homogeneous portfolio, unit loss given default. -/)]
  MathFinLib.tendsto_valueAtRisk_oneFactorLossFraction

attribute [blueprint "def:rating-buckets"
  (title := "Rating bucket of a latent return")
  (statement := /-- The interval $(z_j, z_{j+1}]$ of latent returns that send an obligor to the
  rating $j$, for a sequence of thresholds $z$ in $[-\infty, +\infty]$. -/)]
  MathFinLib.ratingBucket

attribute [blueprint "thm:creditmetrics-joint-default"
  (title := "Joint default in the threshold model")
  (statement := /-- Two obligors migrate between ratings by thresholds calibrated to a transition
  matrix, and their latent returns are standard bivariate normal with correlation $r$. If their
  default probabilities $p, q$ lie in $(0,1)$, both default with probability $N_2(\Phi^{-1}(p),
  \Phi^{-1}(q); r)$, the bivariate normal distribution function. -/)]
  MathFinLib.measureReal_default_prod_gaussianThresholds

-- ===== risk/exposure: Exposure =====

attribute [blueprint "def:saccr-effective-notional"
  (title := "SA-CCR effective notional of an interest-rate hedging set")
  (statement := /-- $\sqrt{D_1^2 + D_2^2 + D_3^2 + 1.4 D_1D_2 + 1.4 D_2D_3 + 0.6 D_1D_3}$ for the
  signed notionals $D_i$ of the three maturity buckets (Basel Framework, CRE52.57). -/)]
  MathFinLib.effNotionalIR

attribute [blueprint "thm:saccr-effective-notional-variance"
  (title := "The effective notional is a standard deviation")
  (statement := /-- If three square-integrable risk factors $Z_i$ have variance one and the
  supervisory correlations ($0.7$ between adjacent buckets, $0.3$ between the first and the third),
  the effective notional is the standard deviation of $\sum_i D_i Z_i$. -/)]
  MathFinLib.effNotionalIR_eq_sqrt_variance

-- ===== risk/insurance: Collective risk =====

attribute [blueprint "thm:cramer-lundberg-claims"
  (title := "Cramér–Lundberg claims")
  (statement := /-- For a Poisson($\lambda t$) claim count $N$ independent of i.i.d. claim sizes
  $X_i$ whose moment generating function is finite near $0$, the aggregate claims
  $S = \sum_{i<N} X_i$ at the fixed date $t$ have mean $\mathbb E[S] = \lambda t\,\mathbb E[X_0]$;
  the companion `variance_compoundSum_of_poissonCount` gives
  $\mathrm{Var}[S] = \lambda t\,\mathbb E[X_0^2]$. -/)]
  MathFinLib.integral_compoundSum_of_poissonCount

attribute [blueprint "thm:jump-diffusion-law"
  (title := "Compound-Poisson and jump-diffusion law")
  (statement := /-- The compound-Poisson law $\mathrm{CP}(\Lambda,\nu)$ is the law of
  $\sum_{i<N}J_i$ for $N\sim\mathrm{Poisson}(\Lambda)$ independent of i.i.d. $J_i\sim\nu$; its
  characteristic function is $\exp(\Lambda(\hat\nu - 1))$, so
  $\mathrm{CP}(\Lambda_1,\nu) * \mathrm{CP}(\Lambda_2,\nu) = \mathrm{CP}(\Lambda_1 + \Lambda_2,\nu)$.
  The jump-diffusion increment law over a time $\tau$ is the convolution
  $N(b\tau,\sigma^2\tau) * \mathrm{CP}(\Lambda\tau,\nu)$, with characteristic function
  $e^{\tau\psi}$, and these laws form a convolution semigroup in $\tau$. -/)]
  MathFinLib.jumpDiffusionIncrementLaw_conv

attribute [blueprint "thm:fourier-call-price"
  (title := "Call price from the transform of the terminal price (Carr–Madan)")
  (uses := ["def:pricing-functional"])
  (statement := /-- Let the numéraire be $e^{rt}$, and let $Q$ be a measure under which the asset
  at $T$ is almost everywhere nonnegative with $\mathbb E_Q[S_T^{1+a}]<\infty$ for some $a>0$. For
  every strike $K>0$, with $k=\log K$, the price of the call under $Q$ is
  $$e^{-rT}\,\frac{e^{-ak}}{\pi}\int_0^\infty\mathrm{Re}\,
  \frac{e^{-ivk}\,\mathbb E_Q[S_T^{1+a+iv}]}{a^2+a-v^2+i(2a+1)v}\,dv.$$
  The integrand is integrable for every such law, atoms included, and $S_T$ may vanish with positive
  probability. The value is an arbitrage-free price when $Q$ is a pricing measure. -/)]
  MathFinLib.Market.price_europeanCall_eq_fourierCallPrice

attribute [blueprint "thm:jump-diffusion-fourier-price"
  (title := "The jump-diffusion series and the Fourier price agree")
  (uses := ["thm:fourier-call-price", "thm:jump-diffusion-law"])
  (statement := /-- Let a jump-diffusion have volatility $\sigma>0$, jump rate $\Lambda$, a jump law
  $\nu$ with $\int e^{(1+a)x}\,d\nu<\infty$ for some $a>0$, and the drift
  $b=r-\sigma^2/2-\Lambda(\int e^x\,d\nu-1)$. For $S,K,\tau>0$ Merton's
  $\mathrm{Poisson}(\Lambda\tau)$ mixture of Black–Scholes prices equals $e^{-r\tau}$ times the
  Carr–Madan integral of
  $z\mapsto\exp\bigl(z\log S+\tau(bz+\sigma^2z^2/2+\Lambda(\int e^{zx}\,d\nu-1))\bigr)$. -/)]
  MathFinLib.integral_bsCallFormula_poisson_eq_fourierCallPrice

attribute [blueprint "thm:compensated-claims-martingale"
  (title := "Compensated claims martingale")
  (statement := /-- If the aggregate claims $S$ form a compound-Poisson process of rate $\lambda$
  and integrable claim law $F$ (independent increments of the compound-Poisson law, adapted to
  $\mathcal F$), then $S_t - \lambda\,\mathbb{E}[X]\,t$ is an $\mathcal F$-martingale. -/)]
  MathFinLib.martingale_compensated_claims

attribute [blueprint "def:lundberg-adjustment-coefficient"
  (title := "Lundberg adjustment coefficient")
  (statement := /-- For a claim-arrival intensity $\lambda$, a premium rate $c$ and the
  moment-generating function $M$ of the claim size, an adjustment coefficient is a root $R$ of the
  Cramér–Lundberg equation $\lambda(M(R) - 1) - cR = 0$. $R = 0$ is always a root when
  $M(0) = 1$; the Lundberg bound uses a positive one. -/)]
  MathFinLib.IsLundbergAdjustmentCoefficient

attribute [blueprint "thm:exponential-ruin-bound"
  (title := "The exponential bound on ruin")
  (statement := /-- Let a surplus $X$ start at $u$ and have right-continuous paths, both almost
  surely. If $e^{-\gamma X}$ is a supermartingale for some $\gamma\ge 0$, then
  $P(\exists t,\ X_t<0)\le e^{-\gamma u}$. The times are any linear order with a first element and a
  second-countable order topology, so discrete and continuous time are one theorem. Lundberg's
  inequality for a random walk is its discrete case, and the bound for Poisson claims is a case in
  continuous time. -/)]
  MathFinLib.measure_exists_neg_le_exp

attribute [blueprint "thm:embedded-ruin-bound"
  (title := "Lundberg's inequality for the embedded walk")
  (uses := ["def:lundberg-adjustment-coefficient"])
  (statement := /-- Let $c,\lambda>0$ and let the gaps $cT_k-X_k$ be i.i.d., with
  $T_0\sim\mathrm{Exp}(\lambda)$ independent of $X_0$. If $R>0$ satisfies
  $\lambda(\mathbb E[e^{R X_0}]-1)=cR$, the probability that
  $u+\sum_{k<n}(cT_k-X_k)<0$ for some $n\ge 0$ is at most $e^{-Ru}$. -/)]
  MathFinLib.cramerLundberg_embedded_ruin_le

attribute [blueprint "thm:ruin-bound-entropic"
  (title := "Ruin bound at nonpositive entropic risk")
  (uses := ["thm:entropic-risk-certainty-equivalent", "thm:exponential-ruin-bound"])
  (statement := /-- For an i.i.d. surplus walk and $R>0$ with $e^{-RY_0}$ integrable, if the
  entropic risk of the loss $-Y_0$ at aversion $R$ is at most $0$ then
  $P(\text{ruin})\le e^{-Ru}$. -/)]
  MathFinLib.lundberg_inequality_of_entropicRisk_nonpos

attribute [blueprint "thm:lundberg-ruin-bound"
  (title := "Lundberg ruin bound")
  (uses := ["thm:embedded-ruin-bound"])
  (statement := /-- Under the embedded bound's hypotheses on the i.i.d. gaps, first
  exponential waiting time, first claim and positive adjustment root, suppose also
  $X_i,T_i\ge 0$ and $n\le N_t$ exactly when $\sum_{k<n}T_k\le t$. The probability that
  $u+ct-\sum_{i<N_t}X_i$ is negative at some $t\ge 0$ is at most $e^{-Ru}$. -/)]
  MathFinLib.cramerLundberg_ruin_le

attribute [blueprint "thm:poisson-ruin"
  (title := "Lundberg's inequality from Poisson arrivals")
  (uses := ["thm:exponential-ruin-bound", "thm:jump-diffusion-law",
    "def:lundberg-adjustment-coefficient"])
  (statement := /-- Suppose $N$ is a Poisson process of rate $\lambda > 0$ and the i.i.d. claims
  $X_i$, of any sign, are independent of the count path. If $c\ge 0$ and $R\ge 0$ solves
  $\lambda(\mathbb E[e^{R X_0}]-1)=cR$, the probability that
  $u+ct-\sum_{i<N_t}X_i$ is negative at some $t\ge 0$ is at most $e^{-Ru}$.
  The aggregate claims are a compound Poisson process, so $e^{-R(u+ct-\sum_{i<N_t}X_i)}$ is a
  martingale, and the bound is the maximal inequality for it. -/)]
  MathFinLib.IsPoissonProcess.cramerLundberg_ruin_le

attribute [blueprint "thm:ruin-geometric-sum"
  (title := "The largest loss is a geometric sum (Pollaczek–Khinchine)")
  (statement := /-- Let claims $X_i\ge 0$, i.i.d. with mean $\mu>0$ and independent of the count
  path, arrive at the times of a Poisson process of rate $\lambda>0$ against a premium rate
  $c>\lambda\mu$, put $\rho=\lambda\mu/c$ and let $B_0$ have density $P(X_0>x)/\mu$ on
  $(0,\infty)$. For $u\ge 0$ the ruin probability $\psi$ satisfies
  $$1-\psi(u)=(1-\rho)\sum_{n\ge 0}\rho^n B_0^{*n}([0,u]).$$
  Also $c\,\psi(u)=\lambda\int_0^u\psi(u-y)P(X_0>y)\,dy+\lambda\int_u^\infty P(X_0>y)\,dy$, and
  $\psi$ is the only measurable solution of this equation that is bounded on bounded
  intervals. -/)]
  MathFinLib.IsPoissonProcess.survival_hasSum_convPow

attribute [blueprint "thm:key-renewal-density"
  (title := "The key renewal theorem for a law with a density")
  (statement := /-- Let $F$ be a probability law on $[0,\infty)$ with a density and a finite mean
  $m$, and let $z$ be measurable, bounded and integrable on $[0,\infty)$ with $z(t)\to 0$, as
  every Borel measurable directly Riemann integrable function is. A measurable solution $Z$,
  bounded on bounded intervals, of
  $Z(t)=z(t)+\int_{[0,t]}Z(t-y)\,F(dy)$ tends to $\frac1m\int_0^\infty z(x)\,dx$. -/)]
  MathFinLib.tendsto_of_renewal

attribute [blueprint "thm:cramer-ruin-asymptotics"
  (title := "The exact exponential decay of the ruin probability (Cramér)")
  (statement := /-- Let claims $X_i\ge 0$, i.i.d. and independent of the count path, arrive at
  the times of a Poisson process of rate $\lambda>0$ against a premium rate $c>0$, and let $R>0$
  solve $\lambda(\mathbb E[e^{RX_0}]-1)=cR$ with $\mathbb E[X_0e^{RX_0}]$ finite. Then
  $$e^{Ru}\psi(u)\to\frac{c-\lambda\,\mathbb E X_0}{\lambda\,\mathbb E[X_0e^{RX_0}]-c}
  \quad(u\to\infty).$$
  The net profit condition $c>\lambda\,\mathbb E X_0$ follows from these hypotheses. -/)]
  MathFinLib.IsPoissonProcess.tendsto_exp_mul_ruin

attribute [blueprint "def:optimal-dividend-problem"
  (title := "The optimal dividend problem of several insurers")
  (statement := /-- Insurers $i=1,\dots,n$ have initial surplus $x_i$, premium rate $p_i$ and
  dividend weight $a_i$. Claims with i.i.d. vectors of any law on $[0,\infty)^n$ arrive with i.i.d.
  $\mathrm{Exp}(\lambda)$ waiting times. A strategy is an adapted, nondecreasing,
  right-continuous cumulated dividend $L$, covered by the surplus until the first claim that makes
  a surplus negative, and constant from then on. The value of $x$ is the supremum over all
  strategies of $\mathbb E\sum_i a_i\int_{[0,\infty)}e^{-cs}\,dL^i_s$. A penalty at ruin and
  switching to another business are not included. -/)]
  MathFinLib.DividendModel.value

attribute [blueprint "thm:dividend-value-poisson"
  (title := "The dividend problem along a Poisson process")
  (statement := /-- Let $N$ be a Poisson process of rate $\lambda$, and let the claims be i.i.d.
  with the claim law of the model and independent of $N$. The optimal value is the supremum over
  all strategies, as functions of the waiting times and the claims, of the expected discounted
  weighted dividends along the interarrival times of $N$ and these claims. -/)]
  MathFinLib.DividendModel.value_eq_iSup_lintegral

attribute [blueprint "thm:dividend-boundary-waiting"
  (title := "Waiting on the free boundary of the dividend problem")
  (statement := /-- Two insurers have premium rates $1$ and $17$, equal weights, and discount and
  claim rate $1$. A claim costs the first $2$ and the second an $\mathrm{Exp}(1)$ amount. For
  $0<T<1/250$ let $t=\tfrac12\log\bigl(1+(e^{17T}-e^{-2T})/19-(1-e^{-2T})/2\bigr)$. The point
  $(2-t,\ \log 8-17(T+t))$ is on the boundary between the region in which the second insurer can
  pay a lump at no loss and the region in which every optimal strategy waits. An optimal strategy from there exists, and each one
  pays nothing before the time $t>0$ and the first claim. So it pays no lump at once and does not
  stay on the boundary. -/)]
  MathFinLib.DividendModel.twoInsurers_isWaitingBoundaryPoint

attribute [blueprint "def:brownian-family"
  (title := "Independent Brownian family on a filtration")
  (uses := ["def:brownian-motion"])
  (statement := /-- For an index set $J$, a Brownian family on a filtration $\mathcal F$ is a family
  $(B_j)_{j\in J}$ of real Brownian motions, each adapted to $\mathcal F$, jointly independent as
  paths, whose increments after any time $s$, all members at once, are independent of
  $\mathcal F_s$. Each member is then a filtered Brownian motion, and the independent pair of the
  correlated-noise and Heston modules is the family on two members. -/)]
  MathFinLib.FilteredIto.IsBrownianFamily

attribute [blueprint "thm:martingale-representation-vector"
  (title := "Martingale representation for several Brownian motions")
  (uses := ["def:brownian-family", "def:ito-integral-clm"])
  (statement := /-- Let $B^j$, $j\in J$ finite, be independent Brownian motions with continuous
  paths and $\mathcal G$ their joint natural filtration. Every $F\in L^2(\mathcal G_T)$ is
  $E[F]+\sum_j\int_0^T\varphi_j\,dB^j$ for a unique family of predictable $L^2$ integrands. In
  martingale form (`vector_martingale_representation`), a $\mathcal G$-martingale square
  integrable at $T$ is its initial value plus the sum of the integral processes up to $T$. -/)]
  MathFinLib.existsUnique_sum_itoIntegral_representation

attribute [blueprint "thm:martingale-representation-l1"
  (title := "Martingale representation without a second moment")
  (uses := ["thm:martingale-representation-vector", "def:local-ito-pathwise-square-integrable",
    "def:brownian-family", "def:local-martingale"])
  (statement := /-- Let $B^j$, $j\in J$ finite, be independent Brownian motions with continuous
  paths and $\mathcal G$ their joint natural filtration. Every local martingale $M$ of
  $\mathcal G$ is almost surely, for all $t$ at once, $M_t=M_0+\sum_j\int_0^t\varphi_j\,dB^j$, with
  $\varphi_j$ predictable for $\mathcal G$ and $\int_0^T\varphi_j^2\,ds<\infty$ almost surely for
  every $T$. The null sets are used only to define the integral. Among the adapted processes with
  continuous paths these integrals are exactly the local martingales
  (`isLocalMartingale_iff_exists_hasItoDifferential_jointNatFiltration`). An integrable $F$ known at
  $T$ is $E[F]+\sum_j\int_0^T\varphi_j\,dB^j$, with
  $E[F\mid\mathcal G_t]=E[F]+\sum_j\int_0^t\varphi_j\,dB^j$ for $t\le T$
  (`exists_ae_eq_integral_add_sum_localItoMod`). -/)]
  MathFinLib.FilteredIto.exists_hasItoDifferential_jointNatFiltration

attribute [blueprint "thm:vector-martingale-law-unique"
  (title := "Martingales that span the drivers have one law")
  (uses := ["thm:martingale-representation-vector"])
  (statement := /-- On the joint natural filtration of finitely many independent Brownian motions
  with continuous paths, let the martingales $X^i$ of the reference law have
  $X^i_T-X^i_0=\sum_j\int_0^T\psi_{ij}\,dB^j$, where no nonzero square-integrable predictable
  vector $\varphi$ satisfies $\sum_j\varphi_j\psi_{ij}=0$ for every $i$. Every probability
  absolutely continuous with respect to the reference law, under which all the $X^i$ stopped at
  $T$ are martingales, agrees with it on the information at $T$. -/)]
  MathFinLib.trim_eq_of_vectorMartingales_of_orthogonal_eq_zero

attribute [blueprint "thm:vector-market-pricing-law"
  (title := "One pricing law in a market driven by several Brownian motions")
  (uses := ["thm:vector-martingale-law-unique", "def:pricing-measure"])
  (statement := /-- In a driftless market with as many assets as drivers, let the drivers be
  independent Brownian motions with continuous paths, the information their joint natural
  filtration and the loading matrix invertible almost everywhere. There is exactly one law on the
  information at $T$ that extends to a pricing measure. -/)]
  MathFinLib.existsUnique_trim_pricingLaw

attribute [blueprint "thm:vector-brownian-market-completeness"
  (title := "Completeness of a market driven by several Brownian motions")
  (uses := ["thm:martingale-representation-vector", "def:market"])
  (statement := /-- With as many assets as independent Brownian drivers, prices
  $S^i_0+\sum_j\int\Lambda_{ij}\,dB^j$ under the reference law and $\Lambda$ invertible almost
  everywhere, every square-integrable claim known at $T$ from the continuous drivers is almost
  surely its mean plus the gains of predictable holdings, whose exposures to the drivers are
  square integrable. The constant and the holdings are unique, the holdings up to a null set of
  times and paths. A claim that is only integrable has a hedge whose value is a martingale
  (`exists_replicating_holdings_of_integrable`). -/)]
  MathFinLib.exists_replicating_holdings_ae_unique

attribute [blueprint "thm:ito-formula-family-random-start"
  (title := "Itô's formula from a random start on a Brownian family")
  (uses := ["def:ito-integral-clm", "def:brownian-family"])
  (statement := /-- A continuous finite-dimensional Itô process with a random initial
  state and predictable square-integrable diffusion kernels satisfies the $C^2$
  change-of-variables formula almost surely for all times on a finite horizon. The first
  and second derivatives must be bounded and the Hessian uniformly continuous. The
  Brownian drivers share a filtration, and the covariance correction sums the diffusion
  coefficient products over the driver index. -/)]
  MathFinLib.FilteredIto.ito_formula_all

attribute [blueprint "def:local-ito-pathwise-square-integrable"
  (title := "Predictable Brownian integral by energy localization")
  (uses := ["def:ito-integral-clm"])
  (statement := /-- Suppose a predictable integrand has finite squared time integral on
  every path through the horizon. Stop it at successive levels of this integral.
  Each stopped integrand is square-integrable in the predictable
  product-measure space, and the stopped Brownian integrals agree on the common initial
  intervals. This defines a predictable local integral with almost surely continuous
  paths on the finite horizon. -/)]
  MathFinLib.FilteredIto.LocalIto.localItoMod

attribute [blueprint "def:ito-differential"
  (title := "Itô process: $dX = a\\,dt + \\sum_j \\sigma_j\\,dB^j$")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- For a finite Brownian family on any filtration, $X$ has the Itô differential
  $dX=a\,dt+\sum_j\sigma_j\,dB^j$ on $[0,T]$ if, almost surely, for all $t\leq T$ at once,
  $X_t=x+\int_0^ta_s\,ds+\sum_j\int_0^t\sigma_{j,s}\,dB^j_s$, with $x$ known at time zero and the
  integrals taken with predictable versions of the coefficients, $a$ integrable and $\sigma_j$ square
  integrable in time on every path. No moment is assumed. It is the one Itô process of the library:
  the models state their prices, rates and wealth as differentials of this form. -/)]
  MathFinLib.HasItoDifferential

attribute [blueprint "thm:ito-formula-family-local-energy"
  (title := "Itô's formula for continuous unbounded coefficients on a Brownian family")
  (uses := ["thm:ito-formula-family-random-start", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Continuous adapted coefficients and a time-zero measurable initial
  state determine a finite-dimensional localized Itô process driven by a Brownian family. For
  a spatial $C^2$ test with bounded first and second derivatives and uniformly continuous
  Hessian, the change-of-variables formula holds almost surely at all times on the finite
  horizon, with the diffusion products summed over the drivers. -/)]
  MathFinLib.FilteredIto.ito_formula_localState

attribute [blueprint "thm:stopped-local-ito-energy"
  (title := "Energy stops give true Brownian integral martingales")
  (uses := ["def:local-ito-pathwise-square-integrable"])
  (statement := /-- A continuous Brownian driver on the given filtration and a predictable
  integrand with finite energy on every path up to the horizon give a local
  integral. Stopping when the energy reaches a fixed positive integer or at the horizon,
  whichever comes first, gives a martingale. -/)]
  MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod

attribute [blueprint "thm:ito-formula-local-contdiff"
  (title := "Itô's formula for spatially twice continuously differentiable functions")
  (uses := ["thm:ito-formula-family-local-energy"])
  (statement := /-- Let a time-zero measurable state evolve with continuous adapted
  coefficients driven by a finite family of continuous Brownian motions on a common
  filtration. For a spatial $C^2$ test the formula holds almost surely for all times on a
  finite horizon. The stochastic term is a predictable limit of cutoff integrals that
  eventually agree throughout that horizon along almost every path. -/)]
  MathFinLib.FilteredIto.ito_formula_localState_contDiff

attribute [blueprint "thm:ito-formula-family-c12"
  (title := "Itô's formula for $C^{1,2}$ functions of a family state")
  (uses := ["thm:ito-formula-local-contdiff", "thm:pathwise-ito-formula"])
  (statement := /-- Let a time-zero measurable state evolve with continuous adapted coefficients
  driven by a finite family of continuous Brownian motions, on a filtration that contains the null
  sets at time zero. For a function with a continuous time derivative and continuous first and
  second space derivatives, the change-of-variables formula holds almost surely at all times up to
  a finite horizon. The stochastic term is $\sum_{i,j}\int\partial_i f(s,Y_s)\,b_{ij}\,dB^j$, a
  sum of local integrals. The function may be given on an open set only, if almost every path of
  the state stays there. -/)]
  MathFinLib.FilteredIto.ito_formula_localState_c12

attribute [blueprint "thm:ito-formula-predictable-coefficients"
  (title := "Itô's formula for predictable coefficients on an open set")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable",
    "thm:ito-formula-family-c12"])
  (statement := /-- Let a vector process with continuous adapted paths have
  $dX^i = a^i\,dt + \sum_j b^{ij}\,dB^j$ up to a stopping time $\tau\leq T$, for a finite Brownian
  family with continuous paths. The coefficients are predictable, $a^i$ integrable up to $\tau$
  along almost every path and $b^{ij}$ square integrable in time along every path. Let $f$ be of
  class $C^{1,2}$ on an open set $U$ of times and states. Almost surely, at every $t\leq\tau$ up to
  which $(s,X_s)$ is in $U$,
  $f(t,X_t) = f(0,X_0) + \int_0^t\bigl(\partial_t f + \sum_i \partial_i f\,a^i
  + \tfrac12\sum_{i,k}\partial_{ik}f\sum_j b^{ij}b^{kj}\bigr)ds
  + \sum_{i,j}\int_0^t \partial_i f\,b^{ij}\,dB^j$. The integrands of the last term are given with
  finite energy along every path. Where that energy is infinite, as it can be near the boundary of
  $U$, the formula holds up to stopping times (`exists_localized_ito_formula`). The filtration need
  not contain the null sets. -/)]
  MathFinLib.FilteredIto.ito_formula_predictable

attribute [blueprint "thm:state-equation-comparison"
  (title := "Sub- and supersolutions bound the law of a diffusion in an open set")
  (uses := ["thm:ito-formula-family-local-energy"])
  (statement := /-- Let $X$ solve $dX = A(X)\,dt + S(X)\,dB$ on $[0,T]$ as long as it is in an open
  set $U$, with a fixed start $y$, continuous coefficients and a Brownian family $B$ with continuous
  paths. Let $g$ be $C^2$ on $U$. Let its drift be nonnegative on a compact $K \subseteq U$ that
  contains $y$, let $g \le 0$ on $K$ outside an open $V \subseteq K$, and let $g(X_T) \le C$ on the
  paths that are in $V$ at $T$. Then $g(y) \le C\,P(X \in V \text{ on } [0,T])$. In the other
  direction (`IsSolutionIn.lintegral_le`), if $y \in U$ and $g \ge 0$ has a nonpositive drift on
  $U$, then $E[g(X_T); X \in U \text{ on } [0,T]] \le g(y)$. Nothing is assumed after the exit from
  $U$. -/)]
  MathFinLib.FilteredIto.IsSolutionIn.le_mul_measureReal

attribute [blueprint "def:sabr-model"
  (title := "The SABR model absorbed at zero")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- On a filtration with two independent Brownian motions $Z$, $Z'$ let $W = \rho Z
  + \sqrt{1-\rho^2}\,Z'$ and $\sigma_t = \alpha\exp(\nu Z_t - \nu^2 t/2)$. A continuous adapted
  process $F \ge 0$ is the SABR forward absorbed at zero on $[0,T]$ if $F_0 = f_0$, if almost surely
  $F_t = f_0 + \int_0^t \sigma_s F_s^\beta\,dW_s$ at all times $t \le T$ up to the first zero, and
  if $F$ stays at zero afterwards. The equation holds almost surely, the other
  conditions on every path. The space, the filtration and the two Brownian motions are given, and
  $F$ is adapted to that filtration. The paths of $Z$ are assumed continuous. No statement on the
  law of $F$ is part of the definition. -/)]
  MathFinLib.SABR.IsAbsorbedSABR

attribute [blueprint "thm:sabr-absorbed-existence"
  (title := "Existence of the absorbed SABR process")
  (uses := ["def:sabr-model", "thm:ito-formula-family-local-energy"])
  (statement := /-- Let $0 \le \beta < 1$, $|\rho| \le 1$ and $f_0 > 0$. For two independent
  Brownian motions with continuous paths on a filtration, the absorbed SABR process exists on every
  horizon once the null sets are added to the filtration. The coordinate $X = F^{1-\beta}/(1-\beta)$
  solves $dX = \sigma\,dW - b\sigma^2/X\,dt$ with $b = \beta/(2(1-\beta))$, whose noise does not
  depend on $X$, and this equation is solved on each path. Some probability space carries the
  process (`exists_space_isAbsorbedSABR`). -/)]
  MathFinLib.SABR.exists_isAbsorbedSABR_nullAugmentation

attribute [blueprint "thm:sabr-absorbed-uniqueness"
  (title := "Pathwise uniqueness of the absorbed SABR process")
  (uses := ["def:sabr-model", "thm:ito-formula-family-local-energy"])
  (statement := /-- For $0 \le \beta < 1$, $|\rho| \le 1$ and $f_0 > 0$, two absorbed SABR processes
  with the same parameters and the same Brownian motions, both with continuous paths, agree almost
  surely at all times in $[0,T]$. That solutions on different spaces have the same law is not
  stated. -/)]
  MathFinLib.SABR.IsAbsorbedSABR.ae_eq

attribute [blueprint "thm:sabr-right-tail-correction"
  (title := "SABR right tail: the $k^{3/2}$ correction")
  (uses := ["def:sabr-model", "thm:state-equation-comparison"])
  (statement := /-- Let $0 < \beta < 1$, $-1 < \rho \le 0$ and $\nu, \alpha, f_0, T > 0$, and let
  the Brownian motions have continuous paths. Then every absorbed SABR process satisfies $-\log
  P(F_T \ge f_0e^k) = c_-k^2 + c_{3/2}k^{3/2} + o(k^{3/2})$ as $k \to \infty$, with $c_- =
  (1-\beta)^2/(2\nu^2T(1-\rho^2))$ and $c_{3/2} = \sqrt{2\beta}\,(1-\beta)|\rho|/(\nu(1-\rho^2)\sqrt
  T)$. For $\rho < 0$ this is Conjecture 8.1 of Cao and Huang (MF-OP-015); for $\rho = 0$ the second
  term vanishes. The constant and the reduction to the ratio of the Lamperti coordinate to the
  volatility and to a Gaussian radius are theirs. The first public written account of a proof is
  Zhouding Liu's (December 2026), for $\rho < 0$ with the error $O(k^{5/4})$; the proof here, by
  axknxla, is later, independent and different. A power of the radius times $e^{-ct}$ is a
  supersolution, and a function in a moving tube is a subsolution up to the exit from a set with
  compact closure. The error is $O(k^{4/3})$ (`sabr_right_tail_isBigO`), and the same holds for
  $P(F_T > f_0e^k)$. -/)]
  MathFinLib.SABR.sabr_right_tail_ge

attribute [blueprint "thm:sabr-far-digital"
  (title := "The price of a far digital call under absorbed SABR")
  (uses := ["thm:sabr-right-tail-correction", "def:market"])
  (statement := /-- In a market with numéraire $1$ whose asset at $T$ is the absorbed SABR forward,
  driven by Brownian motions with continuous paths, let $0 < \beta < 1$, $-1 < \rho \le 0$ and
  $\nu, \alpha, f_0, T > 0$. Then minus the logarithm of the price of the digital call with strike
  $f_0e^k$ is $c_-k^2 + c_{3/2}k^{3/2} + O(k^{4/3})$. The price is $P(F_T > f_0e^k)$ under the law
  of the model; that this law is a pricing measure of the market is not proved. -/)]
  MathFinLib.SABR.price_digitalCall_isBigO

attribute [blueprint "thm:cev-call"
  (title := "CEV European call")
  (uses := ["def:pricing-functional", "def:noncentral-chi-squared", "def:market",
    "def:local-ito-pathwise-square-integrable", "thm:ito-formula-family-local-energy"])
  (statement := /-- Let $0 \le \beta < 1$, $\sigma \ne 0$, $S_0 > 0$, $T > 0$, $K \ge 0$ and let $r$
  be real. Let the continuous adapted process $S \ge 0$ start at $S_0$, solve $dS = rS\,dt + \sigma
  S^\beta\,dW$ up to its first zero in $[0,T]$ and stay at zero afterwards, for a Brownian motion $W$
  with continuous paths. In the market of $S$ and the numéraire $e^{rt}$ the given measure is a
  pricing measure up to $T$ (`isPricingMeasure_market`), and the European call costs
  $S_0\bigl(1 - F(2y; 2 + \tfrac1{1-\beta}, 2x)\bigr) - Ke^{-rT}F(2x; \tfrac1{1-\beta}, 2y)$, where
  $F(\cdot; \delta, \lambda)$ is the distribution function of the noncentral chi-squared law,
  $x = kS_0^{2(1-\beta)}e^{2r(1-\beta)T}$, $y = kK^{2(1-\beta)}$ and $1/k = 2(1-\beta)^2\sigma^2
  \int_0^Te^{2r(1-\beta)s}\,ds$. For $r \ne 0$, $k = r/(\sigma^2(1-\beta)(e^{2r(1-\beta)T}-1))$
  (`price_europeanCall_of_rate_ne_zero`). The law of $S_T$ is derived from the stochastic equation
  (`IsAbsorbedCEV.measure_gt`), and some probability space carries the process
  (`exists_space_isAbsorbedCEV`). -/)]
  MathFinLib.CEV.price_europeanCall

attribute [blueprint "def:sde-weak-solution"
  (title := "Weak solutions of a stochastic differential equation")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- A solution of $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ on a filtered probability
  space with a finite Brownian family $B$ is an adapted process with values in $\mathbb R^\iota$,
  $\iota$ finite, whose paths are all continuous, whose coefficients $b(s,X_s)$ and
  $\sigma(s,X_s)^2$ are integrable in time on every path, and which satisfies the integral
  equation almost surely at all times at once. A measure $Q$ on $C(\mathbb R_{\ge0},\mathbb
  R^\iota)$ is the law of a weak solution if it is the law of the path of a solution on some
  space, for some filtration and some Brownian family with continuous paths. The filtration need
  not contain the null sets. -/)]
  MathFinLib.FilteredIto.IsWeakSolutionLaw

attribute [blueprint "def:sde-uniqueness-in-law"
  (title := "Uniqueness in law")
  (uses := ["def:sde-weak-solution"])
  (statement := /-- The equation has uniqueness in law among the solutions with paths in a set
  $\mathcal C$ if two laws of weak solutions, both carried by $\mathcal C$, are equal as soon as
  their marginals at time zero are. The two solutions may live on different spaces. With
  $\mathcal C$ the whole space this is uniqueness in law. Existence is not part of it. -/)]
  MathFinLib.FilteredIto.SDEUniqueInLawOn

attribute [blueprint "def:sde-pathwise-uniqueness"
  (title := "Pathwise uniqueness")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- The equation has pathwise uniqueness among the solutions with paths in a set
  $\mathcal C$ if two such solutions on one filtered space, for one Brownian family with continuous
  paths and one filtration, with the same start, agree almost surely at all times. Existence is not
  part of it. -/)]
  MathFinLib.FilteredIto.SDEPathwiseUniqueOn

attribute [blueprint "thm:sde-lipschitz-solution"
  (title := "Existence and uniqueness for Lipschitz coefficients on a filtered space")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Let $b(t,x)$ and $\sigma(t,x)$ be jointly measurable and, on each $[0,T]$,
  Lipschitz in $x$ uniformly in $t$ and bounded at $x = 0$. On a filtration that contains the null
  sets at time zero, for a finite Brownian family with continuous paths and any random start $y$
  that is measurable at time zero, there is a continuous adapted process that solves the equation on
  every $[0,T]$ and starts from $y$ almost surely, and any two such processes agree almost surely at
  all times. No moment of $y$ is assumed. Uniqueness needs the Lipschitz bounds only, and not the
  null sets (`sdePathwiseUnique_of_lipschitzWith`); it follows from the bound of
  $E\sup_{t\le T}\|X_t-Y_t\|^2$ by a constant times $E\|X_0-Y_0\|^2$
  (`IsSDESolution.lintegral_iSup_sub_sq_le`). Whether existence can fail without the null sets is
  not treated. -/)]
  MathFinLib.FilteredIto.IsLipschitzCoeff.exists_unique_solvesSDE

attribute [blueprint "thm:sde-holder-solution"
  (title := "Existence and uniqueness for a Hölder diffusion coefficient in dimension one")
  (uses := ["thm:sde-lipschitz-solution"])
  (statement := /-- Let the state be real, let $b(t,x)$ and $\sigma_j(t,x)$ be jointly measurable
  and, on each $[0,T]$, let $b$ be Lipschitz in $x$ uniformly in $t$, let
  $\sum_j(\sigma_j(t,x)-\sigma_j(t,y))^2\le A(|x-y|+|x-y|^2)$, and let both be bounded at $x=0$. On
  a filtration that contains the null sets at time zero, from any random start that is measurable at
  time zero, $dX = b(t,X)\,dt + \sum_j\sigma_j(t,X)\,dB^j$ has a continuous adapted solution on
  $[0,\infty)$, and any two agree almost surely at all times. Uniqueness is the theorem of Yamada
  and Watanabe for the exponent $1/2$. Lipschitz coefficients are a case. The
  square-root diffusion of Cox, Ingersoll and Ross is another, and it stays nonnegative from a
  nonnegative start when $\kappa\theta\ge0$
  (`exists_isSquareRootDiffusion`, `IsSquareRootDiffusion.ae_forall_nonneg`). -/)]
  MathFinLib.FilteredIto.IsHolderCoeff.exists_unique_solvesSDE

attribute [blueprint "thm:yamada-watanabe"
  (title := "Pathwise uniqueness implies uniqueness in law")
  (uses := ["def:sde-pathwise-uniqueness", "def:sde-uniqueness-in-law"])
  (statement := /-- (Yamada and Watanabe.) Let $b$ and $\sigma$ be jointly measurable, and along
  every continuous path let $b$ be integrable and $\sigma$ square integrable in time on bounded
  intervals.
  Let $\mathcal C$ be a Borel set of paths. If the equation
  $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ has pathwise uniqueness among the solutions with paths in
  $\mathcal C$, it has uniqueness in law among them. The proof is Kurtz's: two solutions are coupled
  to be conditionally independent given the start and the driver; they agree, so their conditional
  laws are point masses. Coefficients that are bounded on bounded sets of times and states satisfy
  the condition. The usual definition of a weak solution asks for the integrability along the
  solution only. -/)]
  MathFinLib.FilteredIto.SDEPathwiseUniqueOn.sdeUniqueInLawOn

attribute [blueprint "thm:yamada-watanabe-strong"
  (title := "Pathwise uniqueness makes every solution a strong one")
  (uses := ["def:sde-pathwise-uniqueness"])
  (statement := /-- Under the same conditions on $b$, $\sigma$ and $\mathcal C$, pathwise uniqueness
  among the solutions with paths in $\mathcal C$ gives for each law $\mu_0$ on the state space one
  measurable map $F$ such that $X = F(X_0, B)$ almost surely for every such solution whose start has
  the law $\mu_0$. The map is adapted to the filtration of the start and the driver, completed with
  the null sets of their joint law. If there is such a solution on some space, there is one on every
  filtered space that has the null sets at time zero, from every start with the law $\mu_0$ known at
  time zero (`SDEPathwiseUniqueOn.exists_solvesSDE`). -/)]
  MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solutionMap

attribute [blueprint "thm:osgood-lemma"
  (title := "Osgood's lemma")
  (statement := /-- Let $\kappa$ be nondecreasing on $[0,r]$ and positive on $(0,r]$, and let
  $1/\kappa$ not be integrable at $0$. If $f\ge0$ on $[0,T]$, $\kappa\circ f$ is integrable and
  $f(t)\le\int_0^t\kappa(f(s))\,ds$ for all $t\le T$, then $f=0$ on $[0,T]$. Neither function has to
  be continuous. For $\kappa(x)=Lx$ this is Grönwall's lemma with the initial value zero.
  The modulus $\kappa(x)=x(a-b\log x)$ with $b>0$ is
  another case (`eq_zero_of_le_integral_mul_sub_log`). -/)]
  MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv

attribute [blueprint "thm:dynkin-formula-bounded-ito-process"
  (title := "Dynkin's formula for a bounded Itô process")
  (uses := ["def:brownian-family", "thm:ito-formula-predictable-coefficients"])
  (statement := /-- Let $dX^i=a^i\,dt+\sum_jb^{ij}\,dB^j$ on $[0,T]$ for a finite Brownian family
  with continuous paths, with predictable coefficients and a start that is measurable at time zero.
  Let almost surely the path stay in a compact set up to $T$ and the coefficients be bounded by one
  constant. Then for every function $f$ that is $C^2$ on an open set containing the compact set
  $E f(X_T)=E f(X_0)+E\int_0^T\bigl(\sum_i a^i\,\partial_if
  +\tfrac12\sum_{i,k}\sum_jb^{ij}b^{kj}\,\partial_{ik}f\bigr)(X_s)\,ds$, and the integrand is
  integrable for the product of time and probability. The coefficients may depend on the past. -/)]
  MathFinLib.FilteredIto.IsItoProcessUntil.integral_comp_eq

attribute [blueprint "thm:unit-ball-pathwise-uniqueness"
  (title := "Pathwise uniqueness for a diffusion in the unit ball")
  (uses := ["def:sde-pathwise-uniqueness", "thm:osgood-lemma",
    "thm:dynkin-formula-bounded-ito-process"])
  (statement := /-- Let $B$ be a Brownian motion in $\mathbb R^n$ and
  $dX=b(t,X)\,dt+\gamma(t)\sqrt{1-|X|^2}\,dB$. Let $b$ be jointly measurable, and on each $[0,T]$
  let $b(t,\cdot)$ be Lipschitz on the closed unit ball uniformly in $t$, with $b(t,0)$ and
  $\gamma(t)$ bounded. Then pathwise uniqueness holds among the solutions that stay in the closed
  unit ball. For $b(t,x)=-cx$ and $\gamma=\sqrt2$ this holds for every real $c$ and every $n$
  (`sdePathwiseUniqueOn_unitBall_neg_mul`); for $c<0$ and $n\ge1$ no solution stays in the ball
  (`SolvesSDE.not_ae_forall_sum_sq_le_one`), so the content is $c\ge0$. It solves MF-OP-019, which asks for $n\ge2$ and
  $0<c\le2(\sqrt2-1)$: the first question in Section 5 of DeBlassie (2004). That paper proves it
  for $c>2(\sqrt2-1)$, after Swart (2002) for $c\ge1$; for $c=0$ standard methods suffice. The proof
  here is by axknxla. A function $F$ of two points with $|x-y|\le F$ has, up to errors that vanish
  with its two parameters, a drift of at most $C\,|x-y|\,(5-2\log|x-y|)$ along two solutions, and
  Osgood's lemma applies to $E|X_t-X'_t|$.
  That a solution stays in the ball, or that there is one, is not proved. For the linear drift the
  law of such a solution is determined by the law of its start, and the path is one function of the
  start and the noise, by the theorem of Yamada and Watanabe
  (`exists_solutionMap_unitBall_neg_mul`). -/)]
  MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall

attribute [blueprint "thm:sde-lipschitz-unique-law"
  (title := "One law of the solution for Lipschitz coefficients")
  (uses := ["def:sde-weak-solution", "thm:sde-lipschitz-solution", "thm:yamada-watanabe"])
  (statement := /-- Let $b(t,x)$ and $\sigma(t,x)$ be jointly measurable and, on each $[0,T]$,
  Lipschitz in $x$ uniformly in $t$ and bounded at $x = 0$. For every probability measure $\mu_0$
  on $\mathbb R^\iota$ exactly one measure on $C(\mathbb R_{\ge0},\mathbb R^\iota)$ is the law of
  a weak solution whose start has the law $\mu_0$. No moment of $\mu_0$ is assumed. -/)]
  MathFinLib.FilteredIto.IsLipschitzCoeff.existsUnique_isWeakSolutionLaw

attribute [blueprint "thm:diffusion-price-invariance"
  (title := "The price depends on the equation and not on the driver")
  (uses := ["def:market", "def:pricing-functional", "def:sde-uniqueness-in-law"])
  (statement := /-- Let the assets and the numéraire of two markets, on two sample spaces, be the
  same measurable functions of the path of a state, and let the two states solve one equation, each
  for its own Brownian family, from starts with one law. The coefficients are jointly measurable,
  and along every continuous path $b$ is integrable and $\sigma$ square integrable in time on
  bounded intervals. If the equation has uniqueness in law, every contract that pays at fixed dates
  has one price in the two markets, under the two measures for which the states solve the equation.
  That these are pricing measures and that the cash flows are integrable is not assumed and not
  proved. -/)]
  MathFinLib.Market.price_eq_of_sdeUniqueInLawOn

attribute [blueprint "thm:sde-solution-map"
  (title := "One solution map for all starts of a Lipschitz equation")
  (uses := ["thm:sde-lipschitz-solution", "thm:yamada-watanabe-strong"])
  (statement := /-- Let $b(t,x)$ and $\sigma(t,x)$ be jointly measurable and, on each $[0,T]$,
  Lipschitz in $x$ uniformly in $t$ and bounded at $x = 0$. There is one measurable map $F$ such
  that $X = F(X_0, B)$ almost surely for every solution $X$ of
  $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ driven by a finite Brownian family $B$ with continuous paths,
  on every space of a given universe, for every filtration and from every start.
  For every start $y$ known at time zero, $F(y, B)$ is almost surely the path of a solution from
  $y$, on the filtration with the null sets added. No moment of the starts is assumed. Continuity
  of $F$ in the start is not claimed. Solutions from all points that are continuous in the point on
  every path are given by `IsLipschitzCoeff.exists_continuous_solutions`. -/)]
  MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solutionMap

attribute [blueprint "def:sde-transition-kernel"
  (title := "The transition kernel of a Lipschitz equation")
  (uses := ["thm:sde-lipschitz-unique-law", "thm:sde-solution-map"])
  (statement := /-- For coefficients as in `thm:sde-solution-map` and $s \le t$, the law at the time
  $t$ of the solution that is at $x$ at the time $s$, as a kernel in $x$. By uniqueness in law it
  does not depend on the space, on the filtration or on the driver
  (`SolvesSDE.map_eq_transitionKernel`). If the coefficients do not depend on time, it is the law
  of the solution started at $x$ at time zero and run for $t - s$ (`transitionKernel_eq_of_const`).
  The kernels satisfy the Chapman–Kolmogorov equation (`transitionKernel_comp`), and the mean of a
  bounded continuous function is continuous in $x$ (`continuous_integral_transitionKernel`). -/)]
  MathFinLib.FilteredIto.transitionKernel

attribute [blueprint "thm:sde-markov"
  (title := "Solutions of a Lipschitz equation are Markov")
  (uses := ["def:sde-transition-kernel", "thm:sde-solution-map"])
  (statement := /-- Let $X$ solve $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ on a filtration
  $\mathcal F$ for which $B$ is a finite Brownian family with continuous paths, with coefficients as
  in `thm:sde-solution-map` and a state in $\mathbb R^\iota$, $\iota$ finite. For $s \le t$ the
  conditional law of $X_t$ given $\mathcal F_s$ is the transition kernel from $s$ to $t$ at $X_s$.
  The filtration need not contain the null sets or be right continuous, and no moment of $X_0$ is
  assumed. The same holds for the whole path after $s$ (`SolvesSDE.condExp_pathAfter`). The solution
  depends continuously in $L^2$ on its start: $E\sup_{t\le T}\|X_t-Y_t\|^2 \le C\,E\|X_0-Y_0\|^2$
  for two solutions for one $B$ (`IsSDESolution.lintegral_iSup_sub_sq_le`), and its law on the space
  of paths depends continuously on a deterministic start (`continuous_integral_solutionKernel`).
  The times are fixed; the strong Markov property is not part of it. -/)]
  MathFinLib.FilteredIto.SolvesSDE.condExp_eq

attribute [blueprint "thm:sde-flow-derivative"
  (title := "The solution of an SDE is differentiable in its starting point")
  (uses := ["def:ito-differential", "thm:sde-lipschitz-solution",
    "thm:burkholder-davis-gundy"])
  (statement := /-- Let $b(t,x)$ and $\sigma(t,x)$ be jointly measurable and, on each $[0,T]$,
  bounded at $x = 0$, Lipschitz and twice differentiable in $x$ with Lipschitz first derivatives.
  Bounded continuous derivatives of the orders one and two are enough
  (`isTwiceDifferentiableCoeff_of_contDiff`). There are finitely many states and a finite Brownian
  family $B$ with continuous paths, on a filtration that contains the null sets at time zero. Then
  $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ has solutions $X^x$ from all points $x$ such that, on every
  path and for every $t$, $x \mapsto X^x_t$ is continuously differentiable. The derivative $Y^x$
  solves $dY = b'(t,X^x)Y\,dt + \sigma'(t,X^x)Y\,dB$, $Y_0 = 1$, and
  $E\sup_{t\le T}\|Y^x_t\|^p$ is bounded uniformly in $x$ for every $p > 0$
  (`IsTangentFlow.exists_lintegral_runningSup_rpow_le`). In every $L^p$, uniformly on $[0,T]$,
  $x \mapsto Y^x$ is differentiable, and its derivative solves the twice linearised equation. The
  second derivative is not a derivative on paths, and no flow in two times is stated. -/)]
  MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow

attribute [blueprint "thm:feynman-kac-variable-coefficient"
  (title := "Feynman–Kac: the expectation solves the equation")
  (uses := ["thm:sde-flow-derivative", "def:sde-transition-kernel",
    "thm:ito-formula-predictable-coefficients", "thm:discounted-pricing-equation-martingale"])
  (statement := /-- Let $b(t,x)$ and $\sigma(t,x)$ be continuous in time and state, with
  continuous derivatives in $x$ of the orders one and two that are bounded on each
  $[0,T]\times\mathbb R^\iota$, $\iota$ finite. Let $g$ have bounded continuous derivatives of the
  orders one and two, and let $r$ be a constant. Then $u(t,x) = e^{-r(T-t)}E[g(X_T)]$, for the
  solution $X$ of $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ that is at $x$ at the time $t$, is the only
  function on $[0,T]\times\mathbb R^\iota$ that is continuous and of polynomial growth, is of
  class $C^{1,2}$ for $0<t<T$, solves $u_t + b\cdot u_x +
  \frac12\operatorname{tr}(\sigma\sigma^\top u_{xx}) = ru$ there and equals $g$ at $T$. Its
  derivatives are continuous up to the ends of $[0,T]$, and those in $x$ are bounded
  (`IsTwiceDifferentiableCoeff.exists_hasC12On_feynmanKacValue`). The matrix $\sigma\sigma^\top$
  may be degenerate. Already for Lipschitz coefficients every classical solution of polynomial
  growth is the discounted mean of its terminal value, which may have a kink
  (`eqOn_feynmanKacValue`); that the mean is a solution is not proved for a payoff with a kink, nor
  for a rate $c(t,x)$. -/)]
  MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff

attribute [blueprint "thm:markov-state-price"
  (title := "The price is a function of the state")
  (uses := ["def:contract-value", "def:market", "def:pricing-functional", "thm:sde-markov"])
  (statement := /-- Let the state $X$ solve a Lipschitz equation under $Q$ on the filtration of the
  market. Let a contract pay at fixed dates $t \ge s$, let the prices it reads and the ratios
  $N_s/N_t$ of the numéraire at its payment dates be measurable functions of the path of $X$ after
  $s$, and let its deflated cash flows be integrable. Then its price at $s$, the conditional expectation given
  $\mathcal F_s$, is $v(X_s)$, where $v(x)$ is the value of the contract for the solution that is at
  $x$ at $s$. This covers a bank account at a rate $\rho(t,X_t)$ with assets $a_i(t,X_t)$, and the
  zero-coupon bond of a short-rate model. That $Q$ is a pricing measure is not assumed and not
  proved. -/)]
  MathFinLib.Market.priceAt_ae_eq_value_solutionKernel

attribute [blueprint "def:stochastic-volterra-equation"
  (title := "Stochastic Volterra equations")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- A solution on $[0,T]$ of
  $X_t = g_t + \int_0^t b(t,s,X_s)\,ds + \int_0^t\sigma(t,s,X_s)\,dB_s$ for a state in
  $\mathbb R^\iota$, a finite Brownian family $B$ and a given process $g$: an adapted process with
  continuous paths that satisfies the equation almost surely at each $t \le T$. The Itô integral is
  taken for each $t$ of its own integrand. For each $t \le T$ the drift is integrable, and the
  integrand of the noise is predictable and square integrable, over $(0,t]$ on every path. The
  convolution equation has the coefficients $K(t-s)\,b(s,x)$ and $K(t-s)\,\sigma(s,x)$. If $K$ is
  measurable and square integrable on $(0,T]$, and $b$, $\sigma$ are jointly measurable and bounded
  on bounded sets of states, uniformly on $[0,T]$, a solution is an adapted process with continuous
  paths that satisfies the equation (`isVolterraSolution_convCoeff_iff`); $K$ may be singular at $0$.
  For $K = 1$ and $g_t = y$ for all $t$ the solutions are those of
  $dX = b(t,X)\,dt + \sigma(t,X)\,dB$ from $y$ (`isVolterraSolution_convCoeff_one_iff`). For
  Lipschitz coefficients, a continuous deterministic $g$, a kernel with Hölder increments in $L^2$ and
  a filtration containing the null sets at time zero there is exactly one
  (`thm:stochastic-volterra-lipschitz`). -/)]
  MathFinLib.FilteredIto.IsVolterraSolution

attribute [blueprint "thm:stochastic-volterra-lipschitz"
  (title := "Lipschitz stochastic Volterra equations with a singular kernel")
  (uses := ["def:stochastic-volterra-equation", "thm:burkholder-davis-gundy"])
  (statement := /-- For $X_t=g(t)+\int_0^tK(t-s)b(s,X_s)\,ds+\int_0^tK(t-s)\sigma(s,X_s)\,dB_s$ with $b,\sigma$
  Lipschitz in the state, $g$ continuous and $\int_0^hK^2$ and $\int_0^T(K(t+h)-K(t))^2dt$ at most
  $Ch^\gamma$ for some $\gamma>0$, there is a continuous adapted solution on $[0,\infty)$ with all
  moments, on a filtration that contains the null sets at time zero. The kernel $t^{H-1/2}$ with
  $0<H\le1/2$ is one of these (`isVolterraKernel_rpow`). Two solutions agree at all times
  (`IsVolterraSolution.ae_forall_eq_of_lipschitzWith`), with no condition on their moments. -/)]
  MathFinLib.FilteredIto.exists_isVolterraSolution_of_isLipschitzCoeff

attribute [blueprint "thm:ito-process-by-parts-finite-variation"
  (title := "Integration by parts for an Itô process and a path of finite variation")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Let $B$ be a finite Brownian family with continuous paths and
  $X_t=c+\int_0^t\alpha_s\,ds+\sum_j\int_0^t\gamma^j_s\,dB^j_s$ on $[0,T]$. The drift $\alpha$ is
  jointly measurable, adapted and integrable in time on every path, the $\gamma^j$ are predictable
  with square integrable paths, all of them have finite mean energy, and $c$ may be random. Let $v$
  be adapted and right-continuous, bounded by a constant, with paths of finite variation on the
  half-line. Then for each $t\le T$, almost surely,
  $v_tX_t-\int_{(0,t]}X\,dv=v_0c+\int_0^tv_s\alpha_s\,ds+\sum_j\int_0^tv_{s-}\gamma^j_s\,dB^j_s$,
  and the right side is an Itô process of the same kind. The integral on the left is the one against
  the Stieltjes measure of the path. The jump times of $v$ are not restricted. -/)]
  MathFinLib.isItoProcess_mul_sub_integral

attribute [blueprint "thm:discounted-pricing-equation"
  (title := "A solution of the pricing equation discounts to a local martingale")
  (uses := ["thm:ito-formula-family-c12", "def:local-martingale"])
  (statement := /-- Let $dX^i = a^i\,dt + \sum_j\sigma^{ij}\,dB^j$ on $[0,T]$ for finitely many $i$,
  on a filtration that contains the null sets at time zero, and let the rate $\rho$ be a predictable
  process that is almost surely integrable in time. Let $u(t,x)$ have a continuous time derivative
  and continuous first and second space derivatives on an open set that $(t,X_t)$ does not leave,
  with $\partial_tu + \sum_i a^i\partial_iu + \frac12\sum_{i,k}(\sigma\sigma^\top)^{ik}\partial_{ik}u
  = \rho u$ along the path. Then $e^{-\int_0^t\rho\,ds}u(t,X_t) - u(0,X_0)$ agrees on $[0,T]$ with a
  continuous local martingale. Nothing is asked of the size of $u$. -/)]
  MathFinLib.HasItoDifferential.exists_isLocalMartingale_discounted

attribute [blueprint "thm:discounted-pricing-equation-martingale"
  (title := "The Feynman–Kac formula along an Itô process")
  (uses := ["thm:discounted-pricing-equation"])
  (statement := /-- In `thm:discounted-pricing-equation` ask for the derivatives of $u$ and for the
  equation before the horizon $T$ only. Let $u(t,X_t)$ be $\mathcal F_t$-measurable for $t\le T$ and
  tend to $u(T,X_T)$ as $t$ increases to $T$, and let one integrable variable dominate
  $|e^{-\int_0^t\rho\,ds}u(t,X_t)|$ for all $t\le T$. Then
  $E[e^{-\int_0^T\rho\,ds}u(T,X_T)\mid\mathcal F_t] = e^{-\int_0^t\rho\,ds}u(t,X_t)$ for $t\le T$.
  The payoff may have a kink, and the filtration need not contain the null sets. It is the
  verification direction: $u$ is given. The coefficients and the rate are processes, so the solution
  of a stochastic differential equation with a killing rate that depends on the state is a case
  (`FilteredIto.IsSDESolution.condExp_discounted_eq`), and so are the affine models
  (`HasItoDifferential.condExp_exp_affine`). -/)]
  MathFinLib.HasItoDifferential.condExp_discounted_eq

attribute [blueprint "thm:almgren-chriss-continuous"
  (title := "The Almgren–Chriss schedule is the mean–variance optimal liquidation")
  (uses := ["def:brownian-motion"])
  (statement := /-- For $\eta>0$ and $c\ge0$, among the absolutely continuous inventories on $[0,T]$ with
  square-integrable velocity from $X_0$ to $0$, the cost $\int_0^T(\eta y'^2+cy^2)\,dt$ has exactly one
  minimiser: $X_0\sinh(\kappa(T-t))/\sinh(\kappa T)$ with $\kappa^2=c/\eta$, and the straight line when
  $c=0$ (`isMinOn_executionPath`, `eqOn_of_executionCost_le`). Against a price $\sigma B$ with $B$ a
  Brownian motion the schedule $y$ has the implementation shortfall
  $\eta\int y'^2dt-\sigma\int y\,dB$. For $\lambda\ge0$ and $c=\lambda\sigma^2$ the minimiser is the
  only deterministic schedule with the smallest mean plus $\lambda$ times variance of the
  shortfall. Adapted schedules are not compared. -/)]
  MathFinLib.mean_add_mul_variance_shortfall_executionPath_le

attribute [blueprint "thm:propagator-no-arbitrage"
  (title := "Transient-impact propagator: no price manipulation iff positive semidefinite")
  (statement := /-- With linear transient price impact of decay kernel $G$, a schedule $x$ at distinct
  times $t_1, \dots, t_n$ costs, above the unaffected price, $\tfrac12 \sum_{i,j} x_i x_j\,
  G(|t_i - t_j|)$, each trade executing at the impact of the earlier trades plus half of its own
  instantaneous impact. Hence every finite schedule has nonnegative cost if and only if every
  matrix $(G(|t_i - t_j|))_{ij}$ of distinct times is positive semidefinite. Discrete times only;
  the continuous-time Bochner form is not proved. -/)]
  MathFinLib.Propagator.noPriceManipulation_iff_posSemidef

attribute [blueprint "thm:longstaff-schwartz-population"
  (title := "Population Longstaff-Schwartz convergence")
  (statement := /-- On a filtered probability space with square-integrable adapted rewards
  and a finite horizon, nested finite-dimensional regression spaces measurable at each decision
  date produce feasible stopping rules whose expected rewards converge to the Snell value,
  when their closed spans contain the exact continuation values. Regression uses all paths and
  exact population projections. Regressing the future conditional policy value gives the same
  fitted continuation as regressing its realized stopped payoff.
  Full density in each date's measurable $L^2$ space suffices. Empirical least squares,
  simulated-path convergence, and in-the-money regression remain separate obligations. -/)]
  MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure

attribute [blueprint "def:fatou-property"
  (title := "The Fatou property of a risk measure")
  (statement := /-- A risk measure $\rho$ of bounded losses has the Fatou property when
  $\rho(Y)\le\liminf_n\rho(X_n)$ for every bounded sequence $X_n\to Y$ almost surely. -/)]
  MathFinLib.HasFatouProperty

attribute [blueprint "def:ess-sup-loss"
  (title := "The essential supremum as a risk measure")
  (statement := /-- The largest level of a bounded loss that is not almost surely excluded. -/)]
  MathFinLib.essSupLoss

attribute [blueprint "thm:continuity-from-above-fails"
  (title := "On an atomless space the essential supremum is not continuous from above")
  (uses := ["def:ess-sup-loss"])
  (statement := /-- Let every event of positive probability split into two events of positive
  probability. The essential supremum is then a coherent risk measure with the Fatou property, and
  some bounded losses decrease to zero without their essential supremum tending to zero. -/)]
  MathFinLib.essSupLoss_fatou_not_continuousFromAbove

attribute [blueprint "thm:semimartingale-integral"
  (title := "The stochastic integral against a continuous semimartingale")
  (uses := ["thm:local-martingale-integral"])
  (statement := /-- Let $X=X_0+M+F$ be a continuous semimartingale on a complete filtration and
  $H$ predictable and locally bounded. The integral $\int H\,dX$ exists, is continuous and
  adapted, and is a semimartingale with parts $\int H\,dM$ and $\int H\,dF$. It does not depend on
  the decomposition (`IsSemimartingaleIntegral.ae_eq`). If $H$ is also left-continuous it is
  the limit of its left-point sums along dyadic grids, uniformly on $[0,T]$ in probability
  (`IsSemimartingaleIntegral.tendsto_measure_leftPointSum`). -/)]
  MathFinLib.IsSemimartingaleDecomposition.exists_integral

attribute [blueprint "thm:analytic-selection"
  (title := "Jankov–von Neumann: selection from an analytic set")
  (uses := ["thm:universally-measurable-section"])
  (statement := /-- Let $X$ be any measurable space, $Y$ a nonempty standard Borel space and $A
  \subseteq X\times Y$ an analytic set, that is the projection of a measurable subset of $X\times
  Y\times\mathbb R$. One universally measurable map $g:X\to Y$ satisfies $(x,g(x))\in A$ at every $x$
  in the projection of $A$. In applications $X$ carries the events up to a time, which need not
  separate points. -/)]
  MeasureTheory.IsMeasurableAnalytic.exists_selection

attribute [blueprint "def:upper-semianalytic"
  (title := "Upper semianalytic functions")
  (statement := /-- A function $f$ on a measurable space is upper semianalytic if $\{f>c\}$ is
  analytic for every $c$. The class contains the Borel functions and is closed under countable
  suprema and infima, sums, and suprema over the sections of an analytic set. Its members are
  universally measurable. A value function of a dynamic programme is of this kind and need not be
  Borel. -/)]
  MeasureTheory.IsUpperSemianalytic

attribute [blueprint "thm:robust-dynamic-programming-step"
  (title := "One step of a dynamic programme over an analytic set of laws")
  (uses := ["thm:analytic-selection", "def:upper-semianalytic"])
  (statement := /-- Let $Y$ be a nonempty standard Borel space, let $f:X\times Y\to[-\infty,\infty]$
  be upper semianalytic and let $\mathcal D\subseteq X\times\mathrm{Prob}(Y)$ be analytic. The upper
  expectation $J(x)=\sup\{\int f(x,y)\,\nu(dy):(x,\nu)\in\mathcal D\}$ is upper semianalytic
  (`IsUpperSemianalytic.upperExpectation`); an integral whose positive and negative parts are both
  infinite counts as $-\infty$. For every $\varepsilon>0$ one universally measurable map
  $x\mapsto\nu_x$ chooses an allowed law wherever there is one. Its expectation is $J(x)$ if the
  supremum is attained, at least $J(x)-\varepsilon$ if $J(x)<\infty$, and above $1/\varepsilon$ if
  $J(x)=\infty$. Bertsekas and Shreve (1978), Propositions 7.47, 7.48 and 7.50. The composition of
  such choices over several dates into one law is not part of the statement. -/)]
  MeasureTheory.exists_selection_upperExpectation

attribute [blueprint "def:entropy-projection"
  (title := "The law of least relative entropy in a set")
  (statement := /-- A measure $Q_0$ in a set $\mathcal Q$ has the least entropy relative to $R$ if
  $H(Q_0\mid R)$ is finite and at most $H(Q\mid R)$ for every $Q\in\mathcal Q$. The set need not
  consist of laws equivalent to $R$, and $Q_0$ may charge less than $R$. For the calibrated
  martingale measures of the two-date model it is their entropy minimiser
  (`isMinEntropy_calibratedMartingaleMeasures_iff`). -/)]
  MathFinLib.IsMinEntropy

attribute [blueprint "thm:entropy-projection"
  (title := "Existence and uniqueness of the law of least entropy")
  (uses := ["def:entropy-projection"])
  (statement := /-- Let $\mathcal Q$ be a convex set of probability measures, one of which has
  finite entropy relative to the finite measure $R$. Let $\mathcal Q$ contain every law that is a
  limit of its elements in the sense that the densities converge in $L^1(R)$ and the entropies are
  bounded. Then exactly one law in $\mathcal Q$ has the least entropy. The proof uses the
  compensation identity and the joint lower semicontinuity of the entropy, and no weak
  compactness. Csiszár (1975). -/)]
  MathFinLib.existsUnique_isMinEntropy_of_isEntropyClosed

attribute [blueprint "thm:csiszar-inequality"
  (title := "Csiszár's inequality for the law of least entropy")
  (uses := ["def:entropy-projection"])
  (statement := /-- If $Q_0$ has the least entropy relative to $R$ in a convex set of finite
  measures, then $H(Q\mid Q_0)+H(Q_0\mid R)\le H(Q\mid R)$ for every $Q$ in the set. So $Q_0$
  charges every event that some $Q$ of finite entropy in the set charges
  (`IsMinEntropy.absolutelyContinuous`). -/)]
  MathFinLib.IsMinEntropy.klDiv_add_klDiv_le

attribute [blueprint "thm:entropy-moment-constraints"
  (title := "Least entropy under countably many moment constraints")
  (uses := ["thm:entropy-projection", "thm:csiszar-inequality"])
  (statement := /-- Let $u_i$ be functions with all exponential moments under a probability measure
  $R$, let the finite index sets $s_n$ increase to the set of all indices, and let some law with
  $E[u_i]=0$ for all $i$ have finite entropy and the null sets of $R$. For each $n$ there is an
  exponential law with log-density $\varphi_n=d_n+\sum_{i\in s_n}c^n_iu_i$ that satisfies the
  constraints in $s_n$, and $d_n$ is its entropy. The numbers $d_n$ tend to the least entropy
  $H(Q\mid R)$ under all constraints, $e^{\varphi_n}\to dQ/dR$ in $L^1(R)$, and along a subsequence
  $\varphi_n\to\log(dQ/dR)$ almost surely. Nothing is said about the coefficients $c^n_i$. -/)]
  MathFinLib.exists_isEntropyFit_tendsto

attribute [blueprint "thm:exponential-hedge-attained"
  (title := "Finitely many hedging instruments: the optimal exponential hedge exists")
  (uses := ["def:hedged-entropic-risk", "thm:entropic-gibbs-gap", "thm:entropy-moment-constraints"])
  (statement := /-- On any probability space let the gains $G$ form a finite-dimensional space such
  that every residual loss $H-g$ has a finite $\gamma$-exponential moment, $\gamma>0$. The gains
  form a linear space, so for a bounded $H$ each gain then has all exponential moments. If one law
  equivalent to $P$, of finite entropy, prices every gain at zero and integrates $H$, then the
  entropic risk of $H-g$ attains its minimum over $g\in G$. The instruments may be redundant. It is
  the minimisation that fits an exponential law to finitely many moment constraints, with a
  liability added. -/)]
  MathFinLib.exists_isMinOn_entropicHedge

attribute [blueprint "thm:optional-section-raw-filtration"
  (title := "Optional section without the usual conditions")
  (statement := /-- Let $R$ be a finite measure and let every event of $\mathcal G_t$ be almost
  surely an event of $\mathcal F_t$. For a set $E\subseteq[0,\infty)\times\Omega$ that is optional
  for $\mathcal G_+$ and any $\delta>0$ there is a stopping time $\tau$ of $\mathcal F_+$ whose graph
  lies in $E$ almost surely, with $R(\mathrm{proj}\,E)\le R(\tau<\infty)+\delta$. No null set is added
  to $\mathcal F$, so one optional process can be compared with another under many laws at once.
  This is a known corollary of the optional section theorem under the usual conditions
  (`exists_isStoppingTime_section`). -/)]
  MathFinLib.exists_isStoppingTime_rightCont_section

attribute [blueprint "def:conditional-laws"
  (title := "Families of laws with conditional laws")
  (statement := /-- A set $\mathcal P$ of probability laws on a filtered standard Borel space, and for
  each $t$ and $\omega$ the set $\mathcal P(t,\omega)$ of the laws that are still possible, with an
  analytic graph and stable under conditioning and pasting: Assumption 2.2 of Rodrigues (2025),
  after Nutz and van Handel. No law need dominate $\mathcal P$. A conditional law is a law on the
  whole space that is carried by the paths with the given past, so laws are pasted as mixtures.
  Families of shifted laws give such a family (`ShiftedLaws.toConditionalLaws`), for a concatenation
  and a shift that satisfy five rules; the space of the continuous paths that start at zero does
  (`Concatenation.startedPath`). One law is such a family too (`ConditionalLaws.ofMeasure`). -/)]
  MathFinLib.ConditionalLaws

attribute [blueprint "def:all-martingale-laws"
  (title := "The family of all martingale laws")
  (uses := ["def:conditional-laws"])
  (statement := /-- Let $S^i$, for countably many $i$, be adapted processes on a standard Borel space
  with a filtration of countably generated $\sigma$-algebras. For every $\omega$ the values
  $S^i_t(\omega)$ are nonnegative and the path is right-continuous. The set $\mathcal P$ of all
  probability laws under which every $S^i$ is a martingale is a family with conditional laws, where
  $\mathcal P(t,\omega)$ holds the laws that know the past of $\omega$ and under which the $S^i$ are
  martingales after $t$. These are true martingales, not local ones. The value $S^i_0$ is not fixed,
  and no law need dominate $\mathcal P$. By right-continuity the martingale property is a countable
  list of equations, so the graph is analytic; by nonnegativity a paste keeps the price
  integrable. -/)]
  MathFinLib.ConditionalLaws.ofMartingale

attribute [blueprint "def:robust-snell-envelope"
  (title := "Snell envelope for a family of laws")
  (statement := /-- A process $V$ is a Snell envelope of the reward $\xi$ on $[0,T]$ for a family
  $\mathcal P$ of laws if, for every $P\in\mathcal P$ and every stopping time $\tau\le T$, $V_\tau$ is the
  essential supremum under $P$ of $E^{P'}[\xi_\rho\mid\mathcal H_\tau]$ over the stopping times
  $\rho\in[\tau,T]$ and the laws $P'\in\mathcal P$ that agree with $P$ on $\mathcal H_\tau$. -/)]
  MathFinLib.IsSnellEnvelope

attribute [blueprint "thm:robust-snell-aggregation"
  (title := "Aggregation of Snell envelopes over a nondominated family")
  (uses := ["def:conditional-laws", "def:robust-snell-envelope", "thm:optional-section-raw-filtration",
    "thm:robust-dynamic-programming-step"])
  (statement := /-- Let $\mathcal F$ be a filtration of countably generated $\sigma$-algebras on a
  standard Borel space, $\mathcal P$ a nonempty family with conditional laws and $\xi$ a reward that is
  optional for $\mathcal F_+$, integrable at each stopping time up to $T$ under each law, with
  expectations bounded above. One process $V=\max(\xi,W)$ with $W$ càdlàg is a Snell envelope of
  $\xi$ for $\mathcal P$. It is a strong supermartingale under every law, the smallest optional one
  above $\xi$, and the only optional envelope, up to $T$ and almost surely under every law. The
  supremum of $E^P[V_0]$ is the value.
  The paths of $\xi$ may be irregular. $V$ is optional for $\mathcal G_+$, where $\mathcal G_t$ is
  the universal completion of $\mathcal F_t$ with the sets that are null for every law, and it is
  also the envelope for the stopping times of $\mathcal G_+$ and the completed laws. For
  right-continuous rewards the envelope is càdlàg (`exists_isSnellEnvelope_isCadlag`). Rodrigues
  (2025), Theorem 2.3, has càdlàg rewards on the space of càdlàg paths. For rewards that are
  optional for $\mathcal F_+$ the first public written account is Zhouding Liu's (2026, preprint),
  Theorem 1.1, on the same space; the Lean proof is by axknxla, later and independent. That the theorem here contains Liu's is not proved.
  For rewards that are optional for $\mathcal G_+$ only, a second preprint of Liu states a
  counterexample. -/)]
  MathFinLib.exists_isSnellEnvelope

attribute [blueprint "thm:robust-snell-one-law-discrete"
  (title := "One law and discrete time: the library's Snell envelope")
  (uses := ["def:robust-snell-envelope", "def:snell-envelope"])
  (statement := /-- For an adapted integrable reward in discrete time and one law $P$, the backward
  recursion of `def:snell-envelope`, read in continuous time along the number of steps, is a Snell
  envelope for the family $\{P\}$. For one law in continuous time the value is the library's
  `stoppingValue` (`exists_isSnellEnvelope_of_measure`). -/)]
  MathFinLib.isSnellEnvelope_snellEnvelope

attribute [blueprint "thm:robust-american-price"
  (title := "The American prices over a nondominated family")
  (uses := ["thm:robust-snell-aggregation", "def:american-price", "def:market"])
  (statement := /-- In a market whose information is $\mathcal F_+$, let the deflated exercise values
  of an American claim satisfy the conditions of the aggregation theorem for a family $\mathcal Q$
  of laws. One process $V$ lies above the exercise values and is their Snell envelope under every
  $Q\in\mathcal Q$, and the supremum over $\mathcal Q$ of the American prices is the supremum of
  $E^Q[V_0]$. The claim may be payable on some dates only. The set of all martingale laws
  qualifies as $\mathcal Q$ if there are countably many assets and their prices are nonnegative,
  right-continuous and adapted to $\mathcal F$ (`ConditionalLaws.ofMartingale`). That a seller can hedge at this value is not part
  of the statement; Liu (2026, preprint), Theorem 1.2, states it for saturated families of
  $\sigma$-martingale measures with dominating diffusion. -/)]
  MathFinLib.Market.exists_isSnellEnvelope_exerciseValue

attribute [blueprint "def:zakai-equation-singular-control"
  (title := "Solutions of the Zakai equation with a singular control")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- A signal in a finite-dimensional space with drift $b$ and volatility $\sigma$
  is moved by a control $\nu$, an adapted right-continuous process with paths of finite variation.
  It is seen through an observation with drift $g$, which is a Brownian family $B$ under the
  reference measure. An adapted family $\zeta$ of measures, right-continuous with left limits
  against bounded continuous functions, solves the Zakai equation if $\zeta_0$ is the initial law
  moved by $\nu_0$ and if for every $C^2$ test function $\varphi$, bounded with its first two
  derivatives, almost surely for all $t\le T$,
  $\zeta_t(\varphi)=\zeta_0(\varphi)+\int_0^t\zeta_s(A_s\varphi)\,ds
  +\sum_j\int_0^t\zeta_{s-}(\varphi g_j)\,dB^j_s+C_t(\varphi)$.
  Here $C_t$ is the integral of $\zeta_{s-}(D\varphi)$ against $d\nu$ off the jump times plus the
  sum of $\zeta_{s-}(\varphi(\cdot+\Delta\nu_s)-\varphi)$ over the jump times. The jump times may
  accumulate. This is the equation of Calvia and Ferrari, here with coefficients that may depend on
  the outcome. The integrands $\zeta_{s-}(\varphi g_j)$ are assumed predictable with square
  integrable paths, which holds when $g$ does not depend on the outcome and $\zeta_{0-}$ is taken
  to be $\zeta_0$. The filter is not defined, and that it solves the equation is not proved. -/)]
  MathFinLib.IsZakaiSolution

attribute [blueprint "thm:moving-frame-finite-variation"
  (title := "A moving frame removes a path of finite variation, jumps included")
  (statement := /-- Let $a$ be a right-continuous real path of finite variation and $X$ a
  continuous complex path. Let $u$ be right-continuous with left limits and equal to $X$ plus the
  control terms $i\int u_{s-}\,da_s$ off the jump times of $a$ and
  $\sum_s u_{s-}(e^{i\Delta a_s}-1)$ over them. Then
  $e^{-ia_t}u_t=e^{-ia_t}X_t-\int_{(0,t]}X_s\,d(e^{-ia})_s$. The jump times may accumulate. -/)]
  MathFinLib.movingFrame

attribute [blueprint "thm:zakai-smoothing-estimate"
  (title := "The smoothing estimate for the Zakai equation")
  (statement := /-- Let $T_\varepsilon\mu$ be the convolution of a finite signed measure $\mu$ with
  a Gaussian density of variance $\varepsilon$, and $J^\varepsilon(\mu)$ the drift of
  $\|T_\varepsilon\zeta\|^2$ along the Zakai equation at $\zeta=\mu$. If $b$ and $\sigma$ are
  bounded and Lipschitz and $g$ is bounded and measurable, then
  $J^\varepsilon(\mu)\le M\,\|T_\varepsilon|\mu|\|^2$ for every $\varepsilon>0$. The constant $M$
  depends on the dimension, the two Lipschitz constants and the bound of $g$, and not on
  $\varepsilon$. The estimate is that of Kurtz and Xiong, as used by Calvia and Ferrari in
  Proposition 4.4. -/)]
  MathFinLib.zakaiForm_le

attribute [blueprint "thm:bounded-smoothing-has-density"
  (title := "A finite measure with bounded smoothings has a square integrable density")
  (statement := /-- Let $\zeta$ be a finite measure on a finite-dimensional space, and let the
  squared $L^2$ norms of its convolutions with Gaussian densities be at most $C$ for all variances
  $\varepsilon>0$. Then $\zeta$ has a density in $L^2$, and the squared norm of the density is the
  supremum of these numbers. -/)]
  MathFinLib.exists_nonneg_density_of_smoothEnergy_le

attribute [blueprint "thm:zakai-density-bound"
  (title := "Solutions of the Zakai equation have a density in L²")
  (uses := ["def:zakai-equation-singular-control", "thm:ito-process-by-parts-finite-variation",
    "thm:moving-frame-finite-variation", "thm:zakai-smoothing-estimate",
    "thm:bounded-smoothing-has-density"])
  (statement := /-- Let the coefficients be jointly measurable, adapted and bounded, with $b$ and
  $\sigma$ Lipschitz in space, let the control be adapted and right-continuous with paths of finite
  variation, and let the initial law have a density $p_0\in L^2$. If $\zeta$
  solves the Zakai equation with a singular control, with values in the finite measures, then for
  each $t\le T$ the measure $\zeta_t$ has almost surely a density $p_t$, and
  $E\|p_t\|^2\le\|p_0\|^2e^{Mt}$ with $M$ the constant of the smoothing estimate. The path
  $t\mapsto p_t$ in $L^2$ is not studied. -/)]
  MathFinLib.density_of_isZakaiSolution

attribute [blueprint "thm:zakai-uniqueness-singular-control"
  (title := "Zakai uniqueness under singular control")
  (uses := ["def:zakai-equation-singular-control", "thm:ito-process-by-parts-finite-variation",
    "thm:moving-frame-finite-variation", "thm:zakai-smoothing-estimate"])
  (statement := /-- Let the coefficients be jointly measurable, adapted and bounded, with $b$ and
  $\sigma$ Lipschitz in space, let the control be adapted and right-continuous with paths of finite
  variation, and let the initial law have a density in $L^2$. Then the Zakai
  equation has at most one solution with values in the finite measures: two solutions agree almost
  surely at all times of $[0,T]$. Nothing is assumed about the jump times of the control, so they
  may accumulate (MF-OP-012, the case left open by Calvia and Ferrari, whose method the proof
  follows). A jump of the control translates the solution and does not change its $L^2$ norm. The first
  public written account of this remark and of a proof is Zhouding Liu's (preprint, December 2026);
  the Lean proof is by axknxla, later and independent. That the filter is a solution is Theorem 3.4 of Calvia and Ferrari and
  is not proved here. -/)]
  MathFinLib.ae_forall_eq_of_isZakaiSolution

attribute [blueprint "def:spx-vix-potentials"
  (title := "Joint SPX/VIX calibration and its Schrödinger potentials")
  (uses := ["def:entropy-projection", "def:calibrated-martingale-measures",
    "thm:model-free-variance"])
  (statement := /-- Rates are zero, $X$ and $Y$ are the index at two dates $\tau$ apart, and $V$ is
  the VIX at the first. A law $Q$ of $(X,V,Y)$ is calibrated to the smiles if its marginals are the
  given $\mu$, $\theta$, $\nu$ and $E_Q[Y\mid X,V]=X$ and $E_Q[-\tfrac2\tau\log(Y/X)\mid X,V]=V^2$.
  Schrödinger potentials of $Q$ relative to a reference law $R$ are measurable functions with
  $\frac{dQ}{dR}=e^{\varphi}$ almost everywhere for $\mu\otimes\theta\otimes\nu$, where
  $\varphi=f(X)+g(V)+h(Y)+\Delta(X,V)(Y-X)+\Gamma(X,V)(-\tfrac2\tau\log(Y/X)-V^2)$ is the payoff of
  a portfolio of options on both smiles, the index and log contracts. Among the laws equivalent to a
  given one, the calibrated laws are the calibrated martingale measures of the two-date model that
  satisfy the constraints on $X$ and $V$ as well (`SpxVix.mem_calibratedLaws_iff_of_equiv`). -/)]
  MathFinLib.SpxVix.IsPotential

attribute [blueprint "def:spx-vix-calibrating-weights"
  (title := "A test on the smiles of SPX and VIX")
  (uses := ["def:spx-vix-potentials"])
  (statement := /-- Let $m_1$ and $m_2$ be the means of $Y$ and of $-\tfrac2\tau\log Y$ under $\nu$.
  Two bounded functions $\psi_1$, $\psi_2$ are calibrating weights of the smiles with margin
  $\delta>0$ if three things hold. The mean of $X$ is $m_1$, and the mean of $V^2$ is the price
  $-\tfrac2\tau(E[\log Y]-E[\log X])$ of the variance swap. Both $\psi_i(Y)$ have mean zero,
  $\psi_1(Y)$ has the means $1$ and $0$ against $Y$ and $-\tfrac2\tau\log Y$, and $\psi_2(Y)$ the
  means $0$ and $1$. And $1+(x-m_1)\psi_1(y)+(-\tfrac2\tau\log x+v^2-m_2)\psi_2(y)\ge\delta$ for
  almost all $(x,v,y)$ under $\mu\otimes\theta\otimes\nu$. These are conditions on the three laws.
  The left side of the last one is then the density of a calibrated law. The equal means are
  necessary for calibration (`SpxVix.forward_and_varianceSwap_of_mem`). The weights are sufficient;
  they force $X$ into a compact interval of positive numbers and $V$ to be bounded
  (`SpxVix.IsCalibratingWeight.exists_ae_mem_Icc`). This is the general form of the test in Theorem
  1.1 of Liu (2026). For compact smiles the paper takes $\psi(y)=\Sigma^{-1}(T(y)-b)$, where
  $T(Y)=(Y,-\tfrac2\tau\log Y)$ has the mean $b$ and the covariance $\Sigma$. -/)]
  MathFinLib.SpxVix.IsCalibratingWeight

attribute [blueprint "thm:separated-potentials-closed"
  (title := "Sums of separated potentials are closed under almost everywhere limits")
  (statement := /-- Let $\mu,\theta,\nu$ be s-finite, $\mu$ and $\theta$ not zero, let $T$ take values
  in a finite-dimensional space, and let no non-zero affine
  function vanish $\nu$-almost everywhere along $T$. If functions of the form
  $f(x)+g(v)+h(y)+p(x,v)(T(y)-s_1(x)-s_2(v))$ with measurable parts converge almost everywhere for
  $\mu\otimes\theta\otimes\nu$, then the limit is of this form. No bound and no integrability is
  assumed. The parts need not converge, but they do after a change that leaves each sum as it is.
  Nutz, Wiesel and Zhao, and Chen, Xu and Zhang prove such closedness for martingale
  constraints. -/)]
  MathFinLib.exists_change_tendsto_measurable

attribute [blueprint "thm:spx-vix-potentials-characterisation"
  (title := "When joint SPX/VIX calibration has Schrödinger potentials")
  (uses := ["def:spx-vix-potentials", "thm:entropy-projection", "thm:csiszar-inequality",
    "thm:entropy-moment-constraints", "thm:separated-potentials-closed"])
  (statement := /-- Let $R$ have the null sets of a product measure, and let $Q$ be the calibrated
  law of least entropy relative to $R$. Then $Q$ has measurable Schrödinger potentials if and only
  if some calibrated law of finite entropy charges every event that $\mu\otimes\theta\otimes\nu$
  charges, and if and only if $Q$ does. The step from such a law to potentials is the content; for
  $R$ equivalent to $\mu\otimes\theta\otimes\nu$ it is Lemma 2.1 of Liu (2026). The converse is
  immediate, because the density of a law with potentials is positive. The theorem does not say when
  such a law exists, and it says nothing about integrability. -/)]
  MathFinLib.SpxVix.potentials_tfae

attribute [blueprint "thm:calibration-integrable-potentials"
  (title := "Integrable potentials for three marginals and a conditional mean")
  (uses := ["def:entropy-projection", "thm:csiszar-inequality", "thm:entropy-moment-constraints"])
  (statement := /-- Calibrate $(X,V,Y)$ to three marginals and to $E[T(Y)\mid X,V]=s_1(X)+s_2(V)$ in
  a finite-dimensional space. Let $R$ have the null sets of a product measure, let
  $\mu\otimes\theta\otimes\nu$ have finite entropy relative to $R$, and let the law $Q$ of least
  entropy charge every event that $\mu\otimes\theta\otimes\nu$ charges. For values $v$ of positive
  probability let $s_1(X)+s_2(v)$ stay in a compact subset of the interior of the convex hull of the
  support of $T(Y)$, and the same with $X$ and $V$ exchanged. Then the static parts $f$, $g$, $h$ of
  all potentials are integrable, the gain of the dynamic part is integrable with conditional mean
  zero under every calibrated law of finite entropy, and $\int f\,d\mu+\int g\,d\theta+\int h\,d\nu$
  is the least entropy. If $R$ is equivalent to $\mu\otimes\theta\otimes\nu$, the potentials solve
  the dual problem. What $Q$ charges is a hypothesis on a joint law, and without it there are no
  potentials. For two marginals Nutz and Wiesel assume in the same way that some martingale coupling
  of finite entropy is equivalent to the product of the marginals. For SPX and VIX the theorem
  applies to laws of $X$ and $V$ without atoms on compact intervals of positive numbers, if $Y$
  exceeds with positive probability a level that $X$ does not exceed
  (`SpxVix.integrable_potentials`). -/)]
  MathFinLib.CalibrationProblem.integrable_potentials

attribute [blueprint "thm:potentials-optimal-exponential-hedge"
  (title := "Schrödinger potentials are the optimal portfolio for exponential utility")
  (uses := ["def:entropy-projection", "def:hedged-entropic-risk", "thm:entropic-gibbs-gap"])
  (statement := /-- Calibrate $(X,V,Y)$ to three marginals and a conditional mean, and let a
  calibrated law $Q$ of finite entropy relative to $R$ have Schrödinger potentials with integrable
  static parts and an integrable dynamic gain. Let $R$ charge nothing that
  $\mu\otimes\theta\otimes\nu$ does not charge. An investor with the view $R$ and the risk
  aversion $\gamma>0$ buys semistatic portfolios at the prices of the marginals, with integrable
  static parts and a dynamic gain that is integrable under $Q$. The least entropic
  risk is $-H(Q\mid R)/\gamma$, and $-1/\gamma$ times the potentials attains it. For a martingale
  with one quoted law this duality is due to Nutz, Wiesel and Zhao. -/)]
  MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk

attribute [blueprint "thm:schrodinger-spx-vix"
  (title := "Schrödinger calibration of SPX/VIX: integrable potentials")
  (uses := ["def:spx-vix-potentials", "def:spx-vix-calibrating-weights",
    "thm:calibration-integrable-potentials"])
  (statement := /-- Let the smiles of $X$, $V$ and $Y$ have calibrating weights. Let $R$ have the
  null sets of a product measure, and let $\mu\otimes\theta\otimes\nu$ have finite entropy relative
  to $R$. Then exactly one calibrated law has the least entropy relative to $R$, and it has
  Schrödinger potentials. For all of them $f$, $g$ and $h$ are integrable, the gain from $\Delta$
  and $\Gamma$ is integrable with conditional mean zero under every calibrated law of finite
  entropy, and the price of the portfolio is the least entropy. If $R$ is equivalent to
  $\mu\otimes\theta\otimes\nu$, the potentials solve the dual problem. All hypotheses are on the
  three smiles and on $R$. The first public written account of an answer to the question of Nutz and Wiesel
  is the preprint of Zhouding Liu (2026); the Lean proof is by axknxla, later and independent. Liu has
  Theorem 1.1 for compact smiles, and Theorem 3.1, which allows an unbounded $Y$ and has
  an exact criterion on the smiles. Both give bounded positions, for $R$ with a density between two
  positive constants. Not proved here: anything for an unbounded $X$, and that the gains of $\Delta$
  and $\Gamma$ are integrable one by one, for which Theorem 6.1 of Liu has a criterion when the VIX
  may approach zero and $X$ and $Y$ have densities. -/)]
  MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials

attribute [blueprint "thm:spx-vix-small-spread"
  (title := "Smiles of SPX and VIX with a small spread pass the test")
  (uses := ["def:spx-vix-calibrating-weights"])
  (statement := /-- Let $Y>0$ have a law $\nu$ that no two points carry, with a mean $m$ and a mean
  of $\log Y$, and let $0<\delta<1$. Let $v_0^2=\tfrac2\tau(\log m-E[\log Y])$, which is positive.
  There are $\varepsilon>0$ and $\psi_1$, $\psi_2$, which depend on $\nu$, $\tau$ and $\delta$ only,
  such that $\psi_1$, $\psi_2$ are calibrating weights with margin $\delta$ whenever $X$ has the
  mean $m$, $V^2$ has the price of the variance swap as its mean, and $|X-m|\le\varepsilon$ and
  $|V-v_0|\le\varepsilon$ almost surely. For every $\nu$ there are such laws of $X$ and $V$ with
  densities (`SpxVix.exists_smiles_for_integrable_potentials`). No value of $\varepsilon$ is
  given. Liu (2026) has the example of a uniform $Y$ on $[1,4]$. -/)]
  MathFinLib.SpxVix.exists_isCalibratingWeight

attribute [blueprint "thm:spx-vix-no-potentials"
  (title := "Smiles of SPX and VIX without Schrödinger potentials")
  (uses := ["thm:spx-vix-potentials-characterisation"])
  (statement := /-- For every $\tau$ there are smiles with densities on compact intervals of
  positive numbers such that, relative to $\mu\otimes\theta\otimes\nu$, a calibrated law of finite
  entropy exists and the one of least entropy has no potentials. The call prices fix the mean
  distance by which a calibrated law crosses a level. In the example it is zero for a level that the
  product law does cross. This is the reducibility of martingale couplings that Beiglböck and
  Juillet describe, and Nutz and Wiesel use it for two marginals. The example shows that the
  constraint on the VIX does not remove it. The smiles of $X$ and $Y$ there charge two disjoint
  intervals each. If $X$ and $V$ have compact supports and $(X,-\tfrac2\tau\log X+V^2)$ stays in
  the interior of the hull, Theorem 3.1 of Liu (2026) states an exact criterion for a calibrated law
  equivalent to $\mu\otimes\theta\otimes\nu$. For these smiles it excludes such a law, and
  potentials with bounded parts. That there are no measurable potentials is the theorem here. -/)]
  MathFinLib.SpxVix.exists_isMinEntropy_without_potentials

attribute [blueprint "thm:spx-vix-potentials-not-integrable"
  (title := "SPX/VIX potentials where h is not integrable")
  (uses := ["def:spx-vix-potentials", "thm:spx-vix-potentials-characterisation"])
  (statement := /-- For every $\tau$ there are smiles with densities, where the VIX lives on a
  compact interval of positive numbers and the index is unbounded at both dates, such that relative
  to $\mu\otimes\theta\otimes\nu$ the calibrated law of least entropy has Schrödinger potentials,
  and the option payoff $h$ is not $\nu$-integrable for any choice of them. Nothing is claimed about
  the dual problem of the example. In Theorem 6.1 of Liu (2026) something else fails: if $V$ may
  approach zero and $1/V$ has no mean, then $h$ is integrable, and the gains of $\Delta$ and of
  $\Gamma$ are not integrable one by one. -/)]
  MathFinLib.SpxVix.exists_potentials_not_integrable

attribute [blueprint "thm:levy-characterization-family"
  (title := "Lévy's characterization for a family")
  (uses := ["thm:levy-characterization", "def:brownian-family"])
  (statement := /-- Let $M^j$, $j\in J$, be continuous adapted processes from zero, for any index
  set $J$. They are a Brownian family for the filtration if and only if all $M^j$, all $(M^j_t)^2-t$
  and all products $M^iM^j$ with $i\ne j$ are local martingales. The vector of the increments after
  $s$ is then independent of the whole past at $s$, not only its components one by one. -/)]
  MathFinLib.isBrownianFamily_iff_isLocalMartingale

attribute [blueprint "def:matrix-bracket"
  (title := "Local martingales with brackets of the rate $\\sigma\\sigma^\\top$")
  (statement := /-- Continuous local martingales $M^i$ from zero with $\langle M^i,M^j\rangle_t=
  \int_0^t(\sigma\sigma^\top)_{ij}\,ds$, for a predictable matrix $\sigma$ with finitely many
  columns that is square integrable on every bounded interval of time. -/)]
  MathFinLib.FilteredIto.HasMatrixBracket

attribute [blueprint "thm:brackets-iff-ito-integrals"
  (title := "Brackets $\\int\\sigma\\sigma^\\top ds$ and Itô integrals of $\\sigma$")
  (uses := ["def:matrix-bracket", "thm:levy-characterization-family",
    "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Let the filtration contain the measurable null sets, and let the matrix
  $\sigma$, with countably many rows, be injective on column vectors at almost every time and
  outcome. Continuous adapted processes $M^i$ from zero have the brackets
  $\int(\sigma\sigma^\top)_{ij}\,ds$ if and only if $M^i=\sum_k\int\sigma_{ik}\,dB^k$ for a Brownian
  family $B$ of the same filtration with continuous paths, where $\sigma$ is predictable with
  finitely many columns and square integrable on every bounded interval of time at every outcome.
  From right to left no condition on the rank of $\sigma$ is needed
  (`hasMatrixBracket_of_isBrownianFamily`).
  -/)]
  MathFinLib.FilteredIto.hasMatrixBracket_iff_exists_brownianFamily

attribute [blueprint "thm:doob-representation"
  (title := "Doob's representation of continuous local martingales")
  (uses := ["def:matrix-bracket", "thm:levy-characterization-family",
    "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Let $M^i$ be countably many continuous local martingales from zero with brackets
  $\int(\sigma\sigma^\top)_{ij}\,ds$, for a predictable matrix $\sigma$ of any rank, with finitely
  many columns, square integrable on every bounded interval of time at every outcome. On an
  extension of the space, in which every local martingale stays one, there is a Brownian family $B$
  with $M^i=\sum_k\int\sigma_{ik}\,dB^k$. The extension is the product with a space that carries a
  Brownian family; without it there may be no Brownian motion at all, for instance if $\sigma=0$.
  -/)]
  MathFinLib.FilteredIto.HasMatrixBracket.exists_extension

attribute [blueprint "def:covariance-rate"
  (title := "The covariance rate of the prices of a market")
  (uses := ["def:market"])
  (statement := /-- The deflated prices $X^i$ of a market are continuous, and under $Q$ their
  covariations up to $T$ are $\int_0^tC_{ij}\,ds$ for a predictable matrix $C$ with integrable
  diagonal. A desk knows $C$, or an estimate of it, and no Brownian motion. -/)]
  MathFinLib.Market.HasCovarianceRate

attribute [blueprint "thm:covariance-rate-driven-by-brownian"
  (title := "Prices given by their covariance rates are driven by Brownian motions")
  (uses := ["def:covariance-rate", "def:pricing-measure", "thm:doob-representation"])
  (statement := /-- Let $Q$ be a pricing measure under which the deflated prices have the covariance
  rate $C$, let there be countably many assets and let $\sigma$ be any predictable matrix with
  finitely many columns and $\sigma\sigma^\top=C$ at every time and outcome. On an extension of the
  space $X^i_t=X^i_0+\sum_k\int_0^t\sigma_{ik}\,dB^k$ up to $T$, for independent Brownian motions
  $B^k$. If $C$ is positive semidefinite, its square root is such a $\sigma$
  (`HasCovarianceRate.exists_volatility`). -/)]
  MathFinLib.Market.HasCovarianceRate.exists_brownianFamily

attribute [blueprint "thm:basket-call-from-covariance"
  (title := "A basket call priced from the covariance matrix")
  (uses := ["thm:covariance-rate-driven-by-brownian", "def:pricing-functional"])
  (statement := /-- In a money market at the rate $r$ let the deflated prices have the constant
  covariance rate $C_0$, a matrix of any rank, and known spot prices $x$. For weights $w$ of either
  sign with $v=w^\top C_0w\,T>0$, every pricing measure for which this holds prices the call with
  strike $K$ on the basket $w$ at $m\,\Phi(m/\sqrt v)+\sqrt v\,\varphi(m/\sqrt v)$, where $m=w\cdot
  x-e^{-rT}K$. For $T>0$ the matrices $C_0$ that occur are the positive semidefinite ones
  (`HasCovarianceRate.posSemidef`, `Market.exists_hasCovarianceRate`). -/)]
  MathFinLib.Market.HasCovarianceRate.price_basketCall

attribute [blueprint "def:integral-operator"
  (title := "Integral of the locally bounded predictable processes")
  (statement := /-- An integral operator for a process $X$ is a map $H\mapsto\int H\,dX$ on the
  locally bounded predictable processes with adapted càdlàg values. It is linear, equals the
  elementary sum on simple integrands, and is continuous under dominated convergence, uniformly on
  bounded time intervals in probability. -/)]
  MathFinLib.IsIntegralOperator

attribute [blueprint "thm:local-martingale-integrator"
  (title := "Local martingales with jumps are integrators")
  (statement := /-- Let $M$ be an adapted càdlàg local martingale for a finite measure, on any
  filtration. For each $T$ there is a finite measure $\nu$ on the predictable sets with this
  property: for simple $V$ with a common bound, $\sup_{t\le T}|\int_0^t V\,dM|$ is small in
  probability as soon as $\int|V|\,d\nu$ is small. $M$ need not be locally square integrable. -/)]
  MathFinLib.isIntegrator_of_isLocalMartingale

attribute [blueprint "thm:general-semimartingale-integral"
  (title := "The stochastic integral against a semimartingale with jumps")
  (uses := ["def:integral-operator", "thm:local-martingale-integrator"])
  (statement := /-- Let $X=X_0+M+A$ with a càdlàg local martingale $M$ and an adapted càdlàg process
  $A$ of locally bounded variation, for a finite measure and a filtration complete for it. Both
  parts may jump. Then $X$ has exactly one integral of the locally bounded predictable processes, up
  to indistinguishability. It is $\int H\,dM+\int H\,dA$, where the second integral is taken along
  the paths (`IsIntegralOperator.ae_eq_add_integral`). At each time it is a stochastic integral in
  the sense of BrownianMotion (`IsIntegralOperator.isStochasticIntegral`). For a probability measure
  and a continuous $X$ it is the integral of `IsSemimartingaleDecomposition.exists_integral`
  (`IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff`). -/)]
  MathFinLib.IsSemimartingale.exists_isIntegralOperator

attribute [blueprint "thm:ito-integral-is-semimartingale-integral"
  (title := "The Itô integral is the integral against a semimartingale")
  (uses := ["def:local-ito-pathwise-square-integrable", "def:integral-operator"])
  (statement := /-- Let $B$ be a Brownian motion with continuous paths for a filtration. For a
  predictable, locally bounded $\sigma$ with $\int_0^T\sigma_s^2\,ds<\infty$ on every path, the Itô
  integral of $\sigma$, built from the isometry and localisation, is the integral $\int\sigma\,dB$
  against $B$ as a semimartingale, almost surely at all times of $[0,T]$ at once. For a complete
  filtration a predictable, locally bounded $\sigma$ has a version that satisfies the last
  condition, and one local martingale on the half-line is the Itô integral of every such version on
  every horizon (`exists_isLocalMartingale_localItoMod_ae_eq`). -/)]
  MathFinLib.IsIntegralOperator.localItoMod_ae_eq

attribute [blueprint "thm:ito-process-semimartingale"
  (title := "An Itô process is a continuous semimartingale")
  (uses := ["def:brownian-family", "def:local-ito-pathwise-square-integrable"])
  (statement := /-- Let $dX=a\,dt+\sum_j\sigma_j\,dB^j$ on $[0,T]$ for a finite Brownian family with
  continuous paths, from an initial value known at time zero, with predictable coefficients,
  $\int_0^T|a_s|\,ds<\infty$ and $\int_0^T\sigma_{j,s}^2\,ds<\infty$ almost surely, on a filtration
  that contains the null sets at time zero. Then almost surely $X$ agrees on $[0,T]$ with an initial
  value known at time zero, plus a continuous local martingale, the sum of the Itô integrals of the
  $\sigma_j$, plus a process of finite variation, the integral of $a$. -/)]
  MathFinLib.HasItoDifferential.exists_isSemimartingaleDecomposition

attribute [blueprint "thm:holding-gains-jumps"
  (title := "Gains of predictable holdings when prices jump")
  (uses := ["def:integral-operator", "thm:local-martingale-integrator", "def:market"])
  (statement := /-- Let a market have a finite law, a filtration complete for it, a local pricing law
  up to $T$ and a deflated price with càdlàg paths on $[0,T]$. The gain of a predictable locally
  bounded holding is its stochastic integral against the deflated price. It is the same under every
  finite measure with the null sets of the market, so under the law of the market and under every
  local pricing law. For a continuous price it is the gain of `Market.exists_integralGains`, which is
  built from the bracket under one local pricing law (`Market.integralGains_ae_eq_holdingGain`). The
  gains of the holdings with values in $[-1,1]$ are bounded in probability on $[0,T]$
  (`Market.exists_forall_measure_holdingGain_le`). -/)]
  MathFinLib.Market.isIntegralOperator_holdingGain

attribute [blueprint "def:quadratic-covariation"
  (title := "Quadratic covariation")
  (uses := ["def:integral-operator"])
  (statement := /-- For adapted càdlàg $X$ and $Y$ with integrals of the locally bounded predictable
  processes, $[X,Y]=XY-X_0Y_0-\int Y_-\,dX-\int X_-\,dY$. For a semimartingale with jumps this is
  the definition, and integration by parts holds by it. -/)]
  MathFinLib.covariation

attribute [blueprint "thm:quadratic-covariation"
  (title := "Quadratic covariation as the limit of products of increments")
  (uses := ["def:quadratic-covariation"])
  (statement := /-- Let the measure be finite and let $X$ and $Y$ be adapted càdlàg processes with
  integrals. Along grids of deterministic times which exhaust $[0,\infty)$ and whose steps on
  bounded intervals tend to $0$, the sums of the products of the increments of $X$ and $Y$ converge
  to $[X,Y]$, uniformly on bounded time intervals in probability. The left-point sums of $Y$ against
  $X$ converge to $\int Y_-\,dX$ in the same sense (`IsIntegralOperator.tendstoUcp_leftSum`). For a
  continuous adapted local martingale started at $0$, under a probability measure and a complete
  filtration, $[M,M]$ is the bracket (`IsLocalBracket.covariation_ae_eq`), and $[A,X]=\sum\Delta
  A\,\Delta X$ if $A$ has paths of locally bounded variation (`ae_hasSum_covariation`). -/)]
  MathFinLib.tendstoUcp_productSum

attribute [blueprint "thm:product-rule-jumps"
  (title := "The product rule for processes with jumps")
  (uses := ["def:quadratic-covariation"])
  (statement := /-- For adapted càdlàg $X$ and $Y$ with integrals, on a filtration complete for the
  finite measure, $[X,Y]$ has an integral too (`exists_isIntegralOperator_covariation`), and so has
  $XY$: $\int H\,d(XY)=\int HY_-\,dX+\int HX_-\,dY+\int H\,d[X,Y]$ for predictable locally bounded
  $H$. -/)]
  MathFinLib.IsIntegralOperator.mul

attribute [blueprint "thm:jump-integral-local-martingale"
  (title := "The integral against a local martingale with jumps is a local martingale")
  (uses := ["def:integral-operator", "def:local-martingale"])
  (statement := /-- Let the measure be finite, $M$ a càdlàg local martingale with an integral and $H$
  predictable and locally bounded. Then $\int H\,dM$ is a local martingale. $M$ may jump, and the
  filtration is any on which the integral exists. If $M$ is a square integrable martingale and $H$ is
  bounded, Itô's isometry holds at each time $T$, for the $L^2$ norms, with a finite measure on the
  predictable sets, in the proof the Doléans measure of $M^2$ up to $T$
  (`IsIntegralOperator.eLpNorm_two_eq`). -/)]
  MathFinLib.IsIntegralOperator.isLocalMartingale

attribute [blueprint "thm:burkholder-stochastic-integral"
  (title := "Burkholder's weak-type inequality for stochastic integrals")
  (uses := ["def:integral-operator"])
  (statement := /-- For a càdlàg martingale $M$ with an integral, for a finite measure, and a
  predictable $H$ with $|H|\le c$:
  $r\,P(\sup_{t\le T}|\int_0^tH\,dM|\ge r)\le 2c\,E|M_T-M_0|$ for all $r$. $M$ need not be square
  integrable and may jump. In discrete time this is Burkholder's inequality for martingale
  transforms (`mul_measure_le_martingaleTransform_le`). -/)]
  MathFinLib.IsIntegralOperator.mul_measure_supUpTo_le

attribute [blueprint "thm:no-arbitrage-jumps"
  (title := "A local pricing law excludes arbitrage when prices jump")
  (uses := ["thm:holding-gains-jumps", "thm:jump-integral-local-martingale", "def:market"])
  (statement := /-- Let a market have a finite law, a filtration complete for it and a local pricing
  law $Q$ up to $T$. Hold finitely many assets with càdlàg deflated prices in
  predictable locally bounded amounts, so that the total gain is bounded below on $[0,T]$. Then the
  total gain is a supermartingale under $Q$ (`Market.supermartingale_sum_holdingGain`), and if it is
  nonnegative at $t$ it vanishes there, almost surely. This is part of one direction only: no
  pricing law is constructed, and no free lunch with vanishing risk is not treated. -/)]
  MathFinLib.Market.no_arbitrage_sum_holdingGain

attribute [blueprint "def:path-covariation"
  (title := "The covariation of one path along grids")
  (statement := /-- A path $x$ in $\mathbb R^\iota$ has the covariation $q$ on $[0,T]$ along a
  sequence of grids if for all $i,j$ and $s\le T$ the sums of the products of the increments of
  $x_i$ and $x_j$, stopped at $s$, converge to $q_{ij}(s)$, and the $q_{ii}$ are right-continuous.
  No probability is involved. For a càdlàg path and grids whose steps tend to $0$, $q_{ii}$ is then
  increasing and $q_{ij}$ has bounded variation. -/)]
  MathFinLib.HasCovariationAlong

attribute [blueprint "thm:pathwise-ito-formula"
  (title := "Föllmer's Itô formula for one path")
  (uses := ["def:path-covariation"])
  (statement := /-- Let a càdlàg path $x$ have the covariation $q$ along grids from $0$ whose steps
  tend to $0$ and whose last dates tend to infinity, and let $x$ and its left limits stay in an open
  set $D$ up to $t$. Let $f(s,y)$ be once continuously differentiable in $s$ and twice in $y$, for
  $s\in[0,t]$ and $y\in D$. Then the sums $\sum\partial_i f(t_k,x_{t_k})(x^i_{t_{k+1}}-x^i_{t_k})$
  converge, and $f(t,x_t)-f(0,x_0)$ is their limit plus $\int_0^t\partial_s f(s,x_s)\,ds$ plus
  $\tfrac12\sum_{i,j}\int_{(0,t]}\partial_{ij}f(s,x_{s-})\,dq_{ij}$ plus the sum over the jumps of
  the remainders of Taylor's formula of second order. -/)]
  MathFinLib.HasCovariationAlong.ito_formula

attribute [blueprint "thm:ito-formula-jumps"
  (title := "Itô's formula for processes with jumps")
  (uses := ["thm:pathwise-ito-formula", "thm:quadratic-covariation", "def:integral-operator"])
  (statement := /-- Let $X_1,\dots,X_d$ be adapted càdlàg processes with integrals, for a finite
  measure and any filtration, whose covariations have integrals. Let all paths and their left limits
  stay in an open set $D$, and let $f(s,y)$ be once continuously differentiable in $s$ and twice in
  $y$, for $s\in[0,T]$ and $y\in D$. Then almost surely, for all $t\le T$ at once,
  $f(t,X_t)=f(0,X_0)+\int_0^t\partial_s f(s,X_s)\,ds+\sum_i\int\partial_i f(s,X_{s-})\,dX_i
  +\tfrac12\sum_{i,j}\int\partial_{ij}f(s,X_{s-})\,d[X_i,X_j]+\sum_{0<s\le t}R_s$ with the
  remainders $R_s$ of Taylor's formula of second order at the jumps. That the integrands are
  predictable and locally bounded is part of the result
  (`isPredictable_isLocallyBounded_comp_leftVector`). With the continuous parts of the covariations
  the remainders are those of first order (`ito_formula_cadlag_continuousPart`). For continuous
  semimartingales, on a probability space with a complete filtration, the sum is absent
  (`ito_formula_isSemimartingaleDecomposition`). -/)]
  MathFinLib.ito_formula_cadlag

attribute [blueprint "thm:ito-formula-continuous-semimartingales"
  (title := "Itô's formula for continuous semimartingales")
  (uses := ["thm:ito-formula-jumps", "thm:general-semimartingale-integral",
    "thm:quadratic-covariation"])
  (statement := /-- Let the measure be finite and the filtration complete. Let $X_1,\dots,X_d$ be
  semimartingales with continuous paths in an open set $D$, and let $f(s,y)$ be once continuously
  differentiable in $s$ and twice in $y$, for $s\in[0,T]$ and $y\in D$. Then almost surely, for all
  $t\le T$ at once, $f(t,X_t)=f(0,X_0)+\int_0^t\partial_s f(s,X_s)\,ds
  +\sum_i\int_0^t\partial_i f(s,X_s)\,dX_i
  +\tfrac12\sum_{i,j}\int_0^t\partial_{ij}f(s,X_s)\,d[X_i,X_j]$. The integrals against
  the processes are stochastic integrals, and no decomposition of the $X_i$ is chosen. For a function of space alone it is enough that almost
  all paths stay in $D$ (`ito_formula_continuous_of_ae_mem`). -/)]
  MathFinLib.ito_formula_continuous

attribute [blueprint "thm:stochastic-fubini-integrator"
  (title := "Stochastic Fubini for a general integrator")
  (uses := ["def:integral-operator"])
  (statement := /-- Let $X$ be an integrator for a finite measure and any filtration, let $\mu$ be a
  finite measure on a space of parameters, and let $H(a,\cdot)$ be bounded integrands which are
  measurable in $a$ and the predictable variable together. Let $Y_a$ be a version of
  $\int_0^tH(a,\cdot)\,dX$ which is measurable in $a$ and the scenario together and whose positive
  part is almost surely $\mu$-integrable. Then almost surely $Y$ is $\mu$-integrable and
  $\int Y_a\,\mu(da)=\int_0^t\int H(a,\cdot)\,\mu(da)\,dX$. The version $Y$ is a hypothesis, and the
  equation is for one time $t$. -/)]
  MathFinLib.IsIntegralOperator.stochFubini

attribute [blueprint "def:local-time"
  (title := "Local time of a continuous semimartingale")
  (uses := ["def:integral-operator"])
  (statement := /-- $L$ is the local time of $X$ if each $L^a$ is an adapted continuous increasing
  process from $0$, $L_t$ is measurable in the level and the scenario together, and almost surely,
  for all $t$, $(X_t-a)^+=(X_0-a)^++\int_0^t1_{X>a}\,dX+\tfrac12L^a_t$. The indicator is that of the
  open half-line, so this is the right local time. It is unique at each level up to
  indistinguishability (`IsLocalTime.ae_eq`). -/)]
  MathFinLib.IsLocalTime

attribute [blueprint "thm:local-time-exists"
  (title := "Existence of the local time")
  (uses := ["def:local-time", "thm:ito-formula-continuous-semimartingales"])
  (statement := /-- For a finite measure and a complete filtration every semimartingale with
  continuous paths has a local time $L$ for which each $L^a$ is constant on each interval on which
  $X$ avoids $a$. -/)]
  MathFinLib.IsSemimartingale.exists_isLocalTime

attribute [blueprint "thm:ito-tanaka-meyer"
  (title := "The Itô–Tanaka–Meyer formula")
  (uses := ["def:local-time", "thm:local-time-exists", "thm:stochastic-fubini-integrator"])
  (statement := /-- Let the measure be finite and the filtration complete, let $X$ be a
  semimartingale with continuous paths and the local time $L$, and let $f$ be convex on $\mathbb R$.
  Then almost surely, for all $t$,
  $f(X_t)=f(X_0)+\int_0^tf'_-(X_s)\,dX_s+\tfrac12\int L^a_t\,f''(da)$, with the left derivative $f'_-$
  and the second derivative $f''$ of $f$ as a measure. -/)]
  MathFinLib.IsLocalTime.ito_tanaka_meyer

attribute [blueprint "thm:occupation-times"
  (title := "The occupation times formula")
  (uses := ["def:local-time", "thm:ito-tanaka-meyer",
    "thm:ito-formula-continuous-semimartingales", "def:quadratic-covariation"])
  (statement := /-- With $X$ and $L$ as in the Itô–Tanaka–Meyer formula, almost surely, for all $t$
  and all measurable $g\ge0$ at once, $\int_0^tg(X_s)\,d[X,X]_s=\int g(a)L^a_t\,da$. On the left
  $[X,X]$ is a version with continuous increasing paths. -/)]
  MathFinLib.IsLocalTime.lintegral_pathMeasure_eq

attribute [blueprint "thm:semimartingale-smooth-image"
  (title := "Smooth functions of semimartingales are semimartingales")
  (uses := ["thm:ito-formula-jumps", "thm:jump-integral-local-martingale",
    "thm:general-semimartingale-integral"])
  (statement := /-- Let the measure be finite and the filtration complete. If
  finitely many semimartingales, jumps allowed, stay with their left limits in an open set $D$ and
  $f$ is twice continuously differentiable on $D$, then $f(X_1,\dots,X_d)$ is a semimartingale. The
  integral of a predictable locally bounded process against a semimartingale is one too
  (`IsIntegralOperator.isSemimartingale`). -/)]
  MathFinLib.isSemimartingale_comp

attribute [blueprint "thm:delta-hedge-jumps"
  (title := "The gain of a delta-hedged option when the price jumps")
  (uses := ["thm:ito-formula-jumps", "thm:holding-gains-jumps", "def:market"])
  (statement := /-- Let a market have a finite law, a filtration complete for it and a local pricing
  law up to $T$. Let the deflated price $S$ of an asset be càdlàg and stay with its left limits in
  an open set, and let $v(s,x)$ have continuous derivatives $\theta=\partial_s v$,
  $\delta=\partial_x v$ and $\gamma=\partial_{xx}v$ there. Then $v(t,S_t)-v(0,S_0)$ minus the gain
  of holding $\delta(s,S_{s-})$ units is $\int_0^t\theta\,ds+\tfrac12\int\gamma\,d[S,S]^c
  +\sum_{0<s\le t}[v(s,S_s)-v(s,S_{s-})-\delta(s,S_{s-})\Delta S_s]$, almost surely for all
  $t\le T$ at once. If $v$ is convex in $x$, no jump term is negative
  (`Market.theta_gamma_le_value_sub_holdingGain`). The function $v$ need not be a price. For an option
  on finitely many assets the same holds with one delta for each
  (`Market.value_sub_sum_holdingGain_ae_eq`). -/)]
  MathFinLib.Market.value_sub_holdingGain_ae_eq

attribute [blueprint "def:stochastic-exponential"
  (title := "Stochastic exponential of a process with jumps")
  (uses := ["def:integral-operator", "def:quadratic-covariation"])
  (statement := /-- For a process $X$ with an integral of the locally bounded predictable processes,
  $\mathcal E(X)_t=\exp\big(X_t-X_0-\tfrac12[X,X]^c_t\big)\prod_{0<s\le t}(1+\Delta X_s)
  e^{-\Delta X_s}$, where $[X,X]^c$ is the quadratic variation without the jumps. For an adapted
  càdlàg $X$ and a finite measure the product converges absolutely, almost surely
  (`ae_summable_stochasticExp`). -/)]
  MathFinLib.stochasticExp

attribute [blueprint "thm:stochastic-exponential-equation"
  (title := "The stochastic exponential solves dZ = Z₋ dX, and nothing else does")
  (uses := ["def:stochastic-exponential", "thm:product-rule-jumps", "thm:ito-formula-jumps"])
  (statement := /-- Let $X$ be adapted and càdlàg with an integral, for a finite measure and a
  filtration complete for it. An adapted càdlàg $Z$ satisfies $Z_t=Z_0+\int_0^tZ_-\,dX$ for all $t$,
  almost surely, if and only if $Z=Z_0\,\mathcal E(X)$, up to indistinguishability. The jumps of $X$
  are arbitrary. Hence $\mathcal E(X)\,\mathcal E(Y)=\mathcal E(X+Y+[X,Y])$ (Yor,
  `stochasticExp_mul_ae_eq`), and every adapted càdlàg process indistinguishable from
  $Z_0\,\mathcal E(X)$ is a local martingale if $X$ is one
  (`isLocalMartingale_of_eq_mul_stochasticExp`). -/)]
  MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp

attribute [blueprint "thm:stochastic-logarithm"
  (title := "The stochastic logarithm")
  (uses := ["thm:stochastic-exponential-equation"])
  (statement := /-- Let $S$ be adapted and càdlàg with an integral, for a finite measure and a
  filtration complete for it, and let almost surely neither the path of $S$ nor its left limits
  vanish. Then $1/S_-$ is locally bounded, and an adapted càdlàg $Y$ with an integral satisfies
  $S=S_0\,\mathcal E(Y)$ if and only if $Y-Y_0=\int dS/S_-$. -/)]
  MathFinLib.eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog

attribute [blueprint "def:jump-diffusion-drivers"
  (title := "The drivers of a jump-diffusion")
  (uses := ["def:brownian-motion", "def:poisson-process", "def:jump-diffusion-log-return"])
  (statement := /-- A Brownian motion $W$ with continuous paths, a Poisson process $N$ of rate
  $\Lambda$ and log-jump sizes $J_0,J_1,\dots$ for one filtration, which knows $W_t$, $N_t$ and the
  first $N_t$ sizes at time $t$. For $s<t$ the increments of $W$ and $N$ over $(s,t]$ and the sizes
  after the first $N_s$ are independent of the past and have the law of the canonical model.
  They exist for every $\Lambda$ and every law of the sizes (`exists_jumpDiffusionDrivers`). The
  process $bt+\sigma W_t+\sum_{i<N_t}J_i$ is then a jump-diffusion in the sense of
  \ref{thm:merton-risk-neutral-drift}, and at each date $T>0$ the drivers give the one-date model
  (`JumpDiffusionDrivers.jumpDiffusionHyp`). -/)]
  MathFinLib.JumpDiffusionDrivers

attribute [blueprint "thm:jump-diffusion-price-equation"
  (title := "The price of a jump-diffusion solves dS = S₋ dX")
  (uses := ["def:jump-diffusion-drivers", "thm:stochastic-exponential-equation",
    "thm:merton-risk-neutral-drift"])
  (statement := /-- For drivers on a filtration complete for the measure let
  $X_t=(r-k)t+\sigma W_t+\sum_{i<N_t}(e^{J_i}-1)$ and
  $S_t=S_0\exp\big((r-\sigma^2/2)t-kt+\sigma W_t+\sum_{i<N_t}J_i\big)$. Then
  $S_t=S_0+\int_0^tS_-\,dX$ for all $t$, almost surely. If $S_0\ne0$ and $e^J$ is integrable, the
  discounted price is a martingale if and only if $k=\Lambda(E[e^J]-1)$
  (`JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff`). -/)]
  MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral

attribute [blueprint "thm:ito-levy-formula"
  (title := "Itô–Lévy formula for jumps of finite variation")
  (uses := ["thm:ito-formula-jumps", "thm:general-semimartingale-integral", "def:brownian-motion"])
  (statement := /-- Let $W$ be a Brownian motion with continuous paths for a complete filtration,
  and let $m$ be a random measure on times and marks which is almost surely a sum of unit masses at
  different times and has the intensity $ds\otimes\nu$ for the filtration, $\nu$ $\sigma$-finite.
  Let $X_t=X_0+\int_0^tb\,ds+\int_0^t\sigma\,dW+\int_0^t\!\int\gamma\,dm$ be adapted and càdlàg
  with predictable coefficients, $b$ and $\sigma$ locally bounded and $\gamma$ integrable against
  $m$ over bounded times: the jumps have finite variation and are not compensated. Let $f$ be twice
  continuously differentiable on an open set which $X$ and its left limits do not leave, and let
  $\int_0^t\!\int|f(X_s+\gamma)-f(X_s)|\,d\nu\,ds$ be finite for all $t$, almost surely. Then
  almost surely, for all $t$, $f(X_t)-f(X_0)$ is
  $\int_0^tA_sf(X_s)\,ds+\int_0^tf'(X_{s-})\sigma\,dW$ plus the compensated integral of
  $f(X_{s-}+\gamma)-f(X_{s-})$, with
  $A_sf(x)=bf'(x)+\tfrac12\sigma^2f''(x)+\int[f(x+\gamma)-f(x)]\,d\nu$. If moreover
  $E\int_0^t(f'(X_s)\sigma_s)^2ds$ and $E\int_0^t\!\int|f(X_s+\gamma)-f(X_s)|\,d\nu\,ds$ are finite
  for all $t$, then $f(X_t)-f(X_0)-\int_0^tA_sf(X_s)\,ds$ is a martingale
  (`IsItoLevyProcess.martingale`), and Dynkin's formula holds if $f(X_0)$ and the time integral are
  integrable (`IsItoLevyProcess.dynkin_formula`). The
  jump-diffusions of \ref{def:jump-diffusion-drivers} with random coefficients are an example
  (`JumpDiffusionDrivers.isItoLevyProcess`). For a Poisson random measure on standard Borel marks
  such processes with constant $b$ and $\sigma$ exist for every $\sigma$-finite $\nu$ and every
  $\gamma$ which depends on the mark alone, with $\int\min(|\gamma|,1)\,d\nu$ finite
  (`exists_isItoLevyProcess_poissonRandomMeasure`). The continuous part
  $X-\int\!\int\gamma\,dm$ has a version with the Itô differential $b\,dt+\sigma\,dW$
  (`IsItoLevyProcess.exists_hasItoDifferential`). -/)]
  MathFinLib.IsItoLevyProcess.ito_levy_formula

attribute [blueprint "thm:jump-ruin-probability"
  (title := "The probability that no jump ruins a position")
  (uses := ["def:jump-diffusion-drivers", "def:stochastic-exponential"])
  (statement := /-- For drivers on a filtration complete for the measure and a measurable $f$ let
  $X_t=bt+\sigma W_t+\sum_{i<N_t}f(J_i)$. Then $P(\mathcal E(X)_t>0\text{ for all }t\le T)
  =\exp(-\Lambda T\,\nu\{f\le-1\})$, and $\mathcal E(X)$ is $0$ or less at some time up to $T$ with
  the complementary probability (`JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos`). For
  $f(x)=\ell(e^x-1)$ these are the probabilities that a position with constant leverage $\ell$
  survives until $T$ and that it is ruined. -/)]
  MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos

attribute [blueprint "def:emery-topology"
  (title := "Convergence in the semimartingale topology")
  (uses := ["def:integral-operator"])
  (statement := /-- Processes $Y_n$ converge to $Y$ in the semimartingale topology of Émery if
  $|Y_n(0)-Y(0)|\to0$ in probability and, for each $T$ and $\varepsilon>0$, the probability that
  $\sup_{t\le T}|\int_0^tV\,d(Y_n-Y)|$ reaches $\varepsilon$ tends to $0$ uniformly over the simple
  predictable $V$ with $|V|\le1$. For a finite measure and adapted right-continuous processes this
  is convergence for Émery's distance (`tendstoEmery_iff_tendsto_emeryEDist`). It implies uniform
  convergence on bounded time intervals in probability. -/)]
  MathFinLib.TendstoEmery

attribute [blueprint "thm:emery-complete"
  (title := "The integrators are complete in the semimartingale topology")
  (uses := ["def:emery-topology", "thm:general-semimartingale-integral"])
  (statement := /-- Let the filtration be complete for the measure. A sequence of integrators, that
  is, of adapted càdlàg processes with a control measure on each $[0,T]$, which is Cauchy in the
  semimartingale topology has a limit, and the limit is an integrator. Under the usual conditions
  the integrators are the semimartingales (\ref{thm:bichteler-dellacherie}). -/)]
  MathFinLib.exists_isIntegrator_tendstoEmery_of_cauchy

attribute [blueprint "def:stochastic-integral-general"
  (title := "The vector stochastic integral of integrands that are not locally bounded")
  (uses := ["def:emery-topology", "thm:general-semimartingale-integral"])
  (statement := /-- Let $S_1,\dots,S_d$ be integrators and $H_1,\dots,H_d$ predictable. An adapted
  càdlàg process $Y$ is the vector integral $\int H\,dS$ if the integrals $\sum_i\int H_i\mathbf
  1_{\{|H_j|\le n\ \forall j\}}\,dS_i$ of the truncations converge to $Y$ in the semimartingale
  topology. The components $\int H_i\,dS_i$ need not exist one by one
  (`exists_isVectorIntegrable_not_component`). For a finite measure and a complete filtration, $Y$
  is this integral if and only if it is an integrator from $0$ with
  $\int\varphi\,dY=\sum_i\int\varphi H_i\,dS_i$ for all bounded predictable $\varphi$ for which the
  $\varphi H_i$ are bounded (`isVectorIntegral_iff_forall`). It is linear in $H$, associative, and
  the same under an equivalent finite measure (`isVectorIntegral_iff_of_absolutelyContinuous`). -/)]
  MathFinLib.IsVectorIntegral

attribute [blueprint "thm:integrability-continuous-semimartingale"
  (title := "Integrability against a continuous semimartingale")
  (uses := ["def:stochastic-integral-general", "thm:semimartingale-integral"])
  (statement := /-- Let $X=X_0+M+F$ with $X_0$ known at time $0$, a continuous local martingale $M$
  from $0$, its bracket $A$, and a continuous adapted $F$ of finite variation from $0$, on a
  probability space with a complete filtration. A predictable $K$ is integrable against $X$, in the
  sense of \ref{def:stochastic-integral-general}, if and only if almost surely
  $\int_0^TK^2\,dA<\infty$ and $\int_0^T|K|\,|dF|<\infty$ for all $T$. -/)]
  MathFinLib.IsSemimartingaleDecomposition.isVectorIntegrable_iff

attribute [blueprint "thm:vector-integral-closed"
  (title := "The integrals against a vector of semimartingales are closed (Mémin, Jacod)")
  (uses := ["def:stochastic-integral-general", "thm:emery-complete"])
  (statement := /-- Let the measure be finite, the filtration complete and $S_1,\dots,S_d$
  integrators. If vector integrals $\int H^n\,dS$ tend to an adapted càdlàg process $Y$ in the
  semimartingale topology, then $Y=\int H\,dS$ for an integrable predictable $H$. A subsequence of
  integrands $G^n$ with the same integrals as the $H^n$ converges to $H$ at every time and in every
  state (`exists_isVectorIntegral_tendsto_of_tendstoEmery`). -/)]
  MathFinLib.exists_isVectorIntegral_of_tendstoEmery

attribute [blueprint "thm:martingale-integrals-closed"
  (title := "Integrals which are martingales are closed in $L^1$")
  (uses := ["def:stochastic-integral-general", "thm:vector-integral-closed"])
  (statement := /-- Let finitely many processes $S^i$ be integrators for a finite measure and a
  complete filtration. If the integrals $Y_n=\int H^n\,dS$ are martingales on $[0,T]$ and
  $Y_n(T)\to f$ in $L^1$, then $f=Y(T)$ almost surely for an integral $Y=\int H\,dS$ which is a
  martingale on $[0,T]$. -/)]
  MathFinLib.exists_isVectorIntegral_martingale_min_of_tendsto

attribute [blueprint "thm:bichteler-dellacherie"
  (title := "Bichteler–Dellacherie: integrators are semimartingales")
  (uses := ["thm:local-martingale-integrator", "thm:semimartingale-smooth-image"])
  (statement := /-- Let $P$ be a finite measure and let the filtration be right-continuous and
  complete for $P$. An adapted càdlàg process $X$ is a semimartingale if and only if for each $T$
  the elementary integrals $\int_0^TV\,dX$ of the simple predictable $V$ with deterministic times
  and $|V|\le1$ are bounded in probability. So the integrators are the semimartingales
  (`isIntegrator_iff_isSemimartingale`). Every càdlàg quasimartingale is a semimartingale (Rao,
  `isSemimartingale_of_isRealQuasimartingale`), in particular every càdlàg submartingale and
  supermartingale. -/)]
  MathFinLib.isSemimartingale_iff_bounded_in_probability

attribute [blueprint "def:compensator"
  (title := "Predictable compensator")
  (uses := ["def:local-martingale"])
  (statement := /-- A predictable càdlàg process $B$ of finite variation from $0$ is a compensator
  of $A$ if $A-B$ is a local martingale. For a finite measure and a complete filtration it is unique
  up to indistinguishability (`IsCompensator.ae_eq`), because a predictable càdlàg local martingale
  of finite variation from $0$ vanishes
  (`ae_eq_zero_of_isLocalMartingale_of_isStronglyPredictable`). -/)]
  MathFinLib.IsCompensator

attribute [blueprint "thm:compensator"
  (title := "Existence of the predictable compensator")
  (uses := ["def:compensator", "thm:finite-variation-local-martingale",
    "thm:stochastic-exponential-equation"])
  (statement := /-- Let the measure be finite and let the filtration satisfy the usual conditions.
  An adapted càdlàg process $A$ of finite variation from $0$ has a compensator if and only if along
  a localising sequence $\sup_{s\le t}|A_s|$ has an integrable bound for each $t$. For increasing
  $A$ a predictable increasing $B$ is the compensator if and only if
  $E\int_{(0,T]}H\,dA=E\int_{(0,T]}H\,dB$ for all $T$ and all predictable $H\ge0$, that is, if both
  have the same Doléans measures (`isCompensator_iff_doleans_eq`). -/)]
  MathFinLib.IsCadlagFiniteVariation.exists_isCompensator_iff

attribute [blueprint "thm:jump-compensator"
  (title := "The compensator of a jump integral")
  (uses := ["def:compensator", "def:poisson-random-measure"])
  (statement := /-- Let the measure be finite and the filtration complete for it, and let the random
  measure $m$ have the intensity $dt\otimes\nu$. For a predictable $G$ which is almost surely
  integrable against $dt\otimes\nu$ over bounded times, $\int_0^t\!\int G\,d\nu\,ds$ is the
  predictable compensator of $\int_{(0,t]}\!\int G\,dm$, up to versions. If $\nu(K)<\infty$, then
  $t\,\nu(K)$ is the compensator of $m((0,t]\times K)$
  (`HasJumpIntensity.exists_isCompensator_count`). -/)]
  MathFinLib.HasJumpIntensity.exists_isCompensator

attribute [blueprint "thm:special-semimartingale"
  (title := "Special semimartingales and their canonical decomposition")
  (uses := ["thm:compensator", "thm:general-semimartingale-integral"])
  (statement := /-- Let the measure be finite and let the filtration satisfy the usual conditions. A
  process is $X_0+M+A$ with $X_0$ known at time $0$, an adapted càdlàg local martingale $M$ and a
  predictable càdlàg process $A$ of finite variation, both from $0$, if and only if it is a
  semimartingale whose jumps are locally dominated. The decomposition is unique up to
  indistinguishability (`IsCanonicalDecomposition.ae_eq`). If $X$ is locally bounded, so are $M$ and
  the total variation of $A$ (`IsCanonicalDecomposition.isLocallyBounded`). The integral of a
  locally bounded predictable process decomposes into the integrals against $M$ and $A$
  (`IsCanonicalDecomposition.integral`). -/)]
  MathFinLib.isSpecialSemimartingale_iff

attribute [blueprint "thm:semimartingale-equation"
  (title := "Stochastic differential equations driven by semimartingales")
  (uses := ["def:integral-operator", "thm:general-semimartingale-integral",
    "thm:special-semimartingale"])
  (statement := /-- Let the measure be finite and the filtration complete for it. Let
  $Z_1,\dots,Z_m$ be integrators, for example semimartingales, and $J_1,\dots,J_d$ adapted càdlàg
  processes. Let $F$ map $d$-tuples of adapted càdlàg processes to adapted càdlàg processes
  $F_{ik}(X)$ with $|F_{ik}(X)_t-F_{ik}(Y)_t|\le K_t\sup_{s\le t}\max_j|X^j_s-Y^j_s|$ for all $t$,
  almost surely, where $K$ is adapted, finite and nondecreasing in $t$. Then
  $X^i=J_i+\sum_k\int F_{ik}(X)_-\,dZ_k$ for $i\le d$ has an adapted càdlàg solution on
  $[0,\infty)$, and it is unique up to indistinguishability
  (`IsSemimartingaleEquationSolution.ae_eq`). The component $X^i$ is an integrator if and only if
  $J_i$ is (`IsSemimartingaleEquationSolution.isIntegrator_iff`). Coefficients $f(t,\omega,X_t)$
  with $f$ adapted and càdlàg in $t$ and Lipschitz in the state with such a constant are of this
  kind (`isFunctionalLipschitz_of_lipschitz`). For one unknown, $J=X_0$ and $F(X)=X$ the solution is
  $X_0\,\mathcal E(Z)$ (`isSemimartingaleEquationSolution_iff_eq_mul_stochasticExp`). -/)]
  MathFinLib.exists_isSemimartingaleEquationSolution

attribute [blueprint "thm:semimartingale-equation-stability"
  (title := "Stability of equations driven by semimartingales")
  (uses := ["thm:semimartingale-equation", "def:emery-topology"])
  (statement := /-- Let the measure be finite and the filtration complete for it. Let $X$ solve the
  equation of \ref{thm:semimartingale-equation} with integrators $Z_k$, processes $J_i$ and
  coefficients which are adapted and càdlàg along $X$, and let $X_n$ solve it with integrators
  $Z^n_k$, processes $J^n_i$ and Lipschitz coefficients $F^n$ with one constant $K$ for all $n$. Let
  $J^n_i\to J_i$ and $F^n_{ik}(X)\to F_{ik}(X)$ uniformly on bounded intervals in probability and
  $Z^n_k\to Z_k$ in the semimartingale topology. Then $X^i_n\to X^i$ uniformly on bounded intervals
  in probability. If $J^n_i\to J_i$ in the semimartingale topology, then $X^i_n\to X^i$ in it
  (`IsSemimartingaleEquationSolution.tendstoEmery`). -/)]
  MathFinLib.IsSemimartingaleEquationSolution.tendstoUcp

attribute [blueprint "def:sigma-martingale"
  (title := "σ-martingales")
  (uses := ["def:integral-operator", "def:local-martingale"])
  (statement := /-- An integrator $X$ is a σ-martingale if $\int\varphi\,dX$ is a local martingale
  for some bounded predictable $\varphi>0$. For a finite measure and a complete filtration every
  càdlàg adapted local martingale is one, and the converse is false
  (`exists_isSigmaMartingale_not_isLocalMartingale`). -/)]
  MathFinLib.IsSigmaMartingale

attribute [blueprint "thm:ansel-stricker"
  (title := "Admissible gains are supermartingales (Ansel–Stricker)")
  (uses := ["def:sigma-martingale", "def:stochastic-integral-general"])
  (statement := /-- Let $S_1,\dots,S_d$ be σ-martingales, for example local martingales with jumps,
  for a finite measure and a complete filtration. If the gain $\int H\,dS$ of a predictable
  integrable $H$ has an integrable lower bound on each $[0,T]$, it is a local martingale
  (`IsVectorIntegral.isLocalMartingale_of_le`) and a supermartingale. -/)]
  MathFinLib.IsVectorIntegral.supermartingale_of_le

attribute [blueprint "thm:wealth-processes-emery"
  (title := "Wealth processes with a maximal limit converge in the semimartingale topology")
  (uses := ["def:emery-topology", "thm:emery-complete"])
  (statement := /-- Let the measure be finite and the filtration complete. Let $\mathcal X$ be a
  convex and fork convex set of adapted càdlàg processes which start from $1$, are nonnegative on
  $[0,T]$ and include the constant $1$, with final values bounded in probability. If final values
  $X_n(T)$ of processes in $\mathcal X$ tend in probability to an asymptotically maximal $\xi$, then
  the $X_n$ stopped at $T$ converge in the semimartingale topology to an adapted càdlàg process with
  the value $\xi$ at $T$. The sequence itself converges: one does not pass to convex combinations of
  its tail. -/)]
  MathFinLib.IsWealthProcessSet.exists_tendstoEmery

attribute [blueprint "thm:delbaen-schachermayer"
  (title := "Delbaen–Schachermayer: no free lunch with vanishing risk")
  (uses := ["thm:continuous-nflvr", "thm:wealth-processes-emery", "thm:vector-integral-closed",
    "thm:ansel-stricker", "thm:no-arbitrage-jumps"])
  (statement := /-- Let the prices of finitely many assets be integrators, for example
  semimartingales, locally bounded and possibly with jumps, on a probability space with a complete
  filtration. Some equivalent probability makes the increments of each price from time $0$, stopped
  at $T$, a local martingale if and only if there is no free lunch with vanishing risk for the final
  gains of admissible strategies: predictable vectors, integrable in the sense of
  \ref{def:stochastic-integral-general}, whose gain stays above a constant on $[0,T]$. Without local
  boundedness the same holds with the laws under which each admissible gain has a mean of at most
  $0$ (`separatingLaws_nonempty_iff_noFreeLunchVanishingRisk`). The set of superhedged claims is
  then closed under almost sure limits with a common lower bound (`isFatouClosed_admissibleGains`).
  Continuous prices satisfy the condition of \ref{thm:continuous-nflvr} if and only if they are
  integrators and satisfy this one
  (`Market.noFreeLunchVanishingRisk_admissibleGains_iff_continuousGains`). -/)]
  MathFinLib.localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk

attribute [blueprint "thm:jump-superhedging"
  (title := "Superhedging duality for prices with jumps")
  (uses := ["thm:delbaen-schachermayer", "thm:integrable-superhedging"])
  (statement := /-- In the setting of \ref{thm:delbaen-schachermayer} let there be an equivalent
  local martingale law. A claim bounded below is dominated by the capital $a$ and an admissible gain
  on $[0,T]$ if and only if its mean is at most $a$ under every equivalent local martingale law. If
  there is such an $a$, there is a least one (`exists_isLeast_superhedge_admissibleGains`). -/)]
  MathFinLib.exists_le_add_admissibleGain_iff

attribute [blueprint "thm:delbaen-schachermayer-sigma"
  (title := "Delbaen–Schachermayer for prices with unbounded jumps")
  (uses := ["thm:delbaen-schachermayer", "def:sigma-martingale", "thm:ansel-stricker",
    "thm:dmw-multi-asset", "thm:special-semimartingale", "thm:compensator",
    "def:stochastic-exponential"])
  (statement := /-- Let the prices of finitely many assets be integrators, with jumps of any size,
  on a probability space with a complete filtration. If the filtration is right-continuous, the
  integrators are the semimartingales. Some equivalent probability makes every price stopped at $T$
  a σ-martingale if and only if there is no free lunch with vanishing risk for the final gains of
  admissible strategies on $[0,T]$, as in \ref{thm:delbaen-schachermayer}. For each equivalent
  probability $Q$ under which every admissible gain has a mean of at most $0$, and each
  $\varepsilon>0$, there is such a law with a density $\zeta$ with respect to $Q$ and
  $E_Q|\zeta-1|\le\varepsilon$. The density is known at $T$ if the filtration is right-continuous
  (`exists_mem_sigmaMartingaleLaws_near`), and otherwise at each time after $T$
  (`exists_mem_sigmaMartingaleLaws_near_rightCont`). These laws are a convex set
  (`convex_sigmaMartingaleLaws`). -/)]
  MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk

attribute [blueprint "thm:unbounded-jump-superhedging"
  (title := "Superhedging duality for prices with unbounded jumps")
  (uses := ["thm:delbaen-schachermayer-sigma", "thm:jump-superhedging"])
  (statement := /-- In the setting of \ref{thm:delbaen-schachermayer-sigma} let there be an
  equivalent σ-martingale law for the prices stopped at $T$. A claim bounded below is dominated by
  the capital $a$ and an admissible gain on $[0,T]$ if and only if under every equivalent
  σ-martingale law it has a mean, and the mean is at most $a$. -/)]
  MathFinLib.exists_le_add_admissibleGain_iff_sigmaMartingaleLaws

attribute [blueprint "def:density-process"
  (title := "The density process of a change of measure")
  (uses := ["def:local-martingale"])
  (statement := /-- Let $P$, $Q$ be measures on a space with a filtration $(\mathcal F_t)$. An
  adapted càdlàg process $Z$, almost surely nonnegative at each time, is the density process of $Q$
  with respect to $P$ if $Z_t$ is a density of $Q$ on $\mathcal F_t$ for every $t$. Let $P$ and $Q$
  be finite. The density process is unique up to indistinguishability (`IsDensityProcess.ae_eq`),
  and for $Q\ll P$ and the usual conditions it exists (`exists_isDensityProcess`). An adapted $Y$ is
  a martingale for $Q$ if and only if $YZ$ is one for $P$ (`IsDensityProcess.martingale_iff`), and
  for equivalent measures the same holds for local martingales with càdlàg paths
  (`IsDensityProcess.isLocalMartingale_iff`). For $Q$ almost every path of $Z$ stays above a
  positive number (`IsDensityProcess.ae_exists_pos_forall_le`). -/)]
  MathFinLib.IsDensityProcess

attribute [blueprint "thm:girsanov-semimartingale"
  (title := "The theorem of Girsanov and Meyer")
  (uses := ["def:density-process", "thm:compensator", "thm:quadratic-covariation"])
  (statement := /-- Let $P$ and $Q\ll P$ be finite measures, let the filtration satisfy the usual
  conditions for $P$, let $Z$ be the density process and $M$ an adapted càdlàg local martingale for
  $P$. Let $U$ be the jump of $M$ at the time at which $Z$ jumps to zero, and $C$ its compensator
  for $P$, which exists (`IsDensityProcess.exists_isCompensator_jump_zero`). Every adapted càdlàg
  process which equals $M-\int Z^{-1}\,d[M,Z]+C$ for $Q$-almost every path is a local martingale
  for $Q$. If $1/Z$, with $1/0=0$, is bounded on bounded time intervals along $P$-almost every path,
  the process itself is one (`IsDensityProcess.isLocalMartingale_sub_integral_inv_add`). That such a
  version exists without the bound is not proved: the filtration is complete for $P$ and not for
  $Q$. For equivalent measures the bound holds and $C$ is absent
  (`IsDensityProcess.isLocalMartingale_sub_integral_inv`). If $[M,Z]$ has a compensator $D$, the
  same holds for $M-\int Z_-^{-1}\,dD$
  (`IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_compensator`,
  `IsDensityProcess.isLocalMartingale_sub_integral_inv_leftProcess`). -/)]
  MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add

attribute [blueprint "thm:girsanov-canonical-decomposition"
  (title := "The canonical decomposition after a change of measure")
  (uses := ["thm:special-semimartingale", "def:stochastic-exponential", "def:density-process"])
  (statement := /-- Let $P$ and $Q$ be equivalent finite measures, let the filtration satisfy the
  usual conditions, and let $Z=Z_0\,\mathcal E(L)$ be the density process; such an $L$ exists and is
  a local martingale for $P$ (`IsDensityProcess.exists_eq_mul_stochasticExp`). An adapted càdlàg $X$
  with an integral is a local martingale for $Q$ if and only if $X+[X,L]$ is one for $P$
  (`IsDensityProcess.isLocalMartingale_iff_add_covariation`). If $X=X_0+M+A$ is the canonical
  decomposition for $P$ and $C$ the compensator of $[M,L]$, then $X=X_0+(M-C)+(A+C)$ is the one for
  $Q$. For a Brownian motion $M$ and $L=L_0-\int\theta\,dM$ this is Girsanov's theorem
  (`IsDensityProcess.isFilteredPreBrownian_add_integral`). -/)]
  MathFinLib.IsDensityProcess.isCanonicalDecomposition_of_isCompensator

attribute [blueprint "thm:predictable-density"
  (title := "The predictable density of a process of finite variation")
  (uses := ["thm:compensator"])
  (statement := /-- Let the measure be finite and let the filtration satisfy the usual conditions.
  Let $A$ be càdlàg, predictable and of finite variation from $0$, and let $B$ be càdlàg,
  predictable and increasing from $0$. Then $dA\ll dB$ along almost every path if and only if
  there is a predictable $H$ with $A_T=\int_{(0,T]}H\,dB$ and $|dA|=|H|\,dB$ on $(0,T]$ for all
  $T$, almost surely. If $A$ is increasing and $dA\le c\,dB$ on $(0,T]$, then $dA=H\,dB$ there for
  a predictable $H$ with values in $[0,c]$ (`IsCadlagIncreasing.exists_density_of_le`). -/)]
  MathFinLib.IsCadlagFiniteVariation.absolutelyContinuous_iff_exists_density

attribute [blueprint "thm:market-price-of-risk-jumps"
  (title := "The market price of risk with jumps")
  (uses := ["thm:girsanov-canonical-decomposition", "thm:predictable-density",
    "def:predictable-bracket"])
  (statement := /-- Let $P$ and $Q$ be equivalent finite measures, let the filtration satisfy the
  usual conditions, let $Z=Z_0\,\mathcal E(L)$ be the density process and $S=S_0+M+A$ a price with
  its canonical decomposition for $P$. Then $S$ is a local martingale for $Q$ if and only if $-A$ is
  the predictable bracket $\langle M,L\rangle$
  (`IsDensityProcess.isLocalMartingale_iff_isPredictableBracket_neg`). So if the bracket exists, the
  condition is $A=-\langle M,L\rangle$ almost surely. For $L=L_0-\int H\,dM$ with a predictable
  locally bounded $H$ and an existing $\langle M,M\rangle$ this
  says $A=\int H\,d\langle M,M\rangle$ (`IsDensityProcess.isLocalMartingale_iff_ae_eq_integral`). If
  $S$ is continuous and a local martingale for $Q$, then there is a predictable $H$ with
  $A=\int H\,d[M,M]$ and $\int_0^TH^2\,d[M,M]<\infty$ for all $T$, almost surely
  (`exists_eq_integral_of_isLocalMartingale_of_continuous`). -/)]
  MathFinLib.IsDensityProcess.isLocalMartingale_iff_ae_eq_neg

attribute [blueprint "thm:jump-risk-premium"
  (title := "The premium for jump risk in a jump-diffusion")
  (uses := ["def:jump-diffusion-drivers", "thm:jump-diffusion-price-equation",
    "thm:girsanov-canonical-decomposition", "def:pricing-measure"])
  (statement := /-- For drivers on a complete filtration, a number $\theta$ and a measurable
  $\varphi>-1$ with $\int\varphi\,d\nu$ finite let
  $Z_t=\exp(-(\Lambda\int\varphi\,d\nu+\theta^2/2)t-\theta W_t)\prod_{i<N_t}(1+\varphi(J_i))$, and
  let $Q$ have the density $Z_T$ for a $T>0$. Let $\int e^x(1+\varphi)\,d\nu$ be finite and
  $S_0\ne0$. Then $Q$ is a pricing measure up to $T$ for the stock with the returns
  $(r-k)t+\sigma W_t+\sum_{i<N_t}(e^{J_i}-1)$ if and only if
  $\Lambda\int(e^x-1)(1+\varphi)\,d\nu=k+\sigma\theta$
  (`JumpDiffusionDrivers.isPricingMeasure_market_iff_integral_mul`). If $\int e^x\,d\nu$ is finite,
  this is $\Lambda\int(e^x-1)\,d\nu-k=\sigma\theta-\Lambda\int(e^x-1)\varphi\,d\nu$: the excess
  return is a premium for the diffusion plus a premium for the jumps. Under $Q$ the process
  $W_t+\theta t$ and the jumps up to $T$ have the Laplace functional of a Brownian motion and of
  independent Poisson jumps with intensity $\Lambda(1+\varphi)\,d\nu$
  (`JumpDiffusionDrivers.martingale_exp_withDensity`). If $\sigma\ne0$, every such $\varphi$ belongs
  to a pricing measure (`JumpDiffusionDrivers.exists_isPricingMeasure`). -/)]
  MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff

attribute [blueprint "thm:predictable-section"
  (title := "The predictable section theorem")
  (statement := /-- Let $P$ be a finite measure and let the filtration be right-continuous and
  complete for $P$. For a predictable set $E\subseteq[0,\infty)\times\Omega$ and $\delta>0$ there is
  a predictable time $\tau$ with $(\tau(\omega),\omega)\in E$ whenever $\tau(\omega)<\infty$, and
  $P(\mathrm{proj}\,E)\le P(\tau<\infty)+\delta$, with the outer measure of the projection. Hence
  two predictable processes which are almost surely equal at every predictable time, where it is
  finite, are indistinguishable (`ae_forall_eq_of_predictableTimes`). -/)]
  MathFinLib.exists_isPredictableTime_section

attribute [blueprint "thm:predictable-projection"
  (title := "The predictable projection")
  (uses := ["thm:predictable-section", "thm:compensator"])
  (statement := /-- Let the measure be finite and let the filtration satisfy the usual conditions.
  For every jointly measurable process $X$ with values in $[0,\infty]$ there is a predictable
  process ${}^pX$ with ${}^pX_\tau\mathbf 1_{\{\tau<\infty\}}
  =E[X_\tau\mathbf 1_{\{\tau<\infty\}}\mid\mathcal F_{\tau-}]$ for every predictable time $\tau$. It
  is unique up to indistinguishability (`IsPredictableLProjection.ae_forall_eq`). If $A$ is
  predictable, càdlàg and increasing from $0$, then $E\int_{(0,T]}{}^pX\,dA=E\int_{(0,T]}X\,dA$ for
  all $T$ (`IsPredictableLProjection.lintegral_lintegral_eq`). A real measurable process, projected
  as the difference of its positive and negative parts, has a projection with finite values if and
  only if the one of its absolute value is finite at all times, almost surely
  (`exists_isPredictableProjection_iff`).
  The projection of an adapted càdlàg local martingale $M$ is $M_-$, with $M_{0-}=M_0$
  (`ProbabilityTheory.IsLocalMartingale.isPredictableProjection`). -/)]
  MathFinLib.exists_isPredictableLProjection

attribute [blueprint "def:predictable-bracket"
  (title := "The predictable bracket")
  (uses := ["def:compensator", "thm:compensator", "thm:quadratic-covariation"])
  (statement := /-- The predictable bracket $\langle M,N\rangle$ is the compensator of
  $MN-M_0N_0$: a predictable càdlàg process of finite variation from $0$ whose difference to
  $MN-M_0N_0$ is a local martingale. Locally square integrable means here that $M$, stopped at the
  times $\tau_n$ of a localising sequence and set to $0$ where $\tau_n=0$, is a martingale bounded
  in $L^2$. So $M_0$ need not be square integrable, and the bracket compensates $M^2-M_0^2$. Let the
  measure be finite and $M$, $N$ adapted càdlàg local martingales. Then it is the compensator of $[M,N]$ (`isPredictableBracket_iff_covariation`). Under
  the usual conditions $\langle M,M\rangle$ exists if and only if $M$ is locally square integrable
  (`exists_isPredictableBracket_self_iff`), and $\langle M,N\rangle$ exists if both are
  (`exists_isPredictableBracket`). If the filtration is complete and $M$ has continuous paths
  almost surely, then $\langle M,N\rangle$ exists for every such $N$ and is $[M,N]$
  (`exists_isPredictableBracket_covariation_ae_eq`). -/)]
  MathFinLib.IsPredictableBracket

attribute [blueprint "thm:predictable-bracket-isometry"
  (title := "Square-integrable integrals against a local martingale with jumps")
  (uses := ["def:predictable-bracket", "def:stochastic-integral-general", "def:sigma-martingale"])
  (statement := /-- Let the measure be finite and let the filtration satisfy the usual conditions.
  Let $M$ be an adapted càdlàg local martingale with the increasing bracket $\langle M\rangle$ and
  $K$ predictable, not necessarily locally bounded. The integral $\int K\,dM$ exists and is locally
  square integrable if and only if $\int_{(0,T]}K^2\,d\langle M\rangle<\infty$ for all $T$, almost
  surely. If the integral $\int K\,dM$ exists and is a martingale, then
  $E(\int_0^TK\,dM)^2=E\int_{(0,T]}K^2\,d\langle M\rangle$ for all $T$, also if one side is infinite
  (`IsPredictableBracket.lintegral_sq_eq`). -/)]
  MathFinLib.IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff

attribute [blueprint "thm:kunita-watanabe-decomposition"
  (title := "The decomposition of Galtchouk, Kunita and Watanabe")
  (uses := ["def:predictable-bracket", "thm:predictable-bracket-isometry",
    "thm:vector-integral-closed", "thm:local-martingale-integrator"])
  (statement := /-- Let the measure be finite and the filtration complete. Let $S^1,\dots,S^d$ be
  adapted càdlàg processes which are locally square-integrable martingales, and $V$ a martingale
  bounded in $L^2$ with càdlàg paths. Then $V=V_0+\int H\,dS+L$ for a predictable $H$, where the
  vector integral and $L$ are martingales bounded in $L^2$ and each $LS^i$ is a local martingale.
  Let the filtration also be right-continuous. Then $\int H\,dS$ and $L$ are unique up to
  indistinguishability (`IsKunitaWatanabeDecomposition.ae_eq_of_isKunitaWatanabeDecomposition`),
  and for one process $S$ a predictable $G$ is an integrand of the decomposition if and only if
  $\langle V,S\rangle=\int G\,d\langle S\rangle$, with $G$ integrable for $d\langle S\rangle$ on
  each $(0,T]$, almost surely (`exists_isKunitaWatanabeDecomposition_iff`). -/)]
  MathFinLib.exists_isKunitaWatanabeDecomposition

attribute [blueprint "thm:variance-optimal-hedge-jumps"
  (title := "The variance-optimal hedge when prices jump")
  (uses := ["thm:kunita-watanabe-decomposition", "thm:variance-optimal-hedging"])
  (statement := /-- Let $P$ be a probability measure and let the filtration satisfy the usual
  conditions. Let the prices $S^1,\dots,S^d$ be adapted càdlàg processes which are locally
  square-integrable martingales, and let $X\in L^2$ and $T\ge0$. Among all capitals $c$ and all
  gains $g=\int_0^TH\,dS$ of strategies whose gain process is a martingale up to $T$ with a value in
  $L^2$ at $T$ (`mem_squareIntegrableGains_iff`), the mean of $(X-c-g)^2$ has a minimum. It is attained exactly by $c=E[X]$ and one gain, which is
  unique almost surely. If $X=V_T$ for a martingale $V$ bounded in $L^2$ with the decomposition
  $V=V_0+Y+L$ of \ref{thm:kunita-watanabe-decomposition}, then this gain is $Y_T$ and the smallest
  error is $\mathrm{Var}(V_0)+E[L_T^2]$ (`IsKunitaWatanabeDecomposition.isVarianceOptimal_iff`,
  `IsKunitaWatanabeDecomposition.integral_sq_hedgingError_eq`). For one price with $\langle
  V,S\rangle=\int G\,d\langle S\rangle$ the strategy which holds $G$ shares is optimal
  (`exists_isVarianceOptimal_of_bracket`). -/)]
  MathFinLib.exists_forall_isVarianceOptimal_iff

attribute [blueprint "thm:optional-decomposition-jumps"
  (title := "Optional decomposition for prices with jumps")
  (uses := ["def:sigma-martingale", "def:emery-topology", "thm:vector-integral-closed"])
  (statement := /-- Let the prices of finitely many assets be integrators, for example
  semimartingales, with jumps of any size, on a probability space with a complete filtration, and
  let some equivalent probability make every price stopped at $T$ a σ-martingale. An adapted
  right-continuous $V$ which is bounded below on $[0,T]$ by a constant is a supermartingale up to
  $T$ under every such law if and only if $V_0$ is integrable under each of them and
  $V=V_0+H\cdot S-C$ on $[0,T]$, for a predictable $H$ integrable against $S$ and an adapted
  right-continuous increasing $C$ from $0$. If the increments of the prices from the time $0$ are
  locally bounded, the same holds with the equivalent local martingale laws of these increments
  (`forall_supermartingale_localMartingaleLaws_iff_exists_optionalDecomposition`). -/)]
  MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition

attribute [blueprint "thm:seller-price-process"
  (title := "The seller's price process")
  (uses := ["thm:unbounded-jump-superhedging"])
  (statement := /-- In the setting of \ref{thm:optional-decomposition-jumps} let the filtration also
  be right-continuous. Let the claim $B$, due at $T$, be bounded below by a constant, and let its
  means under the equivalent σ-martingale laws have a finite upper bound. There is an adapted càdlàg
  process $V$ whose value at each $t\le T$ is the essential supremum of the conditional means
  $E_Q[B\mid\mathcal F_t]$ over these laws, and $V=V_0+H\cdot S-C$ on $[0,T]$ with $V_T=B$, for one
  strategy $H$ and an adapted right-continuous increasing $C$ from $0$. -/)]
  MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws

attribute [blueprint "thm:second-ftap-jumps"
  (title := "The second fundamental theorem for prices with jumps")
  (uses := ["thm:delbaen-schachermayer", "thm:martingale-integrals-closed"])
  (statement := /-- Let the prices of finitely many assets be integrators, with jumps of any size,
  on a probability space with a complete filtration. All equivalent laws which make every price
  stopped at $T$ a σ-martingale have the same restriction to a chosen σ-algebra, and there is one,
  if and only if there is no free lunch with vanishing risk and every bounded claim measurable there
  is $a+(H\cdot S)_T$ for a constant $a$ and a bounded vector integral $H\cdot S$. For one such law
  $Q$ the following are equivalent: all these laws agree with $Q$ on the σ-algebra; the restriction
  of $Q$ is an extreme point of the set of restrictions; every $Q$-integrable claim measurable there
  is $a+(H\cdot S)_T$ with a $Q$-martingale $H\cdot S$ (`tfae_sigmaMartingaleLaws`). If the
  filtration is also right-continuous, the laws agree on the events known at $T$ if and only if
  every local martingale under $Q$ is $a+H\cdot S$ on $[0,T]$
  (`forall_trim_eq_iff_forall_isLocalMartingale`). -/)]
  MathFinLib.existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral

attribute [blueprint "thm:minimal-entropy-martingale-measure"
  (title := "The local martingale law of least entropy")
  (uses := ["def:entropy-projection", "thm:csiszar-inequality", "thm:martingale-integrals-closed",
    "thm:delbaen-schachermayer", "thm:ansel-stricker"])
  (statement := /-- Let finitely many prices be integrators for a probability $P$ and a complete
  filtration, with locally bounded increments, and let some equivalent local martingale law on
  $[0,T]$ have finite entropy relative to $P$. Among the local martingale laws $Q\ll P$ exactly one
  has the least entropy, and it is equivalent to $P$
  (`existsUnique_isMinEntropy_finiteEntropyMartingaleLaws`). It is the local martingale law of
  finite entropy whose density is proportional to $e^g$ for the gain $g$ at $T$ of a strategy whose
  gain is a martingale on $[0,T]$ under every local martingale law of finite entropy. -/)]
  MathFinLib.isMinEntropy_finiteEntropyMartingaleLaws_iff

attribute [blueprint "thm:second-ftap-integral"
  (title := "Completeness through integrals against the price")
  (uses := ["thm:continuous-second-ftap", "thm:semimartingale-integral",
    "thm:vector-integral-closed"])
  (statement := /-- Let finitely many deflated prices be continuous on $[0,T]$, on a probability
  space with a complete filtration. All equivalent local martingale laws have the same restriction
  to a chosen σ-algebra, and there is one, if and only if there is no free lunch with vanishing
  risk, in the sense of \ref{thm:continuous-nflvr}, and every bounded claim measurable there is
  $a+(H\cdot S)_T$ for a constant $a$ and a bounded vector integral $H\cdot S$ against the prices.
  This integral is a martingale from $0$ under each of these laws
  (`Market.martingale_of_isVectorIntegral_of_bounded`). The predictable $H$ need not be locally
  bounded. -/)]
  MathFinLib.Market.existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral

attribute [blueprint "thm:optional-decomposition-continuous"
  (title := "Optional decomposition in continuous time")
  (uses := ["def:emery-topology", "thm:vector-integral-closed"])
  (statement := /-- Let finitely many deflated prices be continuous on $[0,T]$ and have an
  equivalent local martingale law, on a probability space with a complete filtration. A
  right-continuous adapted $V$ which is bounded below on $[0,T]$ is a supermartingale up to $T$
  under every such law if and only if $V_0$ is integrable under each of them and $V=V_0+H\cdot S-C$
  on $[0,T]$, for a predictable $H$ integrable against $S$ and an adapted right-continuous
  increasing $C$ from $0$. This is a case of the theorem for locally bounded prices with jumps, see
  \ref{thm:optional-decomposition-jumps}. It is not claimed that $C$ is predictable, as the
  compensator in the Doob–Meyer decomposition is. For continuous prices the gain $H\cdot S$ and $C$
  are unique up to $T$ (`Market.optionalDecomposition_unique`). -/)]
  MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition

attribute [blueprint "thm:kreps-yan"
  (title := "The Kreps–Yan theorem")
  (uses := ["def:emm"])
  (statement := /-- Let $C$ be a convex cone of bounded random variables on a probability space which
  contains with each claim all smaller ones. Some equivalent probability gives no member of $C$ a
  positive mean if and only if the weak-star closure of $C$ contains no nonnegative claim other than
  $0$. For the bounded claims dominated by a member of a linear space of gains, the condition is
  that the gains have mean zero (`exists_equivalent_probability_iff_weakStarClosure`). -/)]
  MeasureTheory.exists_equivalent_probability_iff_of_isLowerSet

attribute [blueprint "thm:bipolar-l0"
  (title := "The bipolar theorem for nonnegative random variables")
  (uses := [])
  (statement := /-- The polar of a set $C$ of nonnegative random variables is the set of nonnegative
  $h$ with $E[gh]\le1$ for all $g\in C$. On a σ-finite measure space the bipolar of a nonempty $C$
  is the smallest set of nonnegative random variables which contains $C$ and is convex, solid ($0\le
  f\le g$ and $g$ in the set give $f$ in it) and closed under almost everywhere limits of sequences.
  For a finite measure one may say closed in probability
  (`isLeast_polarL0_polarL0_tendstoInMeasure`). -/)]
  MathFinLib.isLeast_polarL0_polarL0

attribute [blueprint "thm:superhedging-polar"
  (title := "Superhedged claims and pricing densities are polar to each other")
  (uses := ["thm:bipolar-l0", "thm:discrete-superhedging-duality", "thm:integrable-superhedging",
    "thm:jump-superhedging"])
  (statement := /-- Let a set $K$ of final gains and a nonempty set $\mathcal Q$ of equivalent
  probabilities satisfy the superhedging duality for nonnegative claims. Then the claims superhedged
  from capital $1$ are the polar of the densities of $\mathcal Q$. If $\mathcal Q$ is convex, a
  nonnegative $f$ has $E[fX]\le1$ for all these claims if and only if $\min(f,Z_n)\to f$ almost
  surely for some densities $Z_n$ of $\mathcal Q$ (`IsSuperhedgingPair.mem_polarL0_setOf_iff`). The
  duality holds for finitely many dates, for continuous prices and for locally bounded prices with
  jumps, each time with the equivalent (local) martingale laws (`isSuperhedgingPair_isEMM`,
  `isSuperhedgingPair_localizedGains`, `isSuperhedgingPair_admissibleGains`). -/)]
  MathFinLib.IsSuperhedgingPair.setOf_eq_polarL0

attribute [blueprint "def:utility-conjugate"
  (title := "Inada utility functions, their conjugates and asymptotic elasticity")
  (uses := [])
  (statement := /-- An Inada utility $U$ on $(0,\infty)$ is strictly concave and differentiable with
  $U'(0+)=\infty$ and $U'(\infty)=0$. It is then strictly increasing and continuously
  differentiable. With the inverse $I$ of $U'$, the conjugate $V(y)=\sup_{x>0}(U(x)-xy)$ is convex,
  decreasing and continuously differentiable on $(0,\infty)$ with $V'=-I$, and
  $U(x)=\inf_{y>0}(V(y)+xy)$. The asymptotic elasticity $\limsup_{x\to\infty}xU'(x)/U(x)$ is at most
  $1$ if $U$ is positive somewhere. -/)]
  MathFinLib.utilityConjugate

attribute [blueprint "thm:abstract-utility-duality"
  (title := "Utility duality between two polar sets of random variables")
  (uses := ["def:utility-conjugate", "thm:bipolar-l0"])
  (statement := /-- Let $C$ and $D$ be sets of nonnegative random variables on a probability space,
  each the polar of the other, with $1\in C$ and an almost surely positive element of $D$. Let $U$
  be an Inada utility, $u(x)=\sup_{g\in C}E[U(xg)]$ and $v(y)=\inf_{h\in D}E[V(yh)]$, with $u$
  finite somewhere. Then $u$ is finite and continuously differentiable, $u$ and $v$ are conjugate,
  $v$ is finite for all large $y$ and strictly convex where it is finite, and a finite $v(y)$ is
  attained by a unique $h$. If the asymptotic elasticity of $U$ is below $1$, then $v$ is finite
  everywhere, $u$ is again an Inada utility, and for $x>0$ and $y=u'(x)$ the dual optimiser $h$ is
  positive, $X=I(yh)$ lies in $xC$ with $E[U(X)]=u(x)$ and $E[Xyh]=xy$, and it is the only primal
  optimiser. -/)]
  MathFinLib.IsUtilityDualPair.exists_optimisers_of_asymptoticElasticity_lt_one

attribute [blueprint "thm:kramkov-schachermayer"
  (title := "Kramkov–Schachermayer: utility maximisation in an incomplete market")
  (uses := ["thm:abstract-utility-duality", "thm:superhedging-polar", "thm:integrable-superhedging",
    "thm:continuous-nflvr"])
  (statement := /-- Let continuous adapted prices on a finite horizon, on a probability space, have
  an equivalent local martingale law, let $U$ be an Inada utility with asymptotic elasticity below
  $1$, and let $u(x)$, the supremum of $E[U(x+G_T)]$ over admissible gains $G$ with $x+G_T\ge0$, be
  finite for some $x>0$. Let $D$ be the smallest convex, solid set, closed in probability, which
  contains the densities of these laws. For $x>0$ and $y=u'(x)$ the minimum of $E[V(yY)]$ over $D$
  is attained by a unique $Y$, which is positive, some admissible gain attains $u(x)$, its final
  value is unique, $x+G_T=I(yY)$ and $E[(x+G_T)yY]=xy$. The same holds for finitely many locally
  bounded semimartingale prices with jumps and a complete filtration
  (`exists_optimal_admissibleGain`) and, if the dual value is finite everywhere, for all gains and
  laws with superhedging duality (`IsSuperhedgingPair.exists_optimal_gain`), for example with
  finitely many dates. -/)]
  MathFinLib.exists_optimal_localizedGain

attribute [blueprint "def:optimal-plan-bid-ask"
  (title := "Optimal consumption plan at bid and ask prices")
  (statement := /-- At finitely many dates, a consumption plan at bid and ask prices consists of
  adapted purchases and sales of the assets, both nonnegative, and an adapted consumption, such that
  the initial holdings of cash and assets are exactly used up after the last date
  (`IsConsumptionPlan`). It is optimal when its consumption stays in the domain of the utility at
  each date and state, and no plan that does so has a larger expected total utility. With equal bid
  and ask prices this is the frictionless problem. -/)]
  MathFinLib.IsOptimalPlan

attribute [blueprint "thm:shadow-price-finite"
  (title := "Shadow prices exist on a finite probability space")
  (statement := /-- On a finite probability space where every state has positive probability, with
  finitely many dates, let the bid and ask prices be adapted. At each date and state let the utility
  of consumption be concave and nondecreasing on the set where it is finite, an interval with no
  upper end, and at the last date strictly increasing there. Suppose some plan consumes, at every
  date and in every state, strictly more than the lower end of that interval, or the optimal plan
  consumes exactly the lower end everywhere. If an optimal plan exists under self-financing trading
  at these prices that liquidates at the last date, then some adapted price between bid and ask,
  equal to the ask where the plan buys and to the bid where it sells, gives a frictionless market in
  which the same plan is optimal, with the same value. The condition on consumption holds for
  utilities finite on $\mathbb{R}$ at the last date, and is not needed for utilities of nonnegative
  consumption, finite for positive consumption, when the initial holdings are nonnegative and the
  first bid is positive (`exists_shadowPrice`). In general it cannot be dropped
  (`ShadowPriceCounterexample.not_exists_shadowPrice`). -/)]
  MathFinLib.exists_shadowPrice_of_qualification

attribute [blueprint "thm:robust-utility-duality"
  (title := "Robust utility maximisation by duality (Schied–Wu)")
  (uses := ["thm:abstract-utility-duality", "thm:superhedging-polar", "thm:integrable-superhedging",
    "thm:continuous-nflvr"])
  (statement := /-- Let continuous adapted prices on a finite horizon, on a probability space
  $(\Omega,P)$, have an equivalent local martingale law, and let $U$ be an Inada utility. Let
  $\mathcal Q$ be a convex set of probability measures $Q\ll P$ whose densities are closed in
  probability, such that an event null under all of them is null under $P$. Let $u(x)$ be the
  supremum over admissible gains $G$ with $x+G_T\ge0$ of $\inf_{Q\in\mathcal Q}E_Q[U(x+G_T)]$, and
  $u_Q$ the supremum of $E_Q[U(x+G_T)]$ over the same gains. Let $u_Q$ be finite somewhere for a
  $Q\in\mathcal Q$ equivalent to $P$. Then $u(x)=\min_{Q\in\mathcal Q}u_Q(x)$, which is also the
  infimum over the $Q$ equivalent to $P$, and $u$ is finite and concave. Let $v$ be the infimum over
  these $Q$ of the dual values $v_Q$, taken over the smallest convex, solid set, closed in
  probability, which contains the densities of the local martingale laws with respect to $Q$. Then
  $u(x)=\inf_{y>0}(v(y)+xy)$ and, where $v(y)<\infty$, $v(y)=\sup_{x>0}(u(x)-xy)$. If the asymptotic
  elasticity of $U$ is below $1$, then $v$ is finite everywhere. The same holds for finitely many
  locally bounded semimartingale prices with jumps and a complete filtration
  (`robust_duality_admissibleGains`). -/)]
  MathFinLib.robust_duality_localizedGains

attribute [blueprint "thm:exponential-entropy-duality"
  (title := "Exponential hedging and the minimal entropy martingale measure")
  (uses := ["thm:minimal-entropy-martingale-measure", "def:hedged-entropic-risk",
    "thm:entropic-gibbs-gap"])
  (statement := /-- Let finitely many adapted prices, in units of the numéraire, be continuous on
  $[0,T]$, on a probability space with a complete filtration, let some equivalent local martingale
  law have finite entropy relative to $P$, let $H$ be a measurable bounded claim and $\gamma>0$. Let
  $k$ run through the gains at $T$ of strategies whose gain is a martingale under every local
  martingale law $Q\ll P$ of finite entropy. Then
  $\inf_kE[e^{\gamma(H-k)}]=\exp\bigl(\sup_Q(\gamma E_Q[H]-H(Q\mid P))\bigr)$ over these gains and
  laws. Both are attained, and the optimal law has a density proportional to $e^{\gamma(H-g)}$ for
  an optimal gain $g$. The same holds for locally bounded càdlàg prices and a claim for which
  $e^{\beta H}$ and $e^{-\delta H}$ are integrable for some $\beta>\gamma$ and $\delta>0$
  (`Market.exists_isLeast_isGreatest_exponentialHedge`). The optimizers are unique
  (`sub_klDiv_le_log_integral_exp`, `lintegral_exp_le_lintegral_exp`), and bounded gains give the
  same infimum (`isGLB_lintegral_exp_boundedGains_admissibleGains`). -/)]
  MathFinLib.Market.exists_isLeast_isGreatest_exponentialHedge_of_continuousOn

attribute [blueprint "thm:indifference-price-superhedging-limit"
  (title := "The indifference price for large risk aversion")
  (uses := ["thm:exponential-entropy-duality", "thm:jump-superhedging"])
  (statement := /-- Let finitely many continuous prices be integrators for a probability $P$ and a
  complete filtration, let some equivalent local martingale law on $[0,T]$ have finite entropy, and
  let $H$ be a measurable bounded claim. There is a least capital from which an admissible strategy
  covers $H$, and the seller's exponential indifference price tends to it as the risk aversion tends
  to infinity. -/)]
  MathFinLib.exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop

attribute [blueprint "thm:bsde-lipschitz"
  (title := "Lipschitz backward stochastic differential equations: existence and uniqueness")
  (uses := ["thm:martingale-representation-vector", "def:brownian-family"])
  (statement := /-- On the filtration generated by a finite family of independent Brownian motions
  with continuous paths and the null sets, let $\xi$ be square integrable and known at $T$, and let
  the driver $f(t,y,z)$ be predictable at fixed $(y,z)$ and Lipschitz in $(y,z)$, with
  $\int_0^T|f(s,0,0)|\,ds$ square integrable. Then exactly one pair of an adapted continuous $Y$ and
  a predictable $Z$, both square integrable in time and outcome, solves
  $Y_t=\xi+\int_t^Tf(s,Y_s,Z_s)\,ds-\int_t^TZ_s\,dB_s$, where $Y$ is unique on $[0,T]$ almost surely
  and $Z$ almost everywhere. $Y$ may be a vector. The distance of two solutions is bounded by the
  distances of their data (`IsBSDESolution.lintegral_sub_sq_le`). -/)]
  MathFinLib.FilteredIto.exists_unique_isBSDESolution_jointNatFiltration

attribute [blueprint "thm:bsde-comparison"
  (title := "Comparison of backward stochastic differential equations")
  (uses := ["thm:bsde-lipschitz"])
  (statement := /-- Let $(Y,Z)$ and $(Y',Z')$ be square-integrable solutions of scalar backward
  equations with the data $(f,\xi)$ and $(f',\xi')$, on any filtration for which the noise is a
  finite Brownian family with continuous paths, and let $f$ be Lipschitz in $(y,z)$. If $\xi\le\xi'$
  and $f\le f'$ along $(Y',Z')$, then $Y\le Y'$ on $[0,T]$ almost surely. If $f$ and $f'$ are both
  predictable at fixed $(y,z)$, Lipschitz, and have square-integrable $\int_0^T|f(s,0,0)|\,ds$ and
  $\int_0^T|f'(s,0,0)|\,ds$, and $\xi,\xi'$ are square integrable, and still $\xi\le\xi'$ and
  $f\le f'$ along $(Y',Z')$, then on the event $\{Y_t=Y'_t\}$ the solutions agree on $[t,T]$,
  $\xi=\xi'$, and $Z=Z'$ and $f=f'$ along $(Y',Z')$ almost everywhere on $(t,T]$ (`IsScalarBSDESolution.ae_eq_of_eq`). -/)]
  MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le

attribute [blueprint "def:stochastic-differential-utility"
  (title := "Stochastic differential utility")
  (uses := ["thm:bsde-lipschitz", "thm:bsde-comparison"])
  (statement := /-- The utility process of a consumption rate $c$ and a terminal variable $\xi$ for
  the aggregator $f(c,v)$ is the adapted continuous square-integrable $V$ with
  $V_t=E[\xi+\int_t^Tf(c_s,V_s)\,ds\mid\mathcal F_t]$. On the filtration generated by a finite
  family of Brownian motions and the null sets, for a predictable $c$, a square-integrable $\xi$ and
  $f$ Lipschitz in $v$ with $\int_0^T|f(c_s,0)|\,ds$ square integrable, it exists and is unique
  (`exists_unique_isStochasticDifferentialUtility_jointNatFiltration`). For consumption rates that
  all satisfy these conditions it increases with $c$ and $\xi$ if $f$ increases with $c$, and it is
  concave in $(c,\xi)$ if $f$ is concave in $(c,v)$. The Epstein–Zin aggregator is not Lipschitz and
  is not covered. -/)]
  MathFinLib.IsStochasticDifferentialUtility

attribute [blueprint "thm:kazamaki-bmo"
  (title := "Exponentials of BMO martingales are martingales (Kazamaki)")
  (uses := ["def:local-martingale", "thm:continuous-martingale-bracket",
    "def:stochastic-exponential"])
  (statement := /-- Let $M$ be a continuous local martingale from $0$ on a complete filtration, with
  bracket $\langle M\rangle$, and let $E[\langle M\rangle_T-\langle M\rangle_t\mid\mathcal F_t]\le
  K<\infty$ for all $t\le T$. Then $\exp(M-\tfrac12\langle M\rangle)$ is a martingale on $[0,T]$,
  and its values at the stopping times up to $T$ are uniformly integrable. The horizon $T$ is
  finite; Kazamaki's theorem is for an infinite horizon. The bound at all $t\le T$ is the bound at
  all stopping times (`condMeanLE_iff_stoppingTime`). It implies
  $E[(\langle M\rangle_T-\langle M\rangle_t)^n\mid\mathcal F_t]\le n!\,K^n$ (`condMeanLE_pow`) and
  $E[e^{l(\langle M\rangle_T-\langle M\rangle_t)}\mid\mathcal F_t]\le1/(1-lK)$ for $0\le l<1/K$
  (`condMeanLE_exp`). -/)]
  MathFinLib.IsLocalBracket.martingale_exp_of_condMeanLE

attribute [blueprint "thm:bsde-quadratic"
  (title := "Backward equations with quadratic growth and bounded terminal value")
  (uses := ["thm:martingale-representation-vector", "def:brownian-family", "thm:bsde-lipschitz"])
  (statement := /-- On the filtration generated by a finite family of independent Brownian motions
  with continuous paths and the null sets, let $\xi$ be known at $T$ with $|\xi|\le M$, and let the
  driver $f(t,y,z)$ be predictable at fixed $(y,z)$ with $|f(t,0,0)|\le K$ and
  $|f(t,y,z)-f(t,y',z')|\le K(|y-y'|+(1+|z|+|z'|)|z-z'|)$ for $t\le T$. Then
  $Y_t=\xi+\int_t^Tf(s,Y_s,Z_s)\,ds-\int_t^TZ_s\,dB_s$ has a solution with $Z$ square integrable in
  time and outcome and $|Y|\le e^{(2K+K^2/2)T}(M+1+KT)$, and every solution with a bounded $Y$
  agrees with it. If $\xi\le\xi'$ and $f\le f'$ along the solution for $(f',\xi')$, and both
  solutions have a bounded $Y$ and a square-integrable $Z$, then $Y\le Y'$
  (`IsScalarBSDESolution.ae_le_of_quadratic`); of $f'$ no growth condition is asked, and the
  filtration need not be the one of the Brownian motions. -/)]
  MathFinLib.FilteredIto.IsQuadraticDriver.exists_unique_isScalarBSDESolution_jointNatFiltration

attribute [blueprint "thm:exponential-utility-constraints"
  (title := "Exponential utility with trading constraints (Hu-Imkeller-Müller)")
  (uses := ["thm:bsde-quadratic", "thm:kazamaki-bmo", "thm:ito-formula-predictable-coefficients"])
  (statement := /-- On the filtration generated by finitely many independent Brownian motions $B$
  with continuous paths and the null sets, let finitely many stocks have a predictable drift $b$ and
  volatility $\sigma$, both bounded, with $\sigma\sigma^\top$ uniformly elliptic, let the interest
  rate be $0$ and $\theta=\sigma^\top(\sigma\sigma^\top)^{-1}b$. Let the amounts invested lie in a
  nonempty closed set $A$, put $C_t=A\sigma_t$, and let the liability $F$ be bounded and known at
  $T$, and $\alpha>0$. Consider the strategies $\pi$ in $A$ whose exposure $\pi\sigma$ has a
  predictable version with square-integrable paths, and for which $e^{-\alpha X}$, taken at all
  stopping times up to $T$, is uniformly integrable, where $X$ is the wealth from $x$. Every bounded
  predictable strategy in $A$ is one of them
  (`IsEllipticMarket.exists_isConstrainedInvestment_of_norm_le`). The backward equation $Y_T=F$,
  $dY=\bigl(-\tfrac\alpha2\operatorname{dist}^2(Z+\theta/\alpha,C)
  +Z\theta+\tfrac{|\theta|^2}{2\alpha}\bigr)dt+Z\,dB$
  has exactly one solution with a bounded $Y$ and a square-integrable $Z$, $Y_0$ is a number, and
  the largest value of $E[-e^{-\alpha(X_T-F)}]$ is $-e^{-\alpha(x-Y_0)}$. A predictable strategy
  with $E\int_0^T|\pi\sigma|^2dt<\infty$ reaches it, and a strategy reaches it if and only if its
  exposure is a projection of $Z+\theta/\alpha$ on $C$ at almost all times. $A$ need not be convex.
  -/)]
  MathFinLib.IsEllipticMarket.exists_isGreatest_integral_caraUtility

attribute [blueprint "thm:merton-exponential-constraints"
  (title := "Merton's problem with exponential utility and trading constraints")
  (uses := ["thm:kazamaki-bmo", "thm:ito-formula-predictable-coefficients"])
  (statement := /-- Let finitely many Brownian motions with continuous paths be a Brownian family
  for a filtration that contains the null sets, let the drift $b$ and the volatility $\sigma$ of
  finitely many stocks be predictable and bounded with $\sigma\sigma^\top$ uniformly elliptic, let
  the interest rate be $0$, $A$ closed and $\alpha>0$, and let $g(t)=\max_{a\in A}\bigl(a\cdot
  b_t-\tfrac\alpha2|a\sigma_t|^2\bigr)$ be deterministic for $t\le T$. Over the strategies of
  \ref{thm:exponential-utility-constraints} the largest value of $E[-e^{-\alpha X_T}]$ from the
  wealth $x$ is $-e^{-\alpha(x+\int_0^Tg\,dt)}$. A predictable strategy with
  $E\int_0^T|\pi\sigma|^2dt<\infty$ reaches it, and a strategy reaches it if and only if its amounts
  attain the maximum at almost all times. -/)]
  MathFinLib.IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic

attribute [blueprint "def:standard-deviation-principle"
  (title := "The standard-deviation premium principle")
  (statement := /-- The premium $E[X] + k\sqrt{\mathrm{Var}(X)}$ of a loss $X$ with loading $k$.
  -/)]
  MathFinLib.stdDevPrinciple

attribute [blueprint "thm:standard-deviation-gaussian-shortfall"
  (title := "On normal losses the standard-deviation principle is expected shortfall")
  (statement := /-- For $X \sim N(m,v)$ with $v \ne 0$ and $\alpha \in (0,1)$, the principle with
  loading $\phi(\Phi^{-1}(\alpha))/(1-\alpha)$ is the expected shortfall of $X$ at the level
  $\alpha$. -/)]
  MathFinLib.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal

