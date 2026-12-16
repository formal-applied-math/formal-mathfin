/-
  GENERATED FILE — do not edit by hand.

  Regenerate:  python3 -m tools.verify.axiom_audit_gen --write
  Freshness:   tests/test_values.py::test_axiom_audit_gen_is_fresh
-/
module

public import MathFin
public import BrownianMotion.Gaussian.BrownianMotion
public import BrownianMotion.StochasticIntegral.DoobLp
public import BrownianMotion.StochasticIntegral.LocalMartingale
public import BrownianMotion.StochasticIntegral.OptionalSampling
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Martingale.Upcrossing

/-!
# Exhaustive axiom audit

Every constant declared in MathFin/ that a benchmark snippet's proof cites is
#guard_msgs-pinned to its exact axiom set, so no benchmark-cited theorem can
pick up `sorryAx` (a `sorry`) or a non-standard axiom without breaking
`lake build`.

The curated, storied audit is MathFin/AxiomAudit.lean (headliners + dated
narrative); THIS file is its machine-written closure over the benchmark
corpus (1720 MathFin constants, 30 upstream). Citations
are resolved by declaration (tools/verify/mathfin_index.py), so a name cited
unqualified under `open`, by dot notation on a hypothesis, or declared
outside the MathFin namespace is pinned like any other. Statement-position
defs are exercised by elaboration + the verification ledger. The second
section pins the Mathlib and BrownianMotion constants that library_wrapper
entries cite (UPSTREAM_CITATIONS in the generator).

(Excluded from CI kernel replay like AxiomAudit: whole-library closure.)
-/

@[expose] public section

-- The `#guard_msgs` docstrings below are Lean's own output, matched as printed.
set_option linter.style.longLine false

namespace MathFin.AxiomAuditGen

/-- info: 'MathFin.AdaptedQuadraticVariation.tendsto_qv_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedQuadraticVariation.tendsto_qv_adapted

/-- info: 'MathFin.AdaptedQuadraticVariation.tendsto_weighted_qv_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedQuadraticVariation.tendsto_weighted_qv_adapted

/-- info: 'MathFin.AdaptedRiemannStieltjes.coeFn_mulLI_integrandLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedRiemannStieltjes.coeFn_mulLI_integrandLp

/-- info: 'MathFin.AdaptedRiemannStieltjes.itoIntegralAgainst_integrandLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedRiemannStieltjes.itoIntegralAgainst_integrandLp

/-- info: 'MathFin.AdaptedRiemannStieltjes.itoIntegralAgainst_stepσ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedRiemannStieltjes.itoIntegralAgainst_stepσ

/-- info: 'MathFin.AdaptedRiemannStieltjes.tendsto_integral_sq_riemannStieltjes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedRiemannStieltjes.tendsto_integral_sq_riemannStieltjes_sub

/-- info: 'MathFin.AdaptedRiemannStieltjes.tendsto_itoIntegralAgainst_stepσ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AdaptedRiemannStieltjes.tendsto_itoIntegralAgainst_stepσ

/-- info: 'MathFin.AsianAverageStrike.condBoundCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.condBoundCall

/-- info: 'MathFin.AsianAverageStrike.condBoundCall_le_avgStrike_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.condBoundCall_le_avgStrike_call

/-- info: 'MathFin.AsianAverageStrike.condBoundCall_le_integral_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.condBoundCall_le_integral_max

/-- info: 'MathFin.AsianAverageStrike.condBoundCall_one_fixing_eq_marketPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.condBoundCall_one_fixing_eq_marketPrice

/-- info: 'MathFin.AsianAverageStrike.condRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.condRate

/-- info: 'MathFin.AsianAverageStrike.condShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.condShift

/-- info: 'MathFin.AsianAverageStrike.integral_max_expSum_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.AsianAverageStrike.integral_max_expSum_hasLaw

/-- info: 'MathFin.Bachelier.isPricingMeasure_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.isPricingMeasure_market

/-- info: 'MathFin.Bachelier.price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.price_europeanCall

/-- info: 'MathFin.Bachelier.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFin.Bachelier.price_europeanCall_of_isPricingMeasure_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.price_europeanCall_of_isPricingMeasure_withDensity

/-- info: 'MathFin.Bachelier.superReplicationPrice_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.superReplicationPrice_europeanCall

/-- info: 'MathFin.Bachelier.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.trim_eq_of_isPricingMeasure

/-- info: 'MathFin.Bachelier.trim_eq_of_isPricingMeasure_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.trim_eq_of_isPricingMeasure_withDensity

/-- info: 'MathFin.BivariateGaussianHyp.conditional_expectation_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BivariateGaussianHyp.conditional_expectation_formula

/-- info: 'MathFin.BlackScholes.AmericanPut.Geometry.brownianUsualMarketExerciseBoundary_strictConvexOn_afterDeadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Geometry.brownianUsualMarketExerciseBoundary_strictConvexOn_afterDeadline

/-- info: 'MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_gaps_not_completelyMonotoneFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_gaps_not_completelyMonotoneFrom

/-- info: 'MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_hypertranscendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_hypertranscendental

/-- info: 'MathFin.BlackScholes.AmericanPut.Hyper.canonicalMarketPrice_dividendPutSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Hyper.canonicalMarketPrice_dividendPutSolution

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_attained

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_contDiffAt

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_hasDerivAt_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_hasDerivAt_boundary

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_ode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_ode

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianRightAugAmericanPut_eq_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianRightAugAmericanPut_eq_raw

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualFiltration

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.bsPDiv_le_americanPutValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.bsPDiv_le_americanPutValue

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.bsPDiv_le_brownianUsualAmericanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.bsPDiv_le_brownianUsualAmericanPut

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.completedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.completedMeasure

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.expectedReward_eq_initial_iff_stopped_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.expectedReward_eq_initial_iff_stopped_martingale

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.local_price_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.local_price_ito

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.payoff_lt_brownianPerpetualPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.payoff_lt_brownianPerpetualPut

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.putRewardTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.putRewardTop

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry

/-- info: 'MathFin.Bootstrapping.boot_reprices_swapChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bootstrapping.boot_reprices_swapChain

/-- info: 'MathFin.Bootstrapping.payerSwapValue_lastCoupon_eq_zero_iff_couponBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bootstrapping.payerSwapValue_lastCoupon_eq_zero_iff_couponBond

/-- info: 'MathFin.Bootstrapping.swapBootstrap_recovers_couponBondFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bootstrapping.swapBootstrap_recovers_couponBondFactor

/-- info: 'MathFin.BracketCompensator.condExp_sq_sub_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BracketCompensator.condExp_sq_sub_bracket

/-- info: 'MathFin.BrownianQuadraticVariation.qv_equals_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BrownianQuadraticVariation.qv_equals_t

/-- info: 'MathFin.Btheta_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isBrownianOn

/-- info: 'MathFin.Btheta_isBrownianOn_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isBrownianOn_adapted

/-- info: 'MathFin.Btheta_isBrownianOn_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isBrownianOn_predictable_of_bdd

/-- info: 'MathFin.Btheta_isBrownianReal_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isBrownianReal_predictable_of_bdd

/-- info: 'MathFin.Btheta_isFilteredPreBrownian_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isFilteredPreBrownian_predictable_of_bdd

/-- info: 'MathFin.Btheta_map_eq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_map_eq_gaussianReal

/-- info: 'MathFin.Btheta_simple_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_simple_isBrownianOn

/-- info: 'MathFin.CIRSquaredOU.cirVariance_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CIRSquaredOU.cirVariance_mean

/-- info: 'MathFin.CMS.cmsCurveRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CMS.cmsCurveRate

/-- info: 'MathFin.CMS.cmsCurveRate_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CMS.cmsCurveRate_convexOn

/-- info: 'MathFin.CMS.cmsCurveRate_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CMS.cmsCurveRate_spanning

/-- info: 'MathFin.CMS.parSwapRate_update_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CMS.parSwapRate_update_eq

/-- info: 'MathFin.CVA.collateralizedExposure_brownian_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.collateralizedExposure_brownian_gaussian

/-- info: 'MathFin.CVA.cva_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.cva_gaussian

/-- info: 'MathFin.CVA.dva_eq_integral_expectedNegativeExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.dva_eq_integral_expectedNegativeExposure

/-- info: 'MathFin.CVA.expectedExposure_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.expectedExposure_of_hasLaw_gaussianReal

/-- info: 'MathFin.CVA.expectedNegativeExposure_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.expectedNegativeExposure_gaussian

/-- info: 'MathFin.CVA.integral_posPart_finsetSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.integral_posPart_finsetSum_le

/-- info: 'MathFin.CVA.potentialFutureExposure_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.potentialFutureExposure_of_hasLaw_gaussianReal

/-- info: 'MathFin.CVA.protectionLeg_eq_integral_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.protectionLeg_eq_integral_coxDefaultTime

/-- info: 'MathFin.CompletelyMixable.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CompletelyMixable.mul

/-- info: 'MathFin.ContinuousMarket.isEMM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ContinuousMarket.isEMM_noArbitrageSimple

/-- info: 'MathFin.ContinuousMarket.martingale_comp_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ContinuousMarket.martingale_comp_monotone

/-- info: 'MathFin.ContinuousMarket.sampledFiltration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ContinuousMarket.sampledFiltration

/-- info: 'MathFin.Contracts.Binomial.americanPrice_market_europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.americanPrice_market_europeanPutPayoff

/-- info: 'MathFin.Contracts.Binomial.assets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.assets

/-- info: 'MathFin.Contracts.Binomial.discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.discount

/-- info: 'MathFin.Contracts.Binomial.exists_hedge_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.exists_hedge_eq_value

/-- info: 'MathFin.Contracts.Binomial.exists_isPricingMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.exists_isPricingMeasure_iff

/-- info: 'MathFin.Contracts.Binomial.isPricingMeasure_coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.isPricingMeasure_coinFlipMeasure

/-- info: 'MathFin.Contracts.Binomial.pathPV_eq_value_add_gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.pathPV_eq_value_add_gains

/-- info: 'MathFin.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation

/-- info: 'MathFin.Contracts.Binomial.price_market_pay_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.price_market_pay_eq_binomialPrice

/-- info: 'MathFin.Contracts.Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure

/-- info: 'MathFin.Contracts.Binomial.price_upAndIn_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.price_upAndIn_market

/-- info: 'MathFin.Contracts.Binomial.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.trim_eq_of_isPricingMeasure

/-- info: 'MathFin.Contracts.Binomial.valueAtRisk_hedged_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.valueAtRisk_hedged_eq_zero

/-- info: 'MathFin.Contracts.Binomial.value_cappedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.value_cappedCall

/-- info: 'MathFin.Contracts.Binomial.value_pay_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.value_pay_eq_binomialPrice

/-- info: 'MathFin.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice

/-- info: 'MathFin.Contracts.BlackScholes.boundedReplication_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.boundedReplication_of_measurable

/-- info: 'MathFin.Contracts.BlackScholes.constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.constGirsanovMeasure

/-- info: 'MathFin.Contracts.BlackScholes.constGirsanovMeasure_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.constGirsanovMeasure_isProbabilityMeasure

/-- info: 'MathFin.Contracts.BlackScholes.continuous_girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.continuous_girsanovDriver

/-- info: 'MathFin.Contracts.BlackScholes.europeanCall_deltaHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.europeanCall_deltaHedge

/-- info: 'MathFin.Contracts.BlackScholes.europeanCall_hedge_in_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.europeanCall_hedge_in_stock

/-- info: 'MathFin.Contracts.BlackScholes.europeanCall_hedge_in_stock_eq_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.europeanCall_hedge_in_stock_eq_delta

/-- info: 'MathFin.Contracts.BlackScholes.europeanCall_selfFinancing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.europeanCall_selfFinancing

/-- info: 'MathFin.Contracts.BlackScholes.exists_admissibleGain_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.exists_admissibleGain_europeanCall

/-- info: 'MathFin.Contracts.BlackScholes.girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.girsanovDriver

/-- info: 'MathFin.Contracts.BlackScholes.hedgeDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.hedgeDelta

/-- info: 'MathFin.Contracts.BlackScholes.isPreBrownianReal_girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.isPreBrownianReal_girsanovDriver

/-- info: 'MathFin.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFin.Contracts.BlackScholes.market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.market

/-- info: 'MathFin.Contracts.BlackScholes.measurable_girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.measurable_girsanovDriver

/-- info: 'MathFin.Contracts.BlackScholes.measure_exists_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.measure_exists_drift_le

/-- info: 'MathFin.Contracts.BlackScholes.monteCarlo_european_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.monteCarlo_european_price

/-- info: 'MathFin.Contracts.BlackScholes.not_isCompleteMarket_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.not_isCompleteMarket_onGrid

/-- info: 'MathFin.Contracts.BlackScholes.pathAssets_solves_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.pathAssets_solves_sde

/-- info: 'MathFin.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_bdd

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_withDensity

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_le_americanPutValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_le_americanPutValue

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure

/-- info: 'MathFin.Contracts.BlackScholes.stockVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.stockVol

/-- info: 'MathFin.Contracts.BlackScholes.tendsto_americanPrice_market_brownianPerpetualPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.tendsto_americanPrice_market_brownianPerpetualPut

/-- info: 'MathFin.Contracts.BlackScholes.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.trim_eq_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.value_callOnMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_callOnMax

/-- info: 'MathFin.Contracts.BlackScholes.value_callOnMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_callOnMin

/-- info: 'MathFin.Contracts.BlackScholes.value_cappedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_cappedCall

/-- info: 'MathFin.Contracts.BlackScholes.value_chooser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_chooser

/-- info: 'MathFin.Contracts.BlackScholes.value_chooser_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_chooser_physical

/-- info: 'MathFin.Contracts.BlackScholes.value_digitalCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_digitalCall

/-- info: 'MathFin.Contracts.BlackScholes.value_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_europeanCall

/-- info: 'MathFin.Contracts.BlackScholes.value_europeanCall_pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_europeanCall_pathAssets

/-- info: 'MathFin.Contracts.BlackScholes.value_europeanCall_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_europeanCall_physical

/-- info: 'MathFin.Contracts.BlackScholes.value_europeanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_europeanPut

/-- info: 'MathFin.Contracts.BlackScholes.value_exchangeOption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_exchangeOption

/-- info: 'MathFin.Contracts.BlackScholes.value_geomAsianCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_geomAsianCall

/-- info: 'MathFin.Contracts.BlackScholes.value_geomAsianCall_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_geomAsianCall_physical

/-- info: 'MathFin.Contracts.BlackScholes.value_physical_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_physical_eq_riskNeutral

/-- info: 'MathFin.Contracts.BlackScholes.value_powerCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_powerCall

/-- info: 'MathFin.Contracts.Contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract

/-- info: 'MathFin.Contracts.Contract.exists_unique_hedge_in_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.exists_unique_hedge_in_price

/-- info: 'MathFin.Contracts.Contract.integrable_pathPV_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.integrable_pathPV_of_bounded

/-- info: 'MathFin.Contracts.Contract.pathPV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.pathPV

/-- info: 'MathFin.Contracts.Contract.pathPV_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.pathPV_both

/-- info: 'MathFin.Contracts.Contract.value_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.value_both

/-- info: 'MathFin.Contracts.Contract.value_deliverAsset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.value_deliverAsset

/-- info: 'MathFin.Contracts.Contract.value_eq_of_pathPV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.value_eq_of_pathPV_eq

/-- info: 'MathFin.Contracts.DiscreteMarket.exists_isPricingMeasure_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.DiscreteMarket.exists_isPricingMeasure_parity

/-- info: 'MathFin.Contracts.DiscreteMarket.noArbitrage_iff_exists_isPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.DiscreteMarket.noArbitrage_iff_exists_isPricingMeasure_of_finite

/-- info: 'MathFin.Contracts.HasCashflows.pathPV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.HasCashflows.pathPV

/-- info: 'MathFin.Contracts.Merton.calibration_existsUnique_market_equityVolatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.calibration_existsUnique_market_equityVolatility

/-- info: 'MathFin.Contracts.Merton.creditSpread_defaultableZCB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.creditSpread_defaultableZCB

/-- info: 'MathFin.Contracts.Merton.equityGain_isStronglyPredictable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.equityGain_isStronglyPredictable

/-- info: 'MathFin.Contracts.Merton.equityVolatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.equityVolatility

/-- info: 'MathFin.Contracts.Merton.equity_dynamics_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.equity_dynamics_physical

/-- info: 'MathFin.Contracts.Merton.merton_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.merton_market

/-- info: 'MathFin.Contracts.Payoff.IsPiecewiseLinear.pathPV_staticHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Payoff.IsPiecewiseLinear.pathPV_staticHedge

/-- info: 'MathFin.Contracts.Payoff.measurable_eval_of_obsList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Payoff.measurable_eval_of_obsList_le

/-- info: 'MathFin.Contracts.SwapModel.cmsCurveRate_integral_le_forwardSwapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.SwapModel.cmsCurveRate_integral_le_forwardSwapRate

/-- info: 'MathFin.Contracts.SwapModel.cms_adjustment_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.SwapModel.cms_adjustment_linear

/-- info: 'MathFin.Contracts.SwapModel.integral_swapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.SwapModel.integral_swapRate

/-- info: 'MathFin.Contracts.SwapModel.value_cmsSwaplet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.SwapModel.value_cmsSwaplet_eq

/-- info: 'MathFin.Contracts.SwapModel.zeroCurve_mul_forwardSwapRate_le_value_cmsSwaplet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.SwapModel.zeroCurve_mul_forwardSwapRate_le_value_cmsSwaplet

/-- info: 'MathFin.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFin.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFin.Contracts.bermudanSwaption_eq_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.bermudanSwaption_eq_integral_snellEnvelope

/-- info: 'MathFin.Contracts.bermudanValue_eq_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.bermudanValue_eq_integral_snellEnvelope

/-- info: 'MathFin.Contracts.bondPrice_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.bondPrice_gsr

/-- info: 'MathFin.Contracts.bondPrice_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.bondPrice_hullWhite

/-- info: 'MathFin.Contracts.bondPrice_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.bondPrice_vasicek

/-- info: 'MathFin.Contracts.callableBond_eq_neg_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.callableBond_eq_neg_integral_snellEnvelope

/-- info: 'MathFin.Contracts.callableBond_le_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.callableBond_le_straight

/-- info: 'MathFin.Contracts.cap_sub_floor_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.cap_sub_floor_equiv

/-- info: 'MathFin.Contracts.cappedCall_payoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.cappedCall_payoff_eq

/-- info: 'MathFin.Contracts.cashflows_autocallUnit_of_firstAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.cashflows_autocallUnit_of_firstAbove

/-- info: 'MathFin.Contracts.europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.europeanCall

/-- info: 'MathFin.Contracts.europeanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.europeanPut

/-- info: 'MathFin.Contracts.europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.europeanPutPayoff

/-- info: 'MathFin.Contracts.exists_rule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.exists_rule_eq

/-- info: 'MathFin.Contracts.expectedShortfall_loss_both_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.expectedShortfall_loss_both_le

/-- info: 'MathFin.Contracts.forwardStartCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.forwardStartCall

/-- info: 'MathFin.Contracts.map_eq_of_trancheLeg_values_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.map_eq_of_trancheLeg_values_eq

/-- info: 'MathFin.Contracts.pathPV_fixedFlows_yieldDiscount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.pathPV_fixedFlows_yieldDiscount

/-- info: 'MathFin.Contracts.pathPV_fixedFlows_zcbFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.pathPV_fixedFlows_zcbFormula

/-- info: 'MathFin.Contracts.scenarioAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.scenarioAt

/-- info: 'MathFin.Contracts.tendsto_binomial_value_digitalCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.tendsto_binomial_value_digitalCall

/-- info: 'MathFin.Contracts.tendsto_binomial_value_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.tendsto_binomial_value_europeanCall

/-- info: 'MathFin.Contracts.tendsto_cdsLossesGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.tendsto_cdsLossesGrid

/-- info: 'MathFin.Contracts.tendsto_value_cdsBuyer_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.tendsto_value_cdsBuyer_coxDefaultTime

/-- info: 'MathFin.Contracts.tendsto_value_cdsProtectionLeg_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.tendsto_value_cdsProtectionLeg_coxDefaultTime

/-- info: 'MathFin.Contracts.valueAtRisk_loss_europeanCall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.valueAtRisk_loss_europeanCall_le

/-- info: 'MathFin.Contracts.value_autocallUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_autocallUnit

/-- info: 'MathFin.Contracts.value_bondPut_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_bondPut_gsr

/-- info: 'MathFin.Contracts.value_bondPut_gsr_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_bondPut_gsr_self

/-- info: 'MathFin.Contracts.value_bondPut_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_bondPut_hullWhite

/-- info: 'MathFin.Contracts.value_bondPut_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_bondPut_vasicek

/-- info: 'MathFin.Contracts.value_boxSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_boxSpread

/-- info: 'MathFin.Contracts.value_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cap

/-- info: 'MathFin.Contracts.value_cap_eq_bondPuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cap_eq_bondPuts

/-- info: 'MathFin.Contracts.value_cap_sub_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cap_sub_floor

/-- info: 'MathFin.Contracts.value_caplet_black76_forwardRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_caplet_black76_forwardRate

/-- info: 'MathFin.Contracts.value_caplet_eq_bondPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_caplet_eq_bondPut

/-- info: 'MathFin.Contracts.value_caplet_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_caplet_gsr

/-- info: 'MathFin.Contracts.value_caplet_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_caplet_hullWhite

/-- info: 'MathFin.Contracts.value_caplet_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_caplet_vasicek

/-- info: 'MathFin.Contracts.value_cdsAccrualLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsAccrualLeg

/-- info: 'MathFin.Contracts.value_cdsBuyerAccrual_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyerAccrual_mark

/-- info: 'MathFin.Contracts.value_cdsBuyerAccrual_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyerAccrual_sub

/-- info: 'MathFin.Contracts.value_cdsBuyer_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyer_coxDefaultTime

/-- info: 'MathFin.Contracts.value_cdsPremiumLegAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsPremiumLegAccrual

/-- info: 'MathFin.Contracts.value_cdsProtectionAtDefault_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsProtectionAtDefault_coxDefaultTime

/-- info: 'MathFin.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual

/-- info: 'MathFin.Contracts.value_cmsCaplet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cmsCaplet

/-- info: 'MathFin.Contracts.value_europeanCall_eq_assetOrNothing_sub_digital' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_europeanCall_eq_assetOrNothing_sub_digital

/-- info: 'MathFin.Contracts.value_europeanCall_sub_put_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_europeanCall_sub_put_of_martingale

/-- info: 'MathFin.Contracts.value_fixedFlows_eq_zeroCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_eq_zeroCurve

/-- info: 'MathFin.Contracts.value_fixedFlows_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_gsr

/-- info: 'MathFin.Contracts.value_fixedFlows_hjm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_hjm

/-- info: 'MathFin.Contracts.value_fixedFlows_hjm_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_hjm_flat

/-- info: 'MathFin.Contracts.value_fixedFlows_hjm_of_driftCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_hjm_of_driftCondition

/-- info: 'MathFin.Contracts.value_fixedFlows_hoLee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_hoLee

/-- info: 'MathFin.Contracts.value_fixedFlows_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_hullWhite

/-- info: 'MathFin.Contracts.value_fixedFlows_twoFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_twoFactor

/-- info: 'MathFin.Contracts.value_fixedFlows_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_vasicek

/-- info: 'MathFin.Contracts.value_floorlet_black76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_floorlet_black76

/-- info: 'MathFin.Contracts.value_forward_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_forward_of_martingale

/-- info: 'MathFin.Contracts.value_le_bermudanValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_le_bermudanValue

/-- info: 'MathFin.Contracts.value_payerSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwap

/-- info: 'MathFin.Contracts.value_payerSwap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwap_eq_zero_iff

/-- info: 'MathFin.Contracts.value_payerSwap_one_eq_fraValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwap_one_eq_fraValue

/-- info: 'MathFin.Contracts.value_payerSwaption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwaption

/-- info: 'MathFin.Contracts.value_payerSwaption_black_forwardSwapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwaption_black_forwardSwapRate

/-- info: 'MathFin.Contracts.value_payerSwaption_le_bermudanSwaption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwaption_le_bermudanSwaption

/-- info: 'MathFin.Contracts.value_scale_cdsProtectionAtDefault_sub_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_scale_cdsProtectionAtDefault_sub_pay

/-- info: 'MathFin.Contracts.value_trancheLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_trancheLeg

/-- info: 'MathFin.Contracts.value_trancheLeg_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_trancheLeg_oneFactorPD

/-- info: 'MathFin.Contracts.value_treasuryRecoveryBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_treasuryRecoveryBond

/-- info: 'MathFin.Contracts.value_upAndIn_add_upAndOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_upAndIn_add_upAndOut

/-- info: 'MathFin.Cox.cox_mixedSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_mixedSurvival_ge_meanIntensitySurvival

/-- info: 'MathFin.Cox.cox_mixingSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_mixingSurvival_ge_meanIntensitySurvival

/-- info: 'MathFin.Cox.cox_mixingSurvival_gt_or_intensityConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_mixingSurvival_gt_or_intensityConst

/-- info: 'MathFin.CubicSpline.exists_unique_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CubicSpline.exists_unique_moments

/-- info: 'MathFin.CubicSpline.exists_unique_natural_spline_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CubicSpline.exists_unique_natural_spline_moments

/-- info: 'MathFin.DCF.BinomialCashFlows.proportional_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.BinomialCashFlows.proportional_value

/-- info: 'MathFin.DCF.ConstantCostCounterexample.globally_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.ConstantCostCounterexample.globally_equivalent

/-- info: 'MathFin.DCF.ConstantCostCounterexample.pricing_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.ConstantCostCounterexample.pricing_step

/-- info: 'MathFin.DCF.ConstantCostCounterexample.riskNeutral_transversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.ConstantCostCounterexample.riskNeutral_transversal

/-- info: 'MathFin.DCF.ConstantCostCounterexample.subjective_infinite_DCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.ConstantCostCounterexample.subjective_infinite_DCF

/-- info: 'MathFin.DCF.ConstantCostCounterexample.subjective_residual_not_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.ConstantCostCounterexample.subjective_residual_not_zero

/-- info: 'MathFin.DCF.TrinomialExample.cashFlow_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.TrinomialExample.cashFlow_martingale

/-- info: 'MathFin.DCF.TrinomialExample.solution_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.TrinomialExample.solution_exists

/-- info: 'MathFin.DCF.TwoPeriodExample.value_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.TwoPeriodExample.value_one

/-- info: 'MathFin.DCF.TwoPeriodExample.value_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.TwoPeriodExample.value_zero

/-- info: 'MathFin.DCF.gordon_growth_iff_transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.gordon_growth_iff_transversality

/-- info: 'MathFin.DCF.isEMM_discountedGains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.isEMM_discountedGains_iff

/-- info: 'MathFin.DCF.milesEzzell_from_unlevered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.milesEzzell_from_unlevered

/-- info: 'MathFin.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral

/-- info: 'MathFin.DCF.priceAt_eq_of_discountedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.priceAt_eq_of_discountedGains

/-- info: 'MathFin.DCF.valuation_equivalence_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuation_equivalence_finite

/-- info: 'MathFin.DCF.valuation_equivalence_perpetual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuation_equivalence_perpetual

/-- info: 'MathFin.DCF.valuation_under_subjective_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuation_under_subjective_measure

/-- info: 'MathFin.DCF.valuation_under_subjective_measure_zero_constRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuation_under_subjective_measure_zero_constRate

/-- info: 'MathFin.DeFi.Compound.borrowIndex_le_inv_zcbFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.Compound.borrowIndex_le_inv_zcbFormula

/-- info: 'MathFin.DeFi.Compound.exchangeRate_accrued_eq_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.Compound.exchangeRate_accrued_eq_mul_iff

/-- info: 'MathFin.DeFi.Compound.tendsto_borrowIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.Compound.tendsto_borrowIndex

/-- info: 'MathFin.DeFi.Dai.debt_mul_zcbFormula_log_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.Dai.debt_mul_zcbFormula_log_eq

/-- info: 'MathFin.DeFi.arbitragePresent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.arbitragePresent_iff

/-- info: 'MathFin.DeFi.clHistoricalVaR_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.clHistoricalVaR_const_mul

/-- info: 'MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk

/-- info: 'MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue

/-- info: 'MathFin.DeFi.clHistoricalVaR_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.clHistoricalVaR_le_value

/-- info: 'MathFin.DeFi.constantMeanInvariant_two_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.constantMeanInvariant_two_sq_eq

/-- info: 'MathFin.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff

/-- info: 'MathFin.DeFi.coveredCall_sub_v3PositionValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.coveredCall_sub_v3PositionValue

/-- info: 'MathFin.DeFi.eval_constantMeanPayoff_eq_reserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.eval_constantMeanPayoff_eq_reserves

/-- info: 'MathFin.DeFi.hasDerivAt_swapOut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.hasDerivAt_swapOut_zero

/-- info: 'MathFin.DeFi.impermanentLoss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.impermanentLoss_eq

/-- info: 'MathFin.DeFi.impermanentLoss_eq_neg_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.impermanentLoss_eq_neg_sq

/-- info: 'MathFin.DeFi.impermanentLoss_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.impermanentLoss_eq_zero_iff

/-- info: 'MathFin.DeFi.impermanentLoss_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.impermanentLoss_nonpos

/-- info: 'MathFin.DeFi.lvr_constantProduct_eq_sigma_sq_over_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.lvr_constantProduct_eq_sigma_sq_over_eight

/-- info: 'MathFin.DeFi.price_constantMeanPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.price_constantMeanPayoff

/-- info: 'MathFin.DeFi.price_constantMeanPayoff_eq_hodl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.price_constantMeanPayoff_eq_hodl

/-- info: 'MathFin.DeFi.price_lpPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.price_lpPayoff

/-- info: 'MathFin.DeFi.spotPrice_two_eq_internalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.spotPrice_two_eq_internalPrice

/-- info: 'MathFin.DeFi.swapOut_two_eq_swapOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.swapOut_two_eq_swapOutput

/-- info: 'MathFin.DeFi.swap_preserves_constantMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.swap_preserves_constantMean

/-- info: 'MathFin.DeFi.v3PositionValue_at_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.v3PositionValue_at_lower

/-- info: 'MathFin.DeFi.v3PositionValue_at_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.v3PositionValue_at_upper

/-- info: 'MathFin.DeFi.v3PositionValue_eq_coveredCall_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.v3PositionValue_eq_coveredCall_of_le

/-- info: 'MathFin.DeFi.v3PositionValue_eq_coveredCall_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.v3PositionValue_eq_coveredCall_of_lt

/-- info: 'MathFin.DeFi.v3PositionValue_le_coveredCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.v3PositionValue_le_coveredCall

/-- info: 'MathFin.DiscreteVaR.condTailMean_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DiscreteVaR.condTailMean_one_bond

/-- info: 'MathFin.DiscreteVaR.finiteES_eq_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DiscreteVaR.finiteES_eq_expectedShortfall

/-- info: 'MathFin.DiscreteVaR.finiteES_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DiscreteVaR.finiteES_one_bond

/-- info: 'MathFin.DiscreteVaR.oneL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DiscreteVaR.oneL

/-- info: 'MathFin.DiscreteVaR.oneQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DiscreteVaR.oneQ

/-- info: 'MathFin.DiscreteVaR.valueAtRisk_ofWeights_subadditivity_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DiscreteVaR.valueAtRisk_ofWeights_subadditivity_fails

/-- info: 'MathFin.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero

/-- info: 'MathFin.Dupire.dupire_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Dupire.dupire_pointwise

/-- info: 'MathFin.Dupire.dupire_pointwise_discounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Dupire.dupire_pointwise_discounted

/-- info: 'MathFin.ErlangSum.sum_iidExp_law_gammaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ErlangSum.sum_iidExp_law_gammaMeasure

/-- info: 'MathFin.Execution.condExp_payoff_eq_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.condExp_payoff_eq_quote

/-- info: 'MathFin.Execution.gmQuote_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.gmQuote_isPricingMeasure

/-- info: 'MathFin.Execution.isPricingMeasure_toMarket_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.isPricingMeasure_toMarket_condExp

/-- info: 'MathFin.Execution.measureReal_mul_ask_add_measureReal_mul_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.measureReal_mul_ask_add_measureReal_mul_bid

/-- info: 'MathFin.Execution.spread_pos_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.spread_pos_of_model

/-- info: 'MathFin.Execution.spread_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.spread_pos_witness

/-- info: 'MathFin.FeynmanKacDiffusion.expectation_discounted_eq_of_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FeynmanKacDiffusion.expectation_discounted_eq_of_pde

/-- info: 'MathFin.FeynmanKacHeatEquation.feynmanKac_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FeynmanKacHeatEquation.feynmanKac_boundary

/-- info: 'MathFin.FeynmanKacHeatEquation.feynmanU_eq_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FeynmanKacHeatEquation.feynmanU_eq_expectation

/-- info: 'MathFin.FilteredIto.CommonIto.feynman_kac_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIto.feynman_kac_family

/-- info: 'MathFin.FilteredIto.CommonIto.feynman_kac_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIto.feynman_kac_sde

/-- info: 'MathFin.FilteredIto.CommonIto.ito_formula_localised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIto.ito_formula_localised

/-- info: 'MathFin.FilteredIto.CommonIto.ito_formula_stochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIto.ito_formula_stochasticIntegral

/-- info: 'MathFin.FilteredIto.CommonLift.lifted_modification_isStochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonLift.lifted_modification_isStochasticIntegral

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcessLp_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcessLp_l2_continuous

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isLocalMartingale

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isMartingale

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isometry_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isometry_time

/-- info: 'MathFin.FilteredIto.CommonProcess.memLp_itoSimpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.memLp_itoSimpleProcess

/-- info: 'MathFin.FilteredIto.exists_continuous_lipschitz_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.exists_continuous_lipschitz_sde

/-- info: 'MathFin.FiniteMarkov.existsUnique_isStationary_of_isIrreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.existsUnique_isStationary_of_isIrreducible

/-- info: 'MathFin.FiniteMarkov.finite_chain_ergodicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.finite_chain_ergodicity

/-- info: 'MathFin.FiniteMarkov.tendsto_integral_sq_timeAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.tendsto_integral_sq_timeAverage

/-- info: 'MathFin.FiniteMarkov.tendsto_pow_of_isStationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.tendsto_pow_of_isStationary

/-- info: 'MathFin.ForwardSmile.dupireRatio_sqrt_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ForwardSmile.dupireRatio_sqrt_slope

/-- info: 'MathFin.ForwardSmile.dupireRatio_sqrt_slope_eq_mul_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ForwardSmile.dupireRatio_sqrt_slope_eq_mul_skew

/-- info: 'MathFin.ForwardSmile.tendsto_dupireRatio_sqrt_slope_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ForwardSmile.tendsto_dupireRatio_sqrt_slope_nhdsGT_zero

/-- info: 'MathFin.Funding.tendsto_fundedUnitRoll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Funding.tendsto_fundedUnitRoll

/-- info: 'MathFin.Funding.unitStream_eq_cdsAnnuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Funding.unitStream_eq_cdsAnnuity

/-- info: 'MathFin.GammaPoissonMixturePgf.mgf_id_gammaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.GammaPoissonMixturePgf.mgf_id_gammaMeasure

/-- info: 'MathFin.GarchEwma.ewmaVar_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.GarchEwma.ewmaVar_valueAtRisk

/-- info: 'MathFin.HJM.HJMModel.drift_of_const_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.drift_of_const_vol

/-- info: 'MathFin.HJM.HJMModel.drift_of_exp_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.drift_of_exp_vol

/-- info: 'MathFin.HJM.HJMModel.integral_discount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.integral_discount_eq

/-- info: 'MathFin.HJM.HJMModel.integral_discount_eq_of_detVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.integral_discount_eq_of_detVol

/-- info: 'MathFin.HJM.HJMModel.log_bond_dynamics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.log_bond_dynamics

/-- info: 'MathFin.HJM.HJMModel.log_bond_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.log_bond_eq

/-- info: 'MathFin.HJM.HJMModel.starDrift_eq_half_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.HJMModel.starDrift_eq_half_sq_iff

/-- info: 'MathFin.HJM.continuous_hoLeeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.continuous_hoLeeCurve

/-- info: 'MathFin.HJM.hoLee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.hoLee

/-- info: 'MathFin.HJM.hoLeeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.hoLeeCurve

/-- info: 'MathFin.HJM.hoLee_bond_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.hoLee_bond_affine

/-- info: 'MathFin.HJM.hoLee_integral_discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.hoLee_integral_discount

/-- info: 'MathFin.HJM.hoLee_integral_discount_eq_shortRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HJM.hoLee_integral_discount_eq_shortRate

/-- info: 'MathFin.Heston.CommonAffineTransform.IsHestonState.charFun_bates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.IsHestonState.charFun_bates

/-- info: 'MathFin.Heston.CommonAffineTransform.IsHestonState.feynman_kac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.IsHestonState.feynman_kac

/-- info: 'MathFin.Heston.CommonAffineTransform.exists_hestonState_charFun_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.exists_hestonState_charFun_trap

/-- info: 'MathFin.Heston.globalAffineTransform_eq_hestonTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.globalAffineTransform_eq_hestonTransform

/-- info: 'MathFin.Heston.hestonDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonDisc

/-- info: 'MathFin.Heston.hestonTransform_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTransform_pde

/-- info: 'MathFin.Heston.hestonTransform_terminal_eq_mgf_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTransform_terminal_eq_mgf_dirac

/-- info: 'MathFin.Heston.hestonTrapC_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTrapC_ofReal

/-- info: 'MathFin.Heston.hestonTrapD_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTrapD_ofReal

/-- info: 'MathFin.Heston.hestonTrapTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTrapTransform

/-- info: 'MathFin.Heston.tendsto_hestonProfile_smallVolOfVol_blackScholes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.tendsto_hestonProfile_smallVolOfVol_blackScholes

/-- info: 'MathFin.HoLee.bondA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HoLee.bondA

/-- info: 'MathFin.HoLee.bondPrice_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HoLee.bondPrice_affine

/-- info: 'MathFin.HullWhite.forwardMeasure_shortRate_mean_eq_forwardCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HullWhite.forwardMeasure_shortRate_mean_eq_forwardCurve

/-- info: 'MathFin.HullWhite.integral_shortRate_sub_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HullWhite.integral_shortRate_sub_forwardMeasure

/-- info: 'MathFin.HullWhite.integratedRate_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HullWhite.integratedRate_condExp

/-- info: 'MathFin.HullWhite.reprices_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HullWhite.reprices_curve

/-- info: 'MathFin.Inflation.Convexity.integral_exp_hwD_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.Convexity.integral_exp_hwD_forwardMeasure

/-- info: 'MathFin.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price

/-- info: 'MathFin.Inflation.JarrowYildirim.jyYoyPayment_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.JarrowYildirim.jyYoyPayment_price

/-- info: 'MathFin.Inflation.JarrowYildirim.jyZcCaplet_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.JarrowYildirim.jyZcCaplet_price

/-- info: 'MathFin.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure

/-- info: 'MathFin.Inflation.KernelGap.forwardMeasure_mean_eq_add_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.KernelGap.forwardMeasure_mean_eq_add_cov

/-- info: 'MathFin.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap

/-- info: 'MathFin.IsBLPosteriorMean.blLoss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsBLPosteriorMean.blLoss_le

/-- info: 'MathFin.IsCompleteMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsCompleteMarket

/-- info: 'MathFin.IsCompoundPoisson.integral_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsCompoundPoisson.integral_compoundSum

/-- info: 'MathFin.IsCompoundPoisson.variance_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsCompoundPoisson.variance_compoundSum

/-- info: 'MathFin.IsCopula.sum_sub_le_measureReal_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsCopula.sum_sub_le_measureReal_Iic

/-- info: 'MathFin.IsEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsEMM

/-- info: 'MathFin.IsEMM.noArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsEMM.noArbitrage

/-- info: 'MathFin.IsEMM.of_condExp_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsEMM.of_condExp_succ

/-- info: 'MathFin.IsEMM.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsEMM.sampled

/-- info: 'MathFin.IsL2SolutionPair.uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsL2SolutionPair.uniqueness

/-- info: 'MathFin.IsMackRow.condExp_chainPrediction_succ_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsMackRow.condExp_chainPrediction_succ_sub

/-- info: 'MathFin.IsMackRow.condExp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsMackRow.condExp_eq

/-- info: 'MathFin.IsMackRow.isEMM_chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsMackRow.isEMM_chainPrediction

/-- info: 'MathFin.IsNormalizedCallPrice.putRatioSq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.putRatioSq_tendsto

/-- info: 'MathFin.IsNormalizedCallPrice.putRatio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.putRatio_tendsto

/-- info: 'MathFin.IsNormalizedCallPrice.smallStrikeIntegral_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.smallStrikeIntegral_diverge

/-- info: 'MathFin.IsNormalizedCallPrice.stripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.stripTail_le

/-- info: 'MathFin.IsPoissonProcess.interarrival_iid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsPoissonProcess.interarrival_iid

/-- info: 'MathFin.ItoFormulaAdapted.adaptedItoProcess_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.adaptedItoProcess_ae_eq

/-- info: 'MathFin.ItoFormulaAdapted.ae_continuousOn_adaptedItoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ae_continuousOn_adaptedItoProcess

/-- info: 'MathFin.ItoFormulaAdapted.exists_localMartingale_ito_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.exists_localMartingale_ito_formula

/-- info: 'MathFin.ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_local_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_local_le

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_td_against' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_td_against

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_td_local_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_td_local_le

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_two_factor_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_two_factor_process

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_C2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_C2_le

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_C2_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_C2_process

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_le

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_process

/-- info: 'MathFin.ItoFormulaAdapted.ito_product_rule_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_product_rule_process

/-- info: 'MathFin.ItoFormulaAdapted.tendstoInMeasure_riemannStieltjes_itoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.tendstoInMeasure_riemannStieltjes_itoIntegral

/-- info: 'MathFin.ItoIntegralAgainstMartingale.bracketMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.bracketMeasure

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainstCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainstCLM

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral

/-- info: 'MathFin.ItoIntegralCovariation.covariation_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCovariation.covariation_itoIntegralCLM

/-- info: 'MathFin.ItoIntegralL2.itoIntegralL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralL2.itoIntegralL2_norm

/-- info: 'MathFin.ItoIntegralL2.timeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralL2.timeMeasure

/-- info: 'MathFin.ItoIntegralLocalised.ae_continuousOn_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_continuousOn_localItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.ae_continuousOn_predItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_continuousOn_predItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.ae_localItoIntegral_eq_itoContinuousMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_localItoIntegral_eq_itoContinuousMod

/-- info: 'MathFin.ItoIntegralLocalised.ae_localItoIntegral_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_localItoIntegral_eq_of_le

/-- info: 'MathFin.ItoIntegralLocalised.ae_predItoIntegral_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_predItoIntegral_congr

/-- info: 'MathFin.ItoIntegralLocalised.ae_predItoIntegral_eq_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_predItoIntegral_eq_localItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_localItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_predItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_predItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.predItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.predItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.stronglyAdapted_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.stronglyAdapted_localItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.stronglyAdapted_predItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.stronglyAdapted_predItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannStieltjes_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannStieltjes_localItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannσ_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannσ_localItoIntegral

/-- info: 'MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannσ_predItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannσ_predItoIntegral

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.exists_continuous_modification_itoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.exists_continuous_modification_itoProcess

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_isMartingale

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_l2_continuous

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_sq

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_terminal

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcess_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcess_ae_eq

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcess_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcess_isMartingale

/-- info: 'MathFin.ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification

/-- info: 'MathFin.ItoLocalMartingaleInfinite.exists_continuous_localMartingale_modification_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoLocalMartingaleInfinite.exists_continuous_localMartingale_modification_infinite

/-- info: 'MathFin.ItoProcessQV.tendsto_qv_ito_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoProcessQV.tendsto_qv_ito_process

/-- info: 'MathFin.JumpDiffusion.exists_isPricingMeasure_price_call_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusion.exists_isPricingMeasure_price_call_ne

/-- info: 'MathFin.JumpDiffusion.isPricingMeasure_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusion.isPricingMeasure_esscher

/-- info: 'MathFin.JumpDiffusion.price_europeanCall_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusion.price_europeanCall_esscher

/-- info: 'MathFin.JumpDiffusionHyp.call_eq_integral_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_eq_integral_bsCallFormula

/-- info: 'MathFin.JumpDiffusionHyp.call_eq_integral_infinitePi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_eq_integral_infinitePi

/-- info: 'MathFin.JumpDiffusionHyp.call_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_eq_mertonCallPrice

/-- info: 'MathFin.JumpDiffusionHyp.call_poisson_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_poisson_mixture

/-- info: 'MathFin.JumpDiffusionHyp.discounted_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.discounted_terminal

/-- info: 'MathFin.JumpDiffusionHyp.discounted_terminal_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.discounted_terminal_eq_iff

/-- info: 'MathFin.JumpDiffusionHyp.discounted_terminal_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.discounted_terminal_merton

/-- info: 'MathFin.JumpDiffusionHyp.impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.impliedVol_gt

/-- info: 'MathFin.JumpDiffusionHyp.jumpCounts_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.jumpCounts_split

/-- info: 'MathFin.JumpDiffusionHyp.put_eq_mertonPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.put_eq_mertonPutPrice

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call_eq_merton

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call_eq_mertonCallPrice

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call_impliedVol_gt

/-- info: 'MathFin.JumpDiffusionProcess.condExp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_comp

/-- info: 'MathFin.JumpDiffusionProcess.condExp_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_put

/-- info: 'MathFin.JumpDiffusionProcess.condExp_put_eq_mertonPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_put_eq_mertonPutPrice

/-- info: 'MathFin.JumpDiffusionProcess.condExp_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_rpow

/-- info: 'MathFin.JumpDiffusionProcess.hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.hasLaw

/-- info: 'MathFin.JumpDiffusionProcess.integral_logContract_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.integral_logContract_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.integral_sum_sq_increment_equipartition

/-- info: 'MathFin.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.martingale_exp_const_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.martingale_exp_const_mul_sub

/-- info: 'MathFin.JumpDiffusionProcess.martingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.martingale_iff

/-- info: 'MathFin.JumpDiffusionProcess.martingale_iff_kou' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.martingale_iff_kou

/-- info: 'MathFin.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition

/-- info: 'MathFin.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.tendsto_variance_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.tendsto_variance_sum_sq_increment_equipartition

/-- info: 'MathFin.JumpDiffusionProcess.variance_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.variance_sum_sq_increment_equipartition

/-- info: 'MathFin.LSV.cointossM_atm_lt_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LSV.cointossM_atm_lt_uncond

/-- info: 'MathFin.LSV.cointossM_comp_ae_eq_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LSV.cointossM_comp_ae_eq_condExp

/-- info: 'MathFin.LSV.cointossM_eq_strike_convexity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LSV.cointossM_eq_strike_convexity

/-- info: 'MathFin.LSV.cointossM_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LSV.cointossM_nonconstant

/-- info: 'MathFin.LSV.cointossM_wing_limit_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LSV.cointossM_wing_limit_atTop

/-- info: 'MathFin.LevyCharacterization.isBrownianReal_of_localMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LevyCharacterization.isBrownianReal_of_localMartingale

/-- info: 'MathFin.LevyCharacterization.isFilteredPreBrownian_of_localMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LevyCharacterization.isFilteredPreBrownian_of_localMartingale

/-- info: 'MathFin.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure

/-- info: 'MathFin.Market.IsPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure

/-- info: 'MathFin.Market.IsPricingMeasure.abs_sharpeRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.abs_sharpeRatio_le

/-- info: 'MathFin.Market.IsPricingMeasure.capm_of_affine_sdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.capm_of_affine_sdf

/-- info: 'MathFin.Market.IsPricingMeasure.existsUnique_impliedVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.existsUnique_impliedVol

/-- info: 'MathFin.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary

/-- info: 'MathFin.Market.IsPricingMeasure.exists_isEquivProbMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.exists_isEquivProbMeasure

/-- info: 'MathFin.Market.IsPricingMeasure.exists_isNormalizedCallPrice_price_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.exists_isNormalizedCallPrice_price_pay

/-- info: 'MathFin.Market.IsPricingMeasure.expectedLogStripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.expectedLogStripTail_le

/-- info: 'MathFin.Market.IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance

/-- info: 'MathFin.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall

/-- info: 'MathFin.Market.IsPricingMeasure.integral_eq_carrMadan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_eq_carrMadan

/-- info: 'MathFin.Market.IsPricingMeasure.integral_eq_gammaSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_eq_gammaSwap

/-- info: 'MathFin.Market.IsPricingMeasure.integral_log_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_log_eq_strip

/-- info: 'MathFin.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one

/-- info: 'MathFin.Market.IsPricingMeasure.isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.isNormalizedCallPrice

/-- info: 'MathFin.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope

/-- info: 'MathFin.Market.IsPricingMeasure.monteCarlo_european' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.monteCarlo_european

/-- info: 'MathFin.Market.IsPricingMeasure.of_pricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.of_pricesGainsAtZero

/-- info: 'MathFin.Market.IsPricingMeasure.of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.of_trim_eq

/-- info: 'MathFin.Market.IsPricingMeasure.price_pay_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.price_pay_obs

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_contract

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_terminalClaim_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_terminalClaim_onGrid

/-- info: 'MathFin.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal

/-- info: 'MathFin.Market.IsStockPriceModel.measure_lt_asset_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsStockPriceModel.measure_lt_asset_ne_zero

/-- info: 'MathFin.Market.IsStockPriceModel.of_frequently_price_europeanCall_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsStockPriceModel.of_frequently_price_europeanCall_pos

/-- info: 'MathFin.Market.IsStockPriceModel.price_pay_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsStockPriceModel.price_pay_obs

/-- info: 'MathFin.Market.absolutelyContinuous_of_forall_trim_revealedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.absolutelyContinuous_of_forall_trim_revealedSpace

/-- info: 'MathFin.Market.absolutelyContinuous_trim_revealedSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.absolutelyContinuous_trim_revealedSpace_iff

/-- info: 'MathFin.Market.continuousGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.continuousGains

/-- info: 'MathFin.Market.deflatedVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.deflatedVector

/-- info: 'MathFin.Market.deflator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.deflator

/-- info: 'MathFin.Market.existsUnique_pricingLaw_iff_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.existsUnique_pricingLaw_iff_replication

/-- info: 'MathFin.Market.exists_isPricingMeasure_revealed_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_isPricingMeasure_revealed_not_integrable

/-- info: 'MathFin.Market.exists_isPricingMeasure_with_prices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_isPricingMeasure_with_prices_iff

/-- info: 'MathFin.Market.exists_isStockPriceModel_map_asset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_isStockPriceModel_map_asset_eq

/-- info: 'MathFin.Market.exists_priceAt_of_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_priceAt_of_boundedReplication

/-- info: 'MathFin.Market.forall_isPricingMeasure_revealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.forall_isPricingMeasure_revealed_iff

/-- info: 'MathFin.Market.forall_isPricingMeasure_revealed_iff_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.forall_isPricingMeasure_revealed_iff_of_nonneg

/-- info: 'MathFin.Market.integrable_of_isPricingMeasure_revealed_of_negPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.integrable_of_isPricingMeasure_revealed_of_negPart

/-- info: 'MathFin.Market.integrable_of_isPricingMeasure_revealed_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.integrable_of_isPricingMeasure_revealed_of_nonneg

/-- info: 'MathFin.Market.intervalFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.intervalFiltration

/-- info: 'MathFin.Market.isLeast_superhedge_sSup_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.isLeast_superhedge_sSup_price

/-- info: 'MathFin.Market.isPricingMeasure_revealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.isPricingMeasure_revealed_iff

/-- info: 'MathFin.Market.limsup_impliedVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.limsup_impliedVol_eq

/-- info: 'MathFin.Market.limsup_impliedVol_eq_piterbargValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.limsup_impliedVol_eq_piterbargValue

/-- info: 'MathFin.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw

/-- info: 'MathFin.Market.noArbitrage_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noArbitrage_iff_exists_isPricingMeasure

/-- info: 'MathFin.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite

/-- info: 'MathFin.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure

/-- info: 'MathFin.Market.not_piterbargFormula_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.not_piterbargFormula_of_lt

/-- info: 'MathFin.Market.piterbargFormula_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.piterbargFormula_id

/-- info: 'MathFin.Market.piterbargFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.piterbargFormula_iff

/-- info: 'MathFin.Market.piterbargFormula_of_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.piterbargFormula_of_hasNoSharpRises

/-- info: 'MathFin.Market.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.price

/-- info: 'MathFin.Market.price_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.price_butterfly_nonneg

/-- info: 'MathFin.Market.price_eq_of_map_observation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.price_eq_of_map_observation_eq

/-- info: 'MathFin.Market.price_pay_eq_statePricePricing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.price_pay_eq_statePricePricing

/-- info: 'MathFin.Market.statePrice_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.statePrice_nonneg

/-- info: 'MathFin.Market.superReplicationPrice_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.superReplicationPrice_eq_price

/-- info: 'MathFin.Market.superhedgingPrice_isLUB_price_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.superhedgingPrice_isLUB_price_onGrid

/-- info: 'MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price

/-- info: 'MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff

/-- info: 'MathFin.MarketCompletenessInPrice.pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MarketCompletenessInPrice.pricePath

/-- info: 'MathFin.MonteCarlo.antithetic_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.antithetic_variance

/-- info: 'MathFin.MonteCarlo.antithetic_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.antithetic_variance_le

/-- info: 'MathFin.MonteCarlo.bs_antithetic_consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.bs_antithetic_consistency_canonical

/-- info: 'MathFin.MonteCarlo.bs_cv_consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.bs_cv_consistency_canonical

/-- info: 'MathFin.MonteCarlo.consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.consistency_canonical

/-- info: 'MathFin.MonteCarlo.cv_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance

/-- info: 'MathFin.MonteCarlo.cv_variance_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance_min

/-- info: 'MathFin.MonteCarlo.cv_variance_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance_minimal

/-- info: 'MathFin.MonteCarlo.cv_variance_optimal_one_minus_rho_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance_optimal_one_minus_rho_sq

/-- info: 'MathFin.MonteCarlo.hasLaw_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.hasLaw_canonical

/-- info: 'MathFin.MonteCarlo.mc_call_clt_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.mc_call_clt_canonical

/-- info: 'MathFin.MonteCarlo.mc_call_consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.mc_call_consistency_canonical

/-- info: 'MathFin.MonteCarlo.mc_call_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.mc_call_variance

/-- info: 'MathFin.MonteCarlo.sampleMean_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.sampleMean_tendsto_ae

/-- info: 'MathFin.NoFreeLunchWithQuotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.NoFreeLunchWithQuotes

/-- info: 'MathFin.OUSemigroup.hasDerivAt_ouSemigroup_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OUSemigroup.hasDerivAt_ouSemigroup_t

/-- info: 'MathFin.OUSemigroup.hasDerivAt_ouSemigroup_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OUSemigroup.hasDerivAt_ouSemigroup_x

/-- info: 'MathFin.OUSemigroup.integral_vasicekShortRate_eq_ouSemigroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OUSemigroup.integral_vasicekShortRate_eq_ouSemigroup

/-- info: 'MathFin.OUSemigroup.ouSemigroup_backward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OUSemigroup.ouSemigroup_backward_eq

/-- info: 'MathFin.OUSemigroup.ouSemigroup_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OUSemigroup.ouSemigroup_comp

/-- info: 'MathFin.OUSemigroup.ouVar_eq_vasicekSDEVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OUSemigroup.ouVar_eq_vasicekSDEVariance

/-- info: 'MathFin.OnePeriod.ftap_one_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OnePeriod.ftap_one_period

/-- info: 'MathFin.OnePeriodVector.ftap_one_period_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OnePeriodVector.ftap_one_period_vector

/-- info: 'MathFin.Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Phi

/-- info: 'MathFin.Phi_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Phi_le_one

/-- info: 'MathFin.PointwiseBracket.condExp_band_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PointwiseBracket.condExp_band_second_moment

/-- info: 'MathFin.PoissonCounting.map_count_eq_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonCounting.map_count_eq_poissonMeasure

/-- info: 'MathFin.PoissonPgf.integral_pow_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonPgf.integral_pow_poissonMeasure

/-- info: 'MathFin.PoissonSuperposition.map_add_count_eq_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonSuperposition.map_add_count_eq_poissonMeasure

/-- info: 'MathFin.PoissonThinning.thinned_streams_of_arrival_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonThinning.thinned_streams_of_arrival_times

/-- info: 'MathFin.PoissonThinning.thinned_streams_of_iid_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonThinning.thinned_streams_of_iid_marks

/-- info: 'MathFin.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange

/-- info: 'MathFin.PricePathDrift.gainsDrift_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricePathDrift.gainsDrift_eq_setIntegral

/-- info: 'MathFin.PricingMeasureL2Density.measure_eq_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricingMeasureL2Density.measure_eq_of_density

/-- info: 'MathFin.Propagator.noPriceManipulation_iff_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Propagator.noPriceManipulation_iff_posSemidef

/-- info: 'MathFin.Rates.bondPortfolioValue_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.bondPortfolioValue_eq_price

/-- info: 'MathFin.Rates.contracts_bondPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.contracts_bondPrice_eq

/-- info: 'MathFin.Rates.contracts_bondPrice_eq_gaussRatePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.contracts_bondPrice_eq_gaussRatePath

/-- info: 'MathFin.Rates.hasDerivAt_deriv_price_yield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.hasDerivAt_deriv_price_yield

/-- info: 'MathFin.Rates.hasDerivAt_price_yield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.hasDerivAt_price_yield

/-- info: 'MathFin.Rates.isPricingMeasure_deterministicMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.isPricingMeasure_deterministicMarket

/-- info: 'MathFin.Rates.isPricingMeasure_vasicekMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.isPricingMeasure_vasicekMarket

/-- info: 'MathFin.Rates.price_fixedFlows_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.price_fixedFlows_vasicek

/-- info: 'MathFin.Rates.price_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.price_immunization_first_order

/-- info: 'MathFin.Rates.price_pay_deterministicMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.price_pay_deterministicMarket

/-- info: 'MathFin.Rates.price_pay_vasicekMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.price_pay_vasicekMarket

/-- info: 'MathFin.Rates.price_surplus_isLocalMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.price_surplus_isLocalMin

/-- info: 'MathFin.Rates.sum_deriv_keyRate_eq_deriv_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.sum_deriv_keyRate_eq_deriv_price

/-- info: 'MathFin.Rates.vasicekBondPrice_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.vasicekBondPrice_sde

/-- info: 'MathFin.Rates.vasicekMarket_price_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.vasicekMarket_price_solves_pde

/-- info: 'MathFin.ReflectedOU.reflectedOUSolution_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ReflectedOU.reflectedOUSolution_hasLaw

/-- info: 'MathFin.ReflectedSDE.exists_continuous_reflected_lipschitz_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ReflectedSDE.exists_continuous_reflected_lipschitz_sde

/-- info: 'MathFin.SDEExistence.picardMap_exists_unique_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.picardMap_exists_unique_fixedPoint

/-- info: 'MathFin.SDEExistence.picardMap_exists_unique_fixedPoint_any_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.picardMap_exists_unique_fixedPoint_any_horizon

/-- info: 'MathFin.SDEExistence.sde_pathwise_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.sde_pathwise_decomposition

/-- info: 'MathFin.SDEExistence.sde_pathwise_drift_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.sde_pathwise_drift_eq_setIntegral

/-- info: 'MathFin.SVI.bsSmile_calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.bsSmile_calendar_free_iff

/-- info: 'MathFin.SVI.bsSmile_convex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.bsSmile_convex_iff

/-- info: 'MathFin.SVI.butterflyFreeFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.butterflyFreeFormula_iff

/-- info: 'MathFin.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice

/-- info: 'MathFin.SVI.butterflyFreeFormula_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.butterflyFreeFormula_of_isPricingMeasure

/-- info: 'MathFin.SVI.convexOn_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.convexOn_variance

/-- info: 'MathFin.SVI.durrleman_nonneg_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.durrleman_nonneg_of_isPricingMeasure

/-- info: 'MathFin.SVI.exists_market_of_butterflyFreeFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.exists_market_of_butterflyFreeFormula

/-- info: 'MathFin.SVI.extendedCertificateFormula_iff_bsSmile_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.extendedCertificateFormula_iff_bsSmile_convex

/-- info: 'MathFin.SVI.fullCertificateFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.fullCertificateFormula_iff

/-- info: 'MathFin.SVI.ssvi_tail_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.ssvi_tail_of_isPricingMeasure

/-- info: 'MathFin.SVI.tendsto_bsSmile_ssviParams_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.tendsto_bsSmile_ssviParams_zero_iff

/-- info: 'MathFin.SVI.tendsto_bsSmile_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.tendsto_bsSmile_zero_iff

/-- info: 'MathFin.SVI.tendsto_dpl_atBot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.tendsto_dpl_atBot_iff

/-- info: 'MathFin.SVI.tendsto_variance_div_abs_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.tendsto_variance_div_abs_atBot

/-- info: 'MathFin.SVI.tendsto_variance_div_abs_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.tendsto_variance_div_abs_atTop

/-- info: 'MathFin.SVI.variance_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.variance_nonneg_iff

/-- info: 'MathFin.StochasticFubini.stochFubini_exists_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticFubini.stochFubini_exists_versions

/-- info: 'MathFin.StochasticFubini.stochFubini_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticFubini.stochFubini_ito

/-- info: 'MathFin.StochasticFubini.stochFubini_ofCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticFubini.stochFubini_ofCLM

/-- info: 'MathFin.StochasticFubini.stochFubini_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticFubini.stochFubini_wiener

/-- info: 'MathFin.StochasticIntegralCharacterisation.isStochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticIntegralCharacterisation.isStochasticIntegral

/-- info: 'MathFin.SurvivalModel.completeExpectation_eq_integral_survive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.completeExpectation_eq_integral_survive

/-- info: 'MathFin.SurvivalModel.cond_curtate_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.cond_curtate_eq_mul

/-- info: 'MathFin.SurvivalModel.cond_curtate_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.cond_curtate_ge

/-- info: 'MathFin.SurvivalModel.dieDeferred_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.dieDeferred_eq_mul

/-- info: 'MathFin.SurvivalModel.hasSum_survive_curtateExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.hasSum_survive_curtateExpectation

/-- info: 'MathFin.SurvivalModel.netReserve_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.netReserve_recursion

/-- info: 'MathFin.SurvivalModel.survivalFunction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.survivalFunction_zero

/-- info: 'MathFin.SurvivalModel.survive_add_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.survive_add_eq_mul

/-- info: 'MathFin.SurvivalModel.survive_eq_survivalFunction_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.survive_eq_survivalFunction_div

/-- info: 'MathFin.SurvivalModel.survive_lifeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.survive_lifeTable

/-- info: 'MathFin.SurvivalModel.temporaryCompleteExpectation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.temporaryCompleteExpectation_eq

/-- info: 'MathFin.TriplingScale.continuous_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.continuous_scale

/-- info: 'MathFin.TriplingScale.expMomentIndex_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.expMomentIndex_law

/-- info: 'MathFin.TriplingScale.expMomentIndex_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.expMomentIndex_spreadLaw

/-- info: 'MathFin.TriplingScale.integrable_exp_spreadLaw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.integrable_exp_spreadLaw_iff

/-- info: 'MathFin.TriplingScale.integrable_pow_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.integrable_pow_law

/-- info: 'MathFin.TriplingScale.integrable_pow_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.integrable_pow_spreadLaw

/-- info: 'MathFin.TriplingScale.law_Ioi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.law_Ioi_ne_zero

/-- info: 'MathFin.TriplingScale.limsup_impliedVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.limsup_impliedVol

/-- info: 'MathFin.TriplingScale.limsup_impliedVol_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.limsup_impliedVol_spreadLaw

/-- info: 'MathFin.TriplingScale.not_hasNoSharpRises_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.not_hasNoSharpRises_scale

/-- info: 'MathFin.TriplingScale.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.scale_pos

/-- info: 'MathFin.TriplingScale.spreadLaw_Ioi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.spreadLaw_Ioi_ne_zero

/-- info: 'MathFin.TriplingScale.spreadLaw_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.spreadLaw_absolutelyContinuous

/-- info: 'MathFin.TriplingScale.strictMono_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.strictMono_scale

/-- info: 'MathFin.TriplingScale.succ_le_scale_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.succ_le_scale_succ

/-- info: 'MathFin.TriplingScale.tailExpMomentIndex_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.tailExpMomentIndex_law

/-- info: 'MathFin.TriplingScale.tailExpMomentIndex_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.tailExpMomentIndex_spreadLaw

/-- info: 'MathFin.TriplingScale.tailExpMomentIndex_spreadLaw_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.tailExpMomentIndex_spreadLaw_of_two_le

/-- info: 'MathFin.TriplingScale.tailExpMomentIndex_spreadLaw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.tailExpMomentIndex_spreadLaw_zero

/-- info: 'MathFin.TriplingScale.tendsto_scale_div_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.TriplingScale.tendsto_scale_div_log

/-- info: 'MathFin.WienerIntegralIto.wienerIntegralLp_eq_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralIto.wienerIntegralLp_eq_itoIntegralCLM

/-- info: 'MathFin.WienerIntegralL2.covariance_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.covariance_wienerIntegralLp

/-- info: 'MathFin.WienerIntegralL2.integral_exp_neg_add_mul_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.integral_exp_neg_add_mul_wienerIntegralLp

/-- info: 'MathFin.WienerIntegralL2.wienerIntegralLp_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.wienerIntegralLp_integral_sq

/-- info: 'MathFin.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal

/-- info: 'MathFin.WillowMomentConstraints.bivariateNormal_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WillowMomentConstraints.bivariateNormal_moments

/-- info: 'MathFin.abcdForward_call_eq_black76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.abcdForward_call_eq_black76

/-- info: 'MathFin.abcdWienerIntegral_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.abcdWienerIntegral_hasLaw

/-- info: 'MathFin.abs_binomialPrice_call_sub_bs_le_inverse_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.abs_binomialPrice_call_sub_bs_le_inverse_steps

/-- info: 'MathFin.abs_knockIn_sub_bgkKnockIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.abs_knockIn_sub_bgkKnockIn_le

/-- info: 'MathFin.abs_sharpeRatio_le_of_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.abs_sharpeRatio_le_of_discountFactor

/-- info: 'MathFin.absoluteRiskAversion_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.absoluteRiskAversion_affine

/-- info: 'MathFin.absoluteRiskAversion_caraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.absoluteRiskAversion_caraUtility

/-- info: 'MathFin.acceptableUnderUtility_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.acceptableUnderUtility_convex

/-- info: 'MathFin.acceptableUnderUtility_exp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.acceptableUnderUtility_exp_iff

/-- info: 'MathFin.acceptableUnderUtility_log_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.acceptableUnderUtility_log_convex

/-- info: 'MathFin.acceptableUnderUtility_log_iff_kellyGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.acceptableUnderUtility_log_iff_kellyGrowth

/-- info: 'MathFin.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation

/-- info: 'MathFin.ae_hasDerivAt_discountedCall_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ae_hasDerivAt_discountedCall_spot

/-- info: 'MathFin.ae_le_snellLargestTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ae_le_snellLargestTime

/-- info: 'MathFin.ae_notMem_Ioo_of_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ae_notMem_Ioo_of_lattice

/-- info: 'MathFin.affineBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.affineBondPrice_solves_pde

/-- info: 'MathFin.almgrenChrissPath_satisfies_EL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.almgrenChrissPath_satisfies_EL

/-- info: 'MathFin.am_gm_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.am_gm_two

/-- info: 'MathFin.americanCallPrice_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.americanCallPrice_eq_binomialPrice

/-- info: 'MathFin.americanPrice_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.americanPrice_eq_snellEnvelope

/-- info: 'MathFin.annuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.annuity

/-- info: 'MathFin.annuityDue_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.annuityDue_closed_form

/-- info: 'MathFin.annuityValue_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.annuityValue_closed_form

/-- info: 'MathFin.antitoneOn_piecewiseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.antitoneOn_piecewiseLinear

/-- info: 'MathFin.asianGeom_driver_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asianGeom_driver_hasLaw

/-- info: 'MathFin.asian_payoff_geom_le_arith_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asian_payoff_geom_le_arith_two

/-- info: 'MathFin.asrfQuantile_tendsto_pi_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asrfQuantile_tendsto_pi_one

/-- info: 'MathFin.asrfQuantile_tendsto_pi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asrfQuantile_tendsto_pi_zero

/-- info: 'MathFin.asrfQuantile_tendsto_rho_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asrfQuantile_tendsto_rho_one_eq

/-- info: 'MathFin.asrfQuantile_tendsto_rho_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asrfQuantile_tendsto_rho_one_gt

/-- info: 'MathFin.asrfQuantile_tendsto_rho_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asrfQuantile_tendsto_rho_one_lt

/-- info: 'MathFin.asrfQuantile_tendsto_rho_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.asrfQuantile_tendsto_rho_zero

/-- info: 'MathFin.average_eigenvalue_mem_Icc_mpEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.average_eigenvalue_mem_Icc_mpEdges

/-- info: 'MathFin.bachelier_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bachelier_call_formula

/-- info: 'MathFin.bachelier_spread_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bachelier_spread_call

/-- info: 'MathFin.backwardCaplet_black_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.backwardCaplet_black_integral

/-- info: 'MathFin.barrierReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.barrierReflection

/-- info: 'MathFin.basketMomentMatchPrice_single_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.basketMomentMatchPrice_single_eq_integral

/-- info: 'MathFin.bboB1_eq_Phi_bsd2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bboB1_eq_Phi_bsd2

/-- info: 'MathFin.bboDownIn_add_DownOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bboDownIn_add_DownOut

/-- info: 'MathFin.bboUpIn_add_UpOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bboUpIn_add_UpOut

/-- info: 'MathFin.bermudanPrice_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bermudanPrice_mono

/-- info: 'MathFin.betSize_sqrt_mul_zScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.betSize_sqrt_mul_zScore

/-- info: 'MathFin.beta_latentMean_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.beta_latentMean_sampleMean

/-- info: 'MathFin.beta_linearity_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.beta_linearity_finset

/-- info: 'MathFin.beta_linearity_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.beta_linearity_two

/-- info: 'MathFin.beta_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.beta_market

/-- info: 'MathFin.beta_of_riskFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.beta_of_riskFree

/-- info: 'MathFin.beta_singleIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.beta_singleIndex

/-- info: 'MathFin.bgkDownOutCall_timeScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bgkDownOutCall_timeScale

/-- info: 'MathFin.bgkDownOutCall_zero_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bgkDownOutCall_zero_barrier

/-- info: 'MathFin.bgkKnockIn_zero_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bgkKnockIn_zero_barrier

/-- info: 'MathFin.binomialOptionPriceOnePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialOptionPriceOnePeriod

/-- info: 'MathFin.binomialPrice_call_tendsto_bs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_call_tendsto_bs_closed

/-- info: 'MathFin.binomialPrice_cash_or_nothing_tendsto_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_cash_or_nothing_tendsto_bs

/-- info: 'MathFin.binomialPrice_eq_integral_coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_eq_integral_coinFlipMeasure

/-- info: 'MathFin.binomialPrice_le_bermudanPrice_le_americanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_le_bermudanPrice_le_americanPrice

/-- info: 'MathFin.binomialPrice_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_replication

/-- info: 'MathFin.binomialRN_expectation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialRN_expectation_one

/-- info: 'MathFin.binomial_martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_martingale_representation

/-- info: 'MathFin.binomial_maximal_distribution_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_maximal_distribution_card

/-- info: 'MathFin.binomial_replicatingPortfolio_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_replicatingPortfolio_unique

/-- info: 'MathFin.binomial_replication_cost_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_replication_cost_eq_price

/-- info: 'MathFin.binomial_replication_cost_eq_pricingKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_replication_cost_eq_pricingKernel

/-- info: 'MathFin.binomial_upAndIn_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_upAndIn_reflection

/-- info: 'MathFin.bisect_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bisect_tendsto_root

/-- info: 'MathFin.blackForm_tendsto_zero_iff_dpl_tendsto_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.blackForm_tendsto_zero_iff_dpl_tendsto_atBot

/-- info: 'MathFin.blackLitterman_mean_eq_precision_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.blackLitterman_mean_eq_precision_weighted

/-- info: 'MathFin.blackLitterman_var_eq_inv_sum_precision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.blackLitterman_var_eq_inv_sum_precision

/-- info: 'MathFin.black_futures_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.black_futures_formula

/-- info: 'MathFin.bondForwardPrice_from_no_arbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondForwardPrice_from_no_arbitrage

/-- info: 'MathFin.bondPortfolio_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondPortfolio_immunization_first_order

/-- info: 'MathFin.bondPortfolio_immunization_second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondPortfolio_immunization_second_order

/-- info: 'MathFin.bondPortfolio_single_bond_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondPortfolio_single_bond_conv

/-- info: 'MathFin.bondPortfolio_single_bond_dur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondPortfolio_single_bond_dur

/-- info: 'MathFin.bondPortfolio_single_bond_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondPortfolio_single_bond_value

/-- info: 'MathFin.bondPortfolio_surplus_isLocalMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bondPortfolio_surplus_isLocalMin

/-- info: 'MathFin.bootstrap_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bootstrap_consistency

/-- info: 'MathFin.bootstrap_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bootstrap_solve

/-- info: 'MathFin.bootstrap_solve_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bootstrap_solve_first

/-- info: 'MathFin.bootstrap_solve_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bootstrap_solve_second

/-- info: 'MathFin.bossuProxy_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bossuProxy_between

/-- info: 'MathFin.bossuProxy_eq_add_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bossuProxy_eq_add_gap

/-- info: 'MathFin.boundedReplication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.boundedReplication_iff_bounded_changes

/-- info: 'MathFin.box_spread_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.box_spread_identity

/-- info: 'MathFin.breedenLitzenberger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.breedenLitzenberger

/-- info: 'MathFin.breedenLitzenberger_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.breedenLitzenberger_jumpDiffusion

/-- info: 'MathFin.brownian_markov_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.brownian_markov_property

/-- info: 'MathFin.bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula

/-- info: 'MathFin.bsCallFormula_le_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_le_jumpDiffusion_call

/-- info: 'MathFin.bsCallFormula_le_lookbackCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_le_lookbackCall

/-- info: 'MathFin.bsCallFormula_le_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_le_mertonCallPrice

/-- info: 'MathFin.bsCallFormula_lt_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_lt_jumpDiffusion_call

/-- info: 'MathFin.bsCallFormula_safeguarded_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_safeguarded_tendsto_root

/-- info: 'MathFin.bsCallFormula_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_scale

/-- info: 'MathFin.bsCallFormula_strict_gt_immediate_exercise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_strict_gt_immediate_exercise

/-- info: 'MathFin.bsCallFormula_timeScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_timeScale

/-- info: 'MathFin.bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallPrice

/-- info: 'MathFin.bsCallPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallPrice_eq_formula

/-- info: 'MathFin.bsCallPrice_ge_forward_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallPrice_ge_forward_lower_bound

/-- info: 'MathFin.bsCallPrice_le_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallPrice_le_spot

/-- info: 'MathFin.bsCallPrice_satisfies_bs_pde_via_feynmanKac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallPrice_satisfies_bs_pde_via_feynmanKac

/-- info: 'MathFin.bsLogReturn_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsLogReturn_hasLaw

/-- info: 'MathFin.bsPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsPutFormula

/-- info: 'MathFin.bsPutFormula_le_K_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsPutFormula_le_K_disc

/-- info: 'MathFin.bsPutPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsPutPrice_eq_formula

/-- info: 'MathFin.bsSpotPoly_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsSpotPoly_zero_right

/-- info: 'MathFin.bsTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsTerminal

/-- info: 'MathFin.bs_asset_or_nothing_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_asset_or_nothing_formula

/-- info: 'MathFin.bs_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_call_formula

/-- info: 'MathFin.bs_cash_or_nothing_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_cash_or_nothing_formula

/-- info: 'MathFin.bs_delta_hedge_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_delta_hedge_replication

/-- info: 'MathFin.bs_discounted_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_discounted_isEMM

/-- info: 'MathFin.bs_discounted_isQMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_discounted_isQMartingale

/-- info: 'MathFin.bs_dividends_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_dividends_call_formula

/-- info: 'MathFin.bs_pde_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_pde_holds

/-- info: 'MathFin.bs_put_call_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_put_call_parity

/-- info: 'MathFin.bs_put_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_put_formula

/-- info: 'MathFin.bsd1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsd1

/-- info: 'MathFin.buhlmann_mse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.buhlmann_mse_le

/-- info: 'MathFin.bull_call_spread_payoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bull_call_spread_payoff_le

/-- info: 'MathFin.butterfly_payoff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.butterfly_payoff_nonneg

/-- info: 'MathFin.cagr_eq_log_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cagr_eq_log_form

/-- info: 'MathFin.calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.calendar_free_iff

/-- info: 'MathFin.caplet_floorlet_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.caplet_floorlet_parity

/-- info: 'MathFin.capm_from_market_equilibrium_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.capm_from_market_equilibrium_covariance

/-- info: 'MathFin.capm_from_market_equilibrium_of_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.capm_from_market_equilibrium_of_discountFactor

/-- info: 'MathFin.capm_of_affine_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.capm_of_affine_discountFactor

/-- info: 'MathFin.cappedCall_eq_bull_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cappedCall_eq_bull_spread

/-- info: 'MathFin.carrMadan_log_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.carrMadan_log_spanning

/-- info: 'MathFin.carrMadan_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.carrMadan_spanning

/-- info: 'MathFin.cast_chainCompleteRat?_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cast_chainCompleteRat?_some

/-- info: 'MathFin.cdf_expMeasure_inMDA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cdf_expMeasure_inMDA

/-- info: 'MathFin.cdsFairSpreadTV_flat_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cdsFairSpreadTV_flat_eq_iff

/-- info: 'MathFin.cds_leg_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cds_leg_equality

/-- info: 'MathFin.certaintyEquivalent_caraUtility_eq_neg_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.certaintyEquivalent_caraUtility_eq_neg_entropicRisk

/-- info: 'MathFin.certaintyEquivalent_caraUtility_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.certaintyEquivalent_caraUtility_gaussianReal

/-- info: 'MathFin.chainComplete_eq_chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chainComplete_eq_chainPrediction

/-- info: 'MathFin.chainComplete_eq_of_chainCompleteRat?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chainComplete_eq_of_chainCompleteRat?_eq_some

/-- info: 'MathFin.chainLaw_return_eq_one_iff_tsum_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chainLaw_return_eq_one_iff_tsum_eq_top

/-- info: 'MathFin.chainPrediction_eq_of_chainCompleteRat?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chainPrediction_eq_of_chainCompleteRat?_eq_some

/-- info: 'MathFin.changeOfMeasure_setIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.changeOfMeasure_setIntegral_eq

/-- info: 'MathFin.changeOfNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.changeOfNumeraire

/-- info: 'MathFin.changeOfNumeraire_numeraireMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.changeOfNumeraire_numeraireMeasure

/-- info: 'MathFin.charFun_compoundPoissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.charFun_compoundPoissonMeasure

/-- info: 'MathFin.chooser_price_eq_expected_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chooser_price_eq_expected_payoff

/-- info: 'MathFin.chooser_via_pcp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chooser_via_pcp

/-- info: 'MathFin.choquet_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.choquet_add_le

/-- info: 'MathFin.cirBondA_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cirBondA_zero

/-- info: 'MathFin.cirBondB_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cirBondB_zero

/-- info: 'MathFin.cirBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cirBondPrice_solves_pde

/-- info: 'MathFin.clusterLikelihoodRatio_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.clusterLikelihoodRatio_eq_one_iff

/-- info: 'MathFin.cml_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cml_equation

/-- info: 'MathFin.cml_mean_at_stdev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cml_mean_at_stdev

/-- info: 'MathFin.cml_sharpeRatio_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cml_sharpeRatio_invariant

/-- info: 'MathFin.cml_weight_recovers_stdev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cml_weight_recovers_stdev

/-- info: 'MathFin.cml_weight_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cml_weight_unique

/-- info: 'MathFin.coeff_bsSpotPoly_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coeff_bsSpotPoly_self

/-- info: 'MathFin.coherentRisk_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coherentRisk_isLUB

/-- info: 'MathFin.coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coinFlipMeasure

/-- info: 'MathFin.compensated_integral_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compensated_integral_isometry

/-- info: 'MathFin.compensated_simple_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compensated_simple_isometry

/-- info: 'MathFin.completelyMixable_of_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.completelyMixable_of_symmetric

/-- info: 'MathFin.completelyMixable_parallelotope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.completelyMixable_parallelotope

/-- info: 'MathFin.completelyMixable_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.completelyMixable_simplex

/-- info: 'MathFin.completelyMixable_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.completelyMixable_triangle

/-- info: 'MathFin.compoundMass_panjer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compoundMass_panjer

/-- info: 'MathFin.compoundMass_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compoundMass_poisson

/-- info: 'MathFin.compoundPoissonMeasure_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compoundPoissonMeasure_conv

/-- info: 'MathFin.compoundPoisson_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compoundPoisson_mgf

/-- info: 'MathFin.compoundPoisson_mgf_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compoundPoisson_mgf_of_indepFun

/-- info: 'MathFin.condDefault_eq_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condDefault_eq_oneFactorPD

/-- info: 'MathFin.condExp_comp_prodMk_of_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_comp_prodMk_of_indep

/-- info: 'MathFin.condExp_exp_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_exp_wienerIntegralLp

/-- info: 'MathFin.condExp_intSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_intSum_eq_zero

/-- info: 'MathFin.condExp_shift_eq_integral_gaussianLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_shift_eq_integral_gaussianLimit

/-- info: 'MathFin.condExp_stoppedValue_le_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_stoppedValue_le_snellEnvelope

/-- info: 'MathFin.continuous_jumpDiffusionDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.continuous_jumpDiffusionDensity

/-- info: 'MathFin.convexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_integral_call

/-- info: 'MathFin.convexOn_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_jumpDiffusionCallPrice_strike

/-- info: 'MathFin.convexOn_piecewiseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_piecewiseLinear

/-- info: 'MathFin.convexOrder_sum_of_completelyMixable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOrder_sum_of_completelyMixable

/-- info: 'MathFin.copulaOf_comp_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.copulaOf_comp_strictMono

/-- info: 'MathFin.correlation_marshallOlkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.correlation_marshallOlkin

/-- info: 'MathFin.couponBondPrice_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.couponBondPrice_strictAnti

/-- info: 'MathFin.covTwo_mulVec_minVarWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covTwo_mulVec_minVarWeightTwo

/-- info: 'MathFin.covariance_eq_integral_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_eq_integral_cdf

/-- info: 'MathFin.covariance_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_gaussianPair

/-- info: 'MathFin.covariance_indicator_default_gaussianThresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_indicator_default_gaussianThresholds

/-- info: 'MathFin.covariance_indicator_marshallOlkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_indicator_marshallOlkin

/-- info: 'MathFin.covariance_indicator_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_indicator_one_le

/-- info: 'MathFin.covariance_latentMean_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_latentMean_sampleMean

/-- info: 'MathFin.covariance_latentMean_shock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_latentMean_shock

/-- info: 'MathFin.covariance_le_covariance_of_cdf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_le_covariance_of_cdf_le

/-- info: 'MathFin.covariance_le_sqrt_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_le_sqrt_mul_sqrt

/-- info: 'MathFin.covariance_marshallOlkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_marshallOlkin

/-- info: 'MathFin.covariance_rollPriceChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_rollPriceChange

/-- info: 'MathFin.covariance_shock_shock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_shock_shock

/-- info: 'MathFin.covered_eq_uncovered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covered_eq_uncovered_interest_parity

/-- info: 'MathFin.covered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covered_interest_parity

/-- info: 'MathFin.cramerLundberg_embedded_ruin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cramerLundberg_embedded_ruin_le

/-- info: 'MathFin.cramerLundberg_ruin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cramerLundberg_ruin_le

/-- info: 'MathFin.creditSpread_eq_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.creditSpread_eq_hazard

/-- info: 'MathFin.creditSpread_eq_time_avg_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.creditSpread_eq_time_avg_hazard

/-- info: 'MathFin.crrDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrDown

/-- info: 'MathFin.crrPerStepRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrPerStepRate

/-- info: 'MathFin.crrProb_tendsto_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrProb_tendsto_half

/-- info: 'MathFin.crrRowLaw_moments_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrRowLaw_moments_tendsto

/-- info: 'MathFin.crrUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrUp

/-- info: 'MathFin.crrUpProb_mul_up_add_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrUpProb_mul_up_add_of_lt

/-- info: 'MathFin.crr_americanCall_tendsto_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_americanCall_tendsto_bs

/-- info: 'MathFin.crr_drift_limit_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_drift_limit_n

/-- info: 'MathFin.crr_tendsto_gaussian_inDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_tendsto_gaussian_inDistribution

/-- info: 'MathFin.crr_variance_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_variance_limit

/-- info: 'MathFin.cumHazard_piecewise_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cumHazard_piecewise_const

/-- info: 'MathFin.defaultCorrelation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.defaultCorrelation_eq

/-- info: 'MathFin.differentiableAt_integral_call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.differentiableAt_integral_call_iff

/-- info: 'MathFin.differentiableAt_jumpDiffusionCallPrice_strike_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.differentiableAt_jumpDiffusionCallPrice_strike_iff

/-- info: 'MathFin.discountedCallBrownian_heat_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedCallBrownian_heat_equation

/-- info: 'MathFin.discountedGBM_eq_itoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_eq_itoIntegral

/-- info: 'MathFin.discountedGBM_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_isEMM

/-- info: 'MathFin.discountedGBM_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_isMartingale

/-- info: 'MathFin.discountedGBM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_noArbitrageSimple

/-- info: 'MathFin.discountedSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedSpot

/-- info: 'MathFin.discounted_bermudanPrice_supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_bermudanPrice_supermartingale

/-- info: 'MathFin.discounted_intrinsic_le_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_intrinsic_le_bermudanPrice

/-- info: 'MathFin.discounted_isEMM_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_isEMM_of_novikov

/-- info: 'MathFin.discrete_cubing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discrete_cubing_identity

/-- info: 'MathFin.doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.doob_decomposition

/-- info: 'MathFin.dotProduct_mulVec_const_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_const_of_diag

/-- info: 'MathFin.dotProduct_mulVec_covTwo_hedge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covTwo_hedge_min

/-- info: 'MathFin.dotProduct_mulVec_covTwo_hedge_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covTwo_hedge_min_eq

/-- info: 'MathFin.dotProduct_mulVec_covariance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covariance_nonneg

/-- info: 'MathFin.dotProduct_mulVec_equicorrelation_equal_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_equicorrelation_equal_weights

/-- info: 'MathFin.dotProduct_mulVec_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_le_of_lagrangian_FOC

/-- info: 'MathFin.dotProduct_mulVec_of_offDiag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_of_offDiag_eq_zero

/-- info: 'MathFin.downsideMetrics_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.downsideMetrics_bundle

/-- info: 'MathFin.effNotionalIR_eq_sqrt_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.effNotionalIR_eq_sqrt_variance

/-- info: 'MathFin.effNotionalIR_le_abs_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.effNotionalIR_le_abs_add

/-- info: 'MathFin.effNotionalIR_radicand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.effNotionalIR_radicand_nonneg

/-- info: 'MathFin.emm_le_superReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.emm_le_superReplication

/-- info: 'MathFin.encard_support_map_le_of_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.encard_support_map_le_of_existsUnique_isEMM

/-- info: 'MathFin.entropicRisk_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.entropicRisk_gaussianReal

/-- info: 'MathFin.entropicRisk_neg_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.entropicRisk_neg_gaussianReal

/-- info: 'MathFin.eq_bivariateNormalLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eq_bivariateNormalLaw

/-- info: 'MathFin.eq_copulaOf_of_measureReal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eq_copulaOf_of_measureReal_le

/-- info: 'MathFin.erf_add_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.erf_add_erfc

/-- info: 'MathFin.erf_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.erf_eq_integral

/-- info: 'MathFin.erf_erfinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.erf_erfinv

/-- info: 'MathFin.erfinv_erf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.erfinv_erf

/-- info: 'MathFin.eulerGbmStep_mean_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eulerGbmStep_mean_le_exact

/-- info: 'MathFin.eulerGbmStep_variance_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eulerGbmStep_variance_le_exact

/-- info: 'MathFin.eventually_completelyMixable_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eventually_completelyMixable_of_absolutelyContinuous

/-- info: 'MathFin.exchangeOption_numeraire_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exchangeOption_numeraire_price

/-- info: 'MathFin.existsUnique_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_esscher

/-- info: 'MathFin.existsUnique_expectileGap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_expectileGap_eq_zero

/-- info: 'MathFin.existsUnique_fxDelta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_fxDelta_eq

/-- info: 'MathFin.existsUnique_isEMM_horizonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_isEMM_horizonSpot

/-- info: 'MathFin.existsUnique_isRiskParity_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_isRiskParity_budget

/-- info: 'MathFin.existsUnique_isVarianceOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_isVarianceOptimal

/-- info: 'MathFin.existsUnique_localMartingaleLaw_iff_exists_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_localMartingaleLaw_iff_exists_extreme

/-- info: 'MathFin.existsUnique_root_Ioo_of_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_root_Ioo_of_strictMonoOn

/-- info: 'MathFin.existsUnique_trim_martingaleLaw_iff_countable_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_martingaleLaw_iff_countable_cover

/-- info: 'MathFin.existsUnique_trim_martingaleLaw_iff_nonzero_volatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_martingaleLaw_iff_nonzero_volatility

/-- info: 'MathFin.existsUnique_trim_martingaleLaw_iff_replicating_portfolios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_martingaleLaw_iff_replicating_portfolios

/-- info: 'MathFin.exists_admissibleGain_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_admissibleGain_iff_bounded_changes

/-- info: 'MathFin.exists_admissible_impliedCorrelation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_admissible_impliedCorrelation_iff

/-- info: 'MathFin.exists_brownian_replication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_brownian_replication_iff_bounded_changes

/-- info: 'MathFin.exists_brownian_variance_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_brownian_variance_optimal

/-- info: 'MathFin.exists_call_esscher_ne_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_call_esscher_ne_merton

/-- info: 'MathFin.exists_cdsFlatPair_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_cdsFlatPair_distinct

/-- info: 'MathFin.exists_condExp_stoppedValue_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_condExp_stoppedValue_eq_snellEnvelope

/-- info: 'MathFin.exists_correlation_of_sq_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_correlation_of_sq_sum_eq

/-- info: 'MathFin.exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises

/-- info: 'MathFin.exists_gaussian_uncorrelated_not_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_gaussian_uncorrelated_not_indepFun

/-- info: 'MathFin.exists_hasEMMMultiState_of_isLocalMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_hasEMMMultiState_of_isLocalMaxOn

/-- info: 'MathFin.exists_impliedVol_gt_of_bsCallFormula_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_impliedVol_gt_of_bsCallFormula_lt

/-- info: 'MathFin.exists_impliedVol_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_impliedVol_of_lt

/-- info: 'MathFin.exists_integral_contDoleansExp_eq_one_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_integral_contDoleansExp_eq_one_of_novikov

/-- info: 'MathFin.exists_isCopula_fgm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_isCopula_fgm_iff

/-- info: 'MathFin.exists_isCopula_measureReal_le_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_isCopula_measureReal_le_eq

/-- info: 'MathFin.exists_isEMM_of_onePeriodDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_isEMM_of_onePeriodDensities

/-- info: 'MathFin.exists_isLundbergAdjustmentCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_isLundbergAdjustmentCoefficient

/-- info: 'MathFin.exists_jumpDiffusionProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_jumpDiffusionProcess

/-- info: 'MathFin.exists_market_of_isArbitrageFreeQuotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_market_of_isArbitrageFreeQuotes

/-- info: 'MathFin.exists_market_of_isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_market_of_isNormalizedCallPrice

/-- info: 'MathFin.exists_martingale_laws_of_not_replicated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_martingale_laws_of_not_replicated

/-- info: 'MathFin.exists_mem_valuedIn_range_integral_eq_stoppingValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_mem_valuedIn_range_integral_eq_stoppingValue

/-- info: 'MathFin.exists_not_convexOrder_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_not_convexOrder_sum

/-- info: 'MathFin.exists_not_piterbargFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_not_piterbargFormula

/-- info: 'MathFin.exists_not_piterbargFormula_of_not_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_not_piterbargFormula_of_not_hasNoSharpRises

/-- info: 'MathFin.exists_pos_price_le_superReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_pos_price_le_superReplication

/-- info: 'MathFin.exists_pos_separating_of_cone_disjoint_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_pos_separating_of_cone_disjoint_simplex

/-- info: 'MathFin.exists_premia_of_exactFactorNoArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_premia_of_exactFactorNoArbitrage

/-- info: 'MathFin.exists_premia_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_premia_of_isPricingMeasure

/-- info: 'MathFin.exists_replicating_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_replicating_strategy

/-- info: 'MathFin.exists_superhedge_iff_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_superhedge_iff_integrable

/-- info: 'MathFin.exists_unhedgeable_claim_of_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_unhedgeable_claim_of_not_covered

/-- info: 'MathFin.exists_varianceOptimal_isLeast_brownian_price_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_varianceOptimal_isLeast_brownian_price_bound

/-- info: 'MathFin.expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall

/-- info: 'MathFin.expectedShortfall_add_const_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_add_const_of_hasGaussianLaw

/-- info: 'MathFin.expectedShortfall_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_add_le

/-- info: 'MathFin.expectedShortfall_compoundPoisson_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_compoundPoisson_eq

/-- info: 'MathFin.expectedShortfall_const_mul_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_const_mul_of_hasGaussianLaw

/-- info: 'MathFin.expectedShortfall_eq_acerbiTasche' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_eq_acerbiTasche

/-- info: 'MathFin.expectedShortfall_eq_setIntegral_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_eq_setIntegral_tail

/-- info: 'MathFin.expectedShortfall_isCoherentRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_isCoherentRiskMeasure

/-- info: 'MathFin.expectedShortfall_isLUB_representingSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_isLUB_representingSet

/-- info: 'MathFin.expectedShortfall_le_of_convexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_le_of_convexOrder

/-- info: 'MathFin.expectedShortfall_mono_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_mono_level

/-- info: 'MathFin.expectedShortfall_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_of_hasGaussianLaw

/-- info: 'MathFin.expectedShortfall_of_hasLaw_expMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_of_hasLaw_expMeasure

/-- info: 'MathFin.expectedShortfall_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFin.expectedShortfall_of_hasLaw_lomaxMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_of_hasLaw_lomaxMeasure

/-- info: 'MathFin.expectedShortfall_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_of_hasLaw_studentT

/-- info: 'MathFin.expectedShortfall_two_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_two_halves

/-- info: 'MathFin.expectedShortfall_two_halves_lt_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_two_halves_lt_one_bond

/-- info: 'MathFin.expectedUtility_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility_eq_integral

/-- info: 'MathFin.expectedUtility_le_of_firstOrderDominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility_le_of_firstOrderDominates

/-- info: 'MathFin.expectedUtility_le_of_secondOrderDominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility_le_of_secondOrderDominates

/-- info: 'MathFin.expectedUtility_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility_mix

/-- info: 'MathFin.expected_terminal_eq_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expected_terminal_eq_forward

/-- info: 'MathFin.expectileGap_expectile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectileGap_expectile

/-- info: 'MathFin.expectile_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectile_add_const

/-- info: 'MathFin.expectile_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectile_const_mul

/-- info: 'MathFin.expectile_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectile_half

/-- info: 'MathFin.expectile_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectile_mono

/-- info: 'MathFin.firstToDefault_spread_eq_sum_hazards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.firstToDefault_spread_eq_sum_hazards

/-- info: 'MathFin.forall_piterbargFormula_iff_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forall_piterbargFormula_iff_hasNoSharpRises

/-- info: 'MathFin.forall_tailExpMomentIndex_eq_expMomentIndex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forall_tailExpMomentIndex_eq_expMomentIndex_iff

/-- info: 'MathFin.forceOfMortality_eq_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forceOfMortality_eq_hazard

/-- info: 'MathFin.forwardMeasure_bs_expected_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forwardMeasure_bs_expected_terminal

/-- info: 'MathFin.forward_price_discreteDividends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forward_price_discreteDividends

/-- info: 'MathFin.forward_price_eq_spot_div_discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forward_price_eq_spot_div_discount

/-- info: 'MathFin.fraValue_zcbFormula_eq_discount_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fraValue_zcbFormula_eq_discount_difference

/-- info: 'MathFin.fraValue_zcbFormula_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fraValue_zcbFormula_eq_zero_iff

/-- info: 'MathFin.frequently_exp_le_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.frequently_exp_le_integral_call

/-- info: 'MathFin.ftap_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ftap_discrete

/-- info: 'MathFin.ftap_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ftap_two

/-- info: 'MathFin.fxAtmStrike_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxAtmStrike_delta

/-- info: 'MathFin.fxCallWingVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxCallWingVol_eq

/-- info: 'MathFin.fxDeltaStrike_call_add_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxDeltaStrike_call_add_put

/-- info: 'MathFin.fxDeltaStrike_call_gt_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxDeltaStrike_call_gt_atm

/-- info: 'MathFin.fxForwardPoint_delta_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForwardPoint_delta_gt_half

/-- info: 'MathFin.fxForward_backwardation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_backwardation_iff

/-- info: 'MathFin.fxForward_basis_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_basis_tendsto_zero

/-- info: 'MathFin.fxForward_basis_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_basis_zero

/-- info: 'MathFin.fxForward_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_const_iff

/-- info: 'MathFin.fxForward_contango_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_contango_iff

/-- info: 'MathFin.fxForward_eq_spot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_eq_spot_iff

/-- info: 'MathFin.fxForward_strictAnti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_strictAnti_iff

/-- info: 'MathFin.fxForward_strictMono_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_strictMono_iff

/-- info: 'MathFin.fxPutWingVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxPutWingVol_eq

/-- info: 'MathFin.fxRiskReversal_eq_zero_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxRiskReversal_eq_zero_of_even

/-- info: 'MathFin.fxRiskReversal_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxRiskReversal_mirror

/-- info: 'MathFin.fxSmileButterfly_eq_sub_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxSmileButterfly_eq_sub_of_even

/-- info: 'MathFin.fxSmileButterfly_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxSmileButterfly_mirror

/-- info: 'MathFin.fxSmileButterfly_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxSmileButterfly_nonneg_iff

/-- info: 'MathFin.fxWingVols_eq_of_quotes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxWingVols_eq_of_quotes_eq

/-- info: 'MathFin.gainToPain_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gainToPain_nonneg

/-- info: 'MathFin.gaussianCVaR_additive_at_rho_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_additive_at_rho_one

/-- info: 'MathFin.gaussianCVaR_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_affine

/-- info: 'MathFin.gaussianCVaR_isLeast_ruObjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_isLeast_ruObjective

/-- info: 'MathFin.gaussianCVaR_monotone_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_monotone_mean

/-- info: 'MathFin.gaussianCVaR_positiveHomogeneity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_positiveHomogeneity

/-- info: 'MathFin.gaussianCVaR_sd_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_sd_add_le

/-- info: 'MathFin.gaussianCVaR_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_standard

/-- info: 'MathFin.gaussianCVaR_sub_VaR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_sub_VaR

/-- info: 'MathFin.gaussianCVaR_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_subadditive

/-- info: 'MathFin.gaussianCVaR_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_translation

/-- info: 'MathFin.gaussianPDFReal_zero_one_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianPDFReal_zero_one_neg

/-- info: 'MathFin.gaussianReal_tilted_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianReal_tilted_const_mul

/-- info: 'MathFin.gaussianTilt_exercise_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianTilt_exercise_probability

/-- info: 'MathFin.gaussianVaR_additive_at_rho_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_additive_at_rho_one

/-- info: 'MathFin.gaussianVaR_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_affine

/-- info: 'MathFin.gaussianVaR_monotone_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_monotone_mean

/-- info: 'MathFin.gaussianVaR_positiveHomogeneity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_positiveHomogeneity

/-- info: 'MathFin.gaussianVaR_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_standard

/-- info: 'MathFin.gaussianVaR_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_subadditive

/-- info: 'MathFin.gaussianVaR_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_translation

/-- info: 'MathFin.gaussianVaR_volatility_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR_volatility_scaling

/-- info: 'MathFin.gbmValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gbmValue

/-- info: 'MathFin.geomAsianN_bsCallFormula_le_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.geomAsianN_bsCallFormula_le_arith

/-- info: 'MathFin.geomAsianN_call_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.geomAsianN_call_price

/-- info: 'MathFin.geomAsianN_driver_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.geomAsianN_driver_hasLaw

/-- info: 'MathFin.geom_mean_le_arith_mean_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.geom_mean_le_arith_mean_n

/-- info: 'MathFin.gevCDF_max_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gevCDF_max_stable

/-- info: 'MathFin.girsanov_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.girsanov_of_novikov

/-- info: 'MathFin.gompertz_cumulative_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gompertz_cumulative_force

/-- info: 'MathFin.gpdCDF_inMDA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gpdCDF_inMDA

/-- info: 'MathFin.gsrBondPrice_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gsrBondPrice_condExp

/-- info: 'MathFin.gsrBondPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gsrBondPrice_eq

/-- info: 'MathFin.hasDerivAt_S_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_S_deriv_bsCallPrice_sigma

/-- info: 'MathFin.hasDerivAt_T_mul_spotRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_T_mul_spotRate

/-- info: 'MathFin.hasDerivAt_bachelierV_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bachelierV_S

/-- info: 'MathFin.hasDerivAt_bachelierV_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bachelierV_T

/-- info: 'MathFin.hasDerivAt_bachelierV_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bachelierV_sigma

/-- info: 'MathFin.hasDerivAt_blackV_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_blackV_F

/-- info: 'MathFin.hasDerivAt_blackV_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_blackV_T

/-- info: 'MathFin.hasDerivAt_blackV_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_blackV_r

/-- info: 'MathFin.hasDerivAt_blackV_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_blackV_sigma

/-- info: 'MathFin.hasDerivAt_bondPortfolioDur_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bondPortfolioDur_r

/-- info: 'MathFin.hasDerivAt_bondPortfolioValue_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bondPortfolioValue_r

/-- info: 'MathFin.hasDerivAt_bsAssetDigital_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsAssetDigital_S

/-- info: 'MathFin.hasDerivAt_bsAssetDigital_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsAssetDigital_r

/-- info: 'MathFin.hasDerivAt_bsAssetDigital_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsAssetDigital_sigma

/-- info: 'MathFin.hasDerivAt_bsAssetDigital_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsAssetDigital_tau

/-- info: 'MathFin.hasDerivAt_bsCallFormula_sub_bsVega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallFormula_sub_bsVega

/-- info: 'MathFin.hasDerivAt_bsCallPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallPrice_K

/-- info: 'MathFin.hasDerivAt_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallPrice_S

/-- info: 'MathFin.hasDerivAt_bsCallPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallPrice_r

/-- info: 'MathFin.hasDerivAt_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallPrice_sigma

/-- info: 'MathFin.hasDerivAt_bsCallPrice_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallPrice_t

/-- info: 'MathFin.hasDerivAt_bsCashDigital_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCashDigital_K

/-- info: 'MathFin.hasDerivAt_bsCashDigital_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCashDigital_S

/-- info: 'MathFin.hasDerivAt_bsCashDigital_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCashDigital_r

/-- info: 'MathFin.hasDerivAt_bsCashDigital_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCashDigital_sigma

/-- info: 'MathFin.hasDerivAt_bsCashDigital_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCashDigital_tau

/-- info: 'MathFin.hasDerivAt_bsPutPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsPutPrice_K

/-- info: 'MathFin.hasDerivAt_bsPutPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsPutPrice_S

/-- info: 'MathFin.hasDerivAt_bsPutPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsPutPrice_r

/-- info: 'MathFin.hasDerivAt_bsPutPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsPutPrice_sigma

/-- info: 'MathFin.hasDerivAt_bsPutPrice_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsPutPrice_tau

/-- info: 'MathFin.hasDerivAt_bsVDiv_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsVDiv_S

/-- info: 'MathFin.hasDerivAt_bsVDiv_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsVDiv_q

/-- info: 'MathFin.hasDerivAt_bsVDiv_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsVDiv_r

/-- info: 'MathFin.hasDerivAt_bsVDiv_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsVDiv_sigma

/-- info: 'MathFin.hasDerivAt_bsVDiv_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsVDiv_tau

/-- info: 'MathFin.hasDerivAt_bsd1_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsd1_K

/-- info: 'MathFin.hasDerivAt_bsd2_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsd2_K

/-- info: 'MathFin.hasDerivAt_cirBondA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_cirBondA

/-- info: 'MathFin.hasDerivAt_cirBondB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_cirBondB

/-- info: 'MathFin.hasDerivAt_deriv_bachelierV_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bachelierV_S

/-- info: 'MathFin.hasDerivAt_deriv_blackV_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_blackV_F

/-- info: 'MathFin.hasDerivAt_deriv_bondPortfolioValue_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bondPortfolioValue_r

/-- info: 'MathFin.hasDerivAt_deriv_bsAssetDigital_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsAssetDigital_S

/-- info: 'MathFin.hasDerivAt_deriv_bsCallPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsCallPrice_K

/-- info: 'MathFin.hasDerivAt_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsCallPrice_S

/-- info: 'MathFin.hasDerivAt_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsCallPrice_sigma

/-- info: 'MathFin.hasDerivAt_deriv_bsCashDigital_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsCashDigital_S

/-- info: 'MathFin.hasDerivAt_deriv_bsPutPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsPutPrice_K

/-- info: 'MathFin.hasDerivAt_deriv_bsPutPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsPutPrice_S

/-- info: 'MathFin.hasDerivAt_deriv_bsVDiv_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_bsVDiv_S

/-- info: 'MathFin.hasDerivAt_deriv_deriv_blackV_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_deriv_blackV_F

/-- info: 'MathFin.hasDerivAt_deriv_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_deriv_bsCallPrice_S

/-- info: 'MathFin.hasDerivAt_deriv_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_deriv_bsCallPrice_sigma

/-- info: 'MathFin.hasDerivAt_deriv_mertonCallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_mertonCallPrice_spot

/-- info: 'MathFin.hasDerivAt_deriv_mertonCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_mertonCallPrice_strike

/-- info: 'MathFin.hasDerivAt_discountedCallBrownian_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_discountedCallBrownian_x

/-- info: 'MathFin.hasDerivAt_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_integral_call

/-- info: 'MathFin.hasDerivAt_iteratedDeriv_bsCallFormula_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_iteratedDeriv_bsCallFormula_pde

/-- info: 'MathFin.hasDerivAt_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_jumpDiffusionCallPrice_strike

/-- info: 'MathFin.hasDerivAt_jumpDiffusionDigitalPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_jumpDiffusionDigitalPrice_strike

/-- info: 'MathFin.hasDerivAt_log_sabrBackbone_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_log_sabrBackbone_exp

/-- info: 'MathFin.hasDerivAt_marketPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_marketPrice_S

/-- info: 'MathFin.hasDerivAt_matrixRiccatiCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_matrixRiccatiCoeff

/-- info: 'MathFin.hasDerivAt_mertonCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mertonCallPrice_sigma

/-- info: 'MathFin.hasDerivAt_mertonCallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mertonCallPrice_spot

/-- info: 'MathFin.hasDerivAt_mertonCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mertonCallPrice_strike

/-- info: 'MathFin.hasDerivAt_mertonDigitalPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mertonDigitalPrice_strike

/-- info: 'MathFin.hasDerivAt_mmMatrixValueCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mmMatrixValueCoeff

/-- info: 'MathFin.hasDerivAt_neg_log_cirBondPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_neg_log_cirBondPrice

/-- info: 'MathFin.hasDerivAt_neg_log_zcbFormula_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_neg_log_zcbFormula_T

/-- info: 'MathFin.hasDerivAt_portfolioVaRN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_portfolioVaRN

/-- info: 'MathFin.hasDerivAt_riccatiCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_riccatiCoeff

/-- info: 'MathFin.hasDerivAt_sigma_deriv_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_sigma_deriv_deriv_bsCallPrice_S

/-- info: 'MathFin.hasDerivAt_tau_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_tau_deriv_bsCallPrice_S

/-- info: 'MathFin.hasDerivAt_tau_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_tau_deriv_bsCallPrice_sigma

/-- info: 'MathFin.hasDerivAt_tau_deriv_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_tau_deriv_deriv_bsCallPrice_S

/-- info: 'MathFin.hasDerivAt_thieleReserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_thieleReserve

/-- info: 'MathFin.hasDerivAt_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_wangTransform

/-- info: 'MathFin.hasEMMMultiState_iff_exists_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasEMMMultiState_iff_exists_isEMM

/-- info: 'MathFin.hasEMMTwoState_iff_not_hasArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasEMMTwoState_iff_not_hasArbitrage

/-- info: 'MathFin.hasEMM_multi_iff_not_hasArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasEMM_multi_iff_not_hasArbitrage

/-- info: 'MathFin.hasFDerivAt_portfolioVaRN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasFDerivAt_portfolioVaRN

/-- info: 'MathFin.hasGaussianLaw_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasGaussianLaw_gaussianPair

/-- info: 'MathFin.hasLaw_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasLaw_cdf

/-- info: 'MathFin.hasLaw_forwardMeasure_wienerIntegralLp_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasLaw_forwardMeasure_wienerIntegralLp_stopped

/-- info: 'MathFin.hasLaw_fracDiff_one_driftEstimator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasLaw_fracDiff_one_driftEstimator

/-- info: 'MathFin.hasLaw_quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasLaw_quantile

/-- info: 'MathFin.hasNoSharpRises_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasNoSharpRises_id

/-- info: 'MathFin.hasSum_fracDiffWeight_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasSum_fracDiffWeight_mul_pow

/-- info: 'MathFin.hasSum_mul_measureReal_compoundSum_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasSum_mul_measureReal_compoundSum_poisson

/-- info: 'MathFin.hazardSurvival_eq_const_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hazardSurvival_eq_const_survival

/-- info: 'MathFin.hazardSurvival_lossHazard_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hazardSurvival_lossHazard_split

/-- info: 'MathFin.hazard_eq_neg_log_deriv_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hazard_eq_neg_log_deriv_survival

/-- info: 'MathFin.hedgeWeight_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hedgeWeight_eq_beta

/-- info: 'MathFin.herfindahl_card_inv_le_of_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.herfindahl_card_inv_le_of_sum_one

/-- info: 'MathFin.heynenKatA_call_rho_zero_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.heynenKatA_call_rho_zero_eq_bsCallFormula

/-- info: 'MathFin.hkMu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hkMu

/-- info: 'MathFin.impliedCorrelation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedCorrelation_unique

/-- info: 'MathFin.impliedVol_bisection_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_bisection_converges

/-- info: 'MathFin.impliedVol_eq_model_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_eq_model_vol

/-- info: 'MathFin.impliedVol_eq_zero_iff_not_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_eq_zero_iff_not_mem_Ioo

/-- info: 'MathFin.impliedVol_safeguardedNewton_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_safeguardedNewton_converges

/-- info: 'MathFin.impliedVol_safeguardedNewton_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_safeguardedNewton_market

/-- info: 'MathFin.implied_volatility_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.implied_volatility_unique

/-- info: 'MathFin.indepFun_of_purged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.indepFun_of_purged

/-- info: 'MathFin.indep_iSup_of_purged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.indep_iSup_of_purged

/-- info: 'MathFin.indexVar_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.indexVar_equicorrelation

/-- info: 'MathFin.indexVar_impliedCorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.indexVar_impliedCorrelation

/-- info: 'MathFin.informationRatio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.informationRatio_scale_invariant

/-- info: 'MathFin.integrable_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integrable_compoundPoisson

/-- info: 'MathFin.integrable_exp_expAtomLaw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integrable_exp_expAtomLaw_iff

/-- info: 'MathFin.integral_abs_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_abs_gaussianReal

/-- info: 'MathFin.integral_basket_eq_basketM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_basket_eq_basketM1

/-- info: 'MathFin.integral_basket_sq_eq_basketM2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_basket_sq_eq_basketM2

/-- info: 'MathFin.integral_betterOfTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_betterOfTwo

/-- info: 'MathFin.integral_bilinear_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_bilinear_pairing

/-- info: 'MathFin.integral_bivariateNormalCDF_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_bivariateNormalCDF_sub_mul

/-- info: 'MathFin.integral_bsCallFormula_mul_exp_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_bsCallFormula_mul_exp_gaussianReal

/-- info: 'MathFin.integral_call_le_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_le_mul_exp

/-- info: 'MathFin.integral_call_tilted_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_tilted_eq_merton

/-- info: 'MathFin.integral_call_tilted_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_tilted_eq_mertonCallPrice

/-- info: 'MathFin.integral_call_tilted_zero_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_tilted_zero_eq_bsCallFormula

/-- info: 'MathFin.integral_chooser_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_chooser_brownian

/-- info: 'MathFin.integral_chooser_brownian_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_chooser_brownian_eq_value

/-- info: 'MathFin.integral_comp_prodMk_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_comp_prodMk_of_indepFun

/-- info: 'MathFin.integral_compoundPoisson_mgf_gammaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_compoundPoisson_mgf_gammaMeasure

/-- info: 'MathFin.integral_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_compoundSum_of_poissonCount

/-- info: 'MathFin.integral_discounted_v3PositionValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_discounted_v3PositionValue_le

/-- info: 'MathFin.integral_exp_const_mul_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_exp_const_mul_jumpDiffusionIncrementLaw

/-- info: 'MathFin.integral_exp_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_exp_gaussianReal

/-- info: 'MathFin.integral_exp_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_exp_jumpDiffusionIncrementLaw

/-- info: 'MathFin.integral_exp_mul_kouJumpLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_exp_mul_kouJumpLaw

/-- info: 'MathFin.integral_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_gaussianPair

/-- info: 'MathFin.integral_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_id_jumpDiffusionIncrementLaw

/-- info: 'MathFin.integral_itoLevyIntegralL2_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_itoLevyIntegralL2_eq_zero

/-- info: 'MathFin.integral_jumpQV_clipSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_jumpQV_clipSimple

/-- info: 'MathFin.integral_jumpQV_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_jumpQV_eq_integral_sq

/-- info: 'MathFin.integral_jumpQV_sub_compensator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_jumpQV_sub_compensator

/-- info: 'MathFin.integral_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_logContract

/-- info: 'MathFin.integral_logContract_of_integral_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_logContract_of_integral_exp

/-- info: 'MathFin.integral_log_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_log_eq_strip

/-- info: 'MathFin.integral_log_eq_strip_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_log_eq_strip_jumpDiffusion

/-- info: 'MathFin.integral_log_forward_div_bsTerminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_log_forward_div_bsTerminal_eq

/-- info: 'MathFin.integral_lpValue_eq_exp_mul_integral_hodlValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_lpValue_eq_exp_mul_integral_hodlValue

/-- info: 'MathFin.integral_max_sub_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_max_sub_compoundPoisson

/-- info: 'MathFin.integral_max_sub_succ_mul_of_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_max_sub_succ_mul_of_lattice

/-- info: 'MathFin.integral_mertonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_mertonSpot

/-- info: 'MathFin.integral_numeraireMeasure_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_numeraireMeasure_wienerIntegralLp

/-- info: 'MathFin.integral_posPart_oneFactorPD_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_posPart_oneFactorPD_sub

/-- info: 'MathFin.integral_posPart_sub_mono_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_posPart_sub_mono_of_martingale

/-- info: 'MathFin.integral_scaledHermite_vasicekShortRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_scaledHermite_vasicekShortRate

/-- info: 'MathFin.integral_sq_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sq_jumpDiffusionIncrementLaw

/-- info: 'MathFin.integral_sqrt_lognormalVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sqrt_lognormalVariance

/-- info: 'MathFin.integral_stoppedValue_snellLargestTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_stoppedValue_snellLargestTime

/-- info: 'MathFin.integral_sub_cond_gpdMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sub_cond_gpdMeasure

/-- info: 'MathFin.isCoherentRiskMeasure_distortionRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_distortionRisk

/-- info: 'MathFin.isCoherentRiskMeasure_distortionRisk_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_distortionRisk_wangTransform

/-- info: 'MathFin.isCoherentRiskMeasure_expectile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_expectile

/-- info: 'MathFin.isCoherentRiskMeasure_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_neg_iff

/-- info: 'MathFin.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum

/-- info: 'MathFin.isCoherentRiskMeasure_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_superhedgingPrice

/-- info: 'MathFin.isCompleteMarket_horizonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCompleteMarket_horizonSpot

/-- info: 'MathFin.isConcaveDistortion_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isConcaveDistortion_wangTransform

/-- info: 'MathFin.isConvexRiskMeasure_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isConvexRiskMeasure_entropicRisk

/-- info: 'MathFin.isCopula_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCopula_copulaOf

/-- info: 'MathFin.isEMM_horizonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isEMM_horizonSpot

/-- info: 'MathFin.isEMM_one_iff_onePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isEMM_one_iff_onePeriod

/-- info: 'MathFin.isGreatest_choquet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isGreatest_choquet

/-- info: 'MathFin.isGreatest_entropicRisk_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isGreatest_entropicRisk_dual

/-- info: 'MathFin.isGreatest_integral_mul_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isGreatest_integral_mul_expectedShortfall

/-- info: 'MathFin.isLeast_integral_sup_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_integral_sup_sub

/-- info: 'MathFin.isLeast_rockafellarUryasev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_rockafellarUryasev

/-- info: 'MathFin.isLeast_rockafellarUryasev_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_rockafellarUryasev_compoundPoisson

/-- info: 'MathFin.isLeast_rockafellarUryasev_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_rockafellarUryasev_lattice

/-- info: 'MathFin.isLeast_superhedge_sSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_superhedge_sSup

/-- info: 'MathFin.isLeast_superhedge_sSup_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_superhedge_sSup_of_bddBelow

/-- info: 'MathFin.isLocalizingSequence_exitTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLocalizingSequence_exitTime

/-- info: 'MathFin.isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec

/-- info: 'MathFin.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec

/-- info: 'MathFin.isMin_iff_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isMin_iff_lagrangian_FOC

/-- info: 'MathFin.isPricingMeasure_insuredMarket_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isPricingMeasure_insuredMarket_tilted

/-- info: 'MathFin.isPricingMeasure_insuredMarket_tilted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isPricingMeasure_insuredMarket_tilted_iff

/-- info: 'MathFin.isPricingMeasure_pairFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isPricingMeasure_pairFlipMeasure

/-- info: 'MathFin.isPricingMeasure_trinomialLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isPricingMeasure_trinomialLaw

/-- info: 'MathFin.isRiskParity_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isRiskParity_two_iff

/-- info: 'MathFin.isStoppingTime_blackCoxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isStoppingTime_blackCoxDefaultTime

/-- info: 'MathFin.isStoppingTime_hittingAfter_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isStoppingTime_hittingAfter_of_open

/-- info: 'MathFin.isTangentPortfolioN_covariance_and_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isTangentPortfolioN_covariance_and_variance_le

/-- info: 'MathFin.isTangent_of_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isTangent_of_proportional

/-- info: 'MathFin.isVarianceOptimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isVarianceOptimal_iff

/-- info: 'MathFin.iteratedDeriv_add_two_bsCallFormula_eq_spotPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.iteratedDeriv_add_two_bsCallFormula_eq_spotPoly

/-- info: 'MathFin.iteratedDeriv_add_two_price_eq_spotPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.iteratedDeriv_add_two_price_eq_spotPoly

/-- info: 'MathFin.iteratedDeriv_bsCallPrice_S_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.iteratedDeriv_bsCallPrice_S_eq_formula

/-- info: 'MathFin.itoDrift_expectation_identity_adaptedItoProcess_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoDrift_expectation_identity_adaptedItoProcess_of_le

/-- info: 'MathFin.itoDrift_expectation_identity_adapted_at_adaptedItoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoDrift_expectation_identity_adapted_at_adaptedItoProcess

/-- info: 'MathFin.itoIntegralCLM_surjective_onto_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoIntegralCLM_surjective_onto_centered

/-- info: 'MathFin.itoLevyIntegralL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoLevyIntegralL2_norm

/-- info: 'MathFin.ito_formula_L2_bddDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_L2_bddDeriv

/-- info: 'MathFin.ito_formula_gbm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_gbm

/-- info: 'MathFin.ito_formula_itoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_itoProcess

/-- info: 'MathFin.ito_formula_td_L2_bddDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_td_L2_bddDeriv

/-- info: 'MathFin.ito_formula_td_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_td_localized

/-- info: 'MathFin.ito_formula_td_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_td_process

/-- info: 'MathFin.ito_formula_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_unrestricted

/-- info: 'MathFin.ito_formula_unrestricted_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_unrestricted_local

/-- info: 'MathFin.jensenProxy_le_bossuProxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jensenProxy_le_bossuProxy

/-- info: 'MathFin.jointMigration_eq_of_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jointMigration_eq_of_mem_Ioo

/-- info: 'MathFin.joint_stdev_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.joint_stdev_le

/-- info: 'MathFin.juValueRaw_eq_juValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.juValueRaw_eq_juValue

/-- info: 'MathFin.jumpDiffusionCallPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionCallPrice_eq

/-- info: 'MathFin.jumpDiffusionCallPrice_eq_of_compensated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionCallPrice_eq_of_compensated

/-- info: 'MathFin.jumpDiffusionCallPrice_gaussian_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionCallPrice_gaussian_eq_mertonCallPrice

/-- info: 'MathFin.jumpDiffusionCallPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionCallPrice_zero

/-- info: 'MathFin.jumpDiffusionDensity_div_eq_lognormalTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDensity_div_eq_lognormalTerminalPDF

/-- info: 'MathFin.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF

/-- info: 'MathFin.jumpDiffusionDensity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDensity_pos

/-- info: 'MathFin.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalPrice

/-- info: 'MathFin.jumpDiffusionDigitalPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDigitalPrice_zero

/-- info: 'MathFin.jumpDiffusionExponent_zero_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionExponent_zero_esscher

/-- info: 'MathFin.jumpDiffusionHyp_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionHyp_canonical

/-- info: 'MathFin.jumpDiffusionIncrementLaw_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_conv

/-- info: 'MathFin.jumpDiffusionIncrementLaw_eq_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_eq_conv

/-- info: 'MathFin.jumpDiffusionIncrementLaw_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_eq_iff

/-- info: 'MathFin.jumpDiffusionIncrementLaw_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_eq_withDensity

/-- info: 'MathFin.jumpDiffusionIncrementLaw_gaussian_map_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_gaussian_map_mul_exp

/-- info: 'MathFin.jumpDiffusionIncrementLaw_map_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_map_const_mul

/-- info: 'MathFin.jumpDiffusionIncrementLaw_map_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_map_mul_exp

/-- info: 'MathFin.jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero

/-- info: 'MathFin.jumpDiffusionIncrementLaw_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_tilted

/-- info: 'MathFin.jumpDiffusionIncrementLaw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_zero

/-- info: 'MathFin.jumpDiffusionIncrementLaw_zero_map_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_zero_map_mul_exp

/-- info: 'MathFin.jumpDiffusionProcess_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionProcess_brownian

/-- info: 'MathFin.jumpDiffusionPutPrice_gaussian_eq_mertonPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionPutPrice_gaussian_eq_mertonPutPrice

/-- info: 'MathFin.jumpDiffusionPutPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionPutPrice_zero

/-- info: 'MathFin.jumpDiffusion_call_eq_integral_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_call_eq_integral_bsCallFormula

/-- info: 'MathFin.jumpDiffusion_call_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_call_le

/-- info: 'MathFin.jumpDiffusion_call_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_call_lt

/-- info: 'MathFin.jumpDiffusion_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_impliedVol_gt

/-- info: 'MathFin.jumpDiffusion_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract

/-- info: 'MathFin.jumpDiffusion_logContract_le_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract_le_variance

/-- info: 'MathFin.jumpDiffusion_logContract_lt_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract_lt_variance

/-- info: 'MathFin.jumpDiffusion_logContract_sub_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract_sub_variance

/-- info: 'MathFin.kellyFraction_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyFraction_eq_zero_iff

/-- info: 'MathFin.kellyFraction_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyFraction_lt_one

/-- info: 'MathFin.kellyFraction_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyFraction_pos_iff

/-- info: 'MathFin.kellyGrowth_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyGrowth_deriv_at_kelly

/-- info: 'MathFin.kellyGrowth_n_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyGrowth_n_periods

/-- info: 'MathFin.kellyMarket_numeraire_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyMarket_numeraire_portfolio

/-- info: 'MathFin.kellyNumeraire_isRiskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyNumeraire_isRiskNeutral

/-- info: 'MathFin.kelly_n_periods_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kelly_n_periods_deriv_at_kelly

/-- info: 'MathFin.kelly_statePrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kelly_statePrices

/-- info: 'MathFin.kirkSpreadPrice_zero_eq_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kirkSpreadPrice_zero_eq_expected

/-- info: 'MathFin.kmvPD_eq_one_sub_survival_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kmvPD_eq_one_sub_survival_probability

/-- info: 'MathFin.kmvPD_eq_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kmvPD_eq_shift

/-- info: 'MathFin.kmvPD_eq_shift_of_physicalDefault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kmvPD_eq_shift_of_physicalDefault

/-- info: 'MathFin.knockIn_add_knockOut_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.knockIn_add_knockOut_eq_bsCallFormula

/-- info: 'MathFin.knockIn_add_knockOut_eq_vanilla' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.knockIn_add_knockOut_eq_vanilla

/-- info: 'MathFin.kyleEquilibriumCoefficients_of_profit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibriumCoefficients_of_profit

/-- info: 'MathFin.kyleEquilibrium_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_exists

/-- info: 'MathFin.kyleEquilibrium_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_iff

/-- info: 'MathFin.kyleEquilibrium_noPriceManipulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_noPriceManipulation

/-- info: 'MathFin.kyleEquilibrium_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_unique

/-- info: 'MathFin.kyleModel_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleModel_prod

/-- info: 'MathFin.lagrangian_FOC_of_variance_isMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lagrangian_FOC_of_variance_isMin

/-- info: 'MathFin.lastSurvivor_annuity_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lastSurvivor_annuity_eq_value

/-- info: 'MathFin.lattice_variance_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lattice_variance_lower_bound

/-- info: 'MathFin.le_chainComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.le_chainComplete

/-- info: 'MathFin.le_mpUpperEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.le_mpUpperEdge

/-- info: 'MathFin.le_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.le_superhedgingPrice

/-- info: 'MathFin.levelPaymentBalance_eq_annuityValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.levelPaymentBalance_eq_annuityValue

/-- info: 'MathFin.levyIntegralProcess_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.levyIntegralProcess_ae_eq

/-- info: 'MathFin.lifeAnnuityDue_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lifeAnnuityDue_const

/-- info: 'MathFin.lifeAnnuityDue_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lifeAnnuityDue_eq_value

/-- info: 'MathFin.likelihoodRatioDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.likelihoodRatioDeltaPayoff_mean

/-- info: 'MathFin.limsup_impliedVol_eq_piterbargValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.limsup_impliedVol_eq_piterbargValue

/-- info: 'MathFin.lintegral_lognormalTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lintegral_lognormalTerminalPDF_eq_one

/-- info: 'MathFin.lintegral_mertonTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lintegral_mertonTerminalPDF_eq_one

/-- info: 'MathFin.localMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.localMartingaleLaws

/-- info: 'MathFin.localMartingaleValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.localMartingaleValues

/-- info: 'MathFin.localMartingaleValues_eq_Ioo_of_not_replicable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.localMartingaleValues_eq_Ioo_of_not_replicable

/-- info: 'MathFin.localMartingaleValues_eq_Ioo_or_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.localMartingaleValues_eq_Ioo_or_Ioc

/-- info: 'MathFin.log_forward_div_bsTerminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.log_forward_div_bsTerminal_eq

/-- info: 'MathFin.lognormalTerminalPDF_change_of_variables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lognormalTerminalPDF_change_of_variables

/-- info: 'MathFin.lognormalTerminalPDF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lognormalTerminalPDF_nonneg

/-- info: 'MathFin.lookbackFloatingCall_ge_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lookbackFloatingCall_ge_bsCallFormula

/-- info: 'MathFin.lookbackFloatingCall_ge_marketPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lookbackFloatingCall_ge_marketPrice

/-- info: 'MathFin.lookback_payoff_ge_vanilla' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lookback_payoff_ge_vanilla

/-- info: 'MathFin.lp_continuous_martingale_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lp_continuous_martingale_full

/-- info: 'MathFin.lundberg_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lundberg_inequality

/-- info: 'MathFin.map_mul_exp_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.map_mul_exp_withDensity

/-- info: 'MathFin.map_pair_gaussianFactorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.map_pair_gaussianFactorVec

/-- info: 'MathFin.margrabe_exchange_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.margrabe_exchange_price

/-- info: 'MathFin.margrabe_exchange_price_numeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.margrabe_exchange_price_numeraire

/-- info: 'MathFin.marketCallPrice_bisect_threshold_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marketCallPrice_bisect_threshold_root

/-- info: 'MathFin.marketPrice_spot_tangent_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marketPrice_spot_tangent_lt

/-- info: 'MathFin.market_currencySwapForwards_price_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.market_currencySwapForwards_price_zero

/-- info: 'MathFin.market_equitySwap_zero_at_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.market_equitySwap_zero_at_reset

/-- info: 'MathFin.markovPathMeasure_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.markovPathMeasure_cylinder

/-- info: 'MathFin.markovPathMeasure_strong_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.markovPathMeasure_strong_markov

/-- info: 'MathFin.marshallOlkin_firstToDefault_spread_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marshallOlkin_firstToDefault_spread_lt

/-- info: 'MathFin.marshallOlkin_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marshallOlkin_survival

/-- info: 'MathFin.martingalePrice_eq_of_replicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingalePrice_eq_of_replicates

/-- info: 'MathFin.martingaleTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingaleTransform

/-- info: 'MathFin.martingaleTransform_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingaleTransform_isMartingale

/-- info: 'MathFin.martingaleTransform_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingaleTransform_real

/-- info: 'MathFin.martingale_ae_tendsto_and_eLpNorm_two_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_ae_tendsto_and_eLpNorm_two_tendsto

/-- info: 'MathFin.martingale_compensated_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_compensated_claims

/-- info: 'MathFin.martingale_exp_sub_of_indep_increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_exp_sub_of_indep_increments

/-- info: 'MathFin.martingale_iff_pricesGainsAtZero_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_iff_pricesGainsAtZero_of_pricePath

/-- info: 'MathFin.martingale_levyIntegralProcess_eLpNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_levyIntegralProcess_eLpNorm_le

/-- info: 'MathFin.martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_representation

/-- info: 'MathFin.maxRelativeDrawdown_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.maxRelativeDrawdown_const_mul

/-- info: 'MathFin.maximumDrawdown_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.maximumDrawdown_scale

/-- info: 'MathFin.measureReal_compoundSum_panjer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_compoundSum_panjer

/-- info: 'MathFin.measureReal_compoundSum_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_compoundSum_poisson

/-- info: 'MathFin.measureReal_iInter_default_eq_integral_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_iInter_default_eq_integral_pow

/-- info: 'MathFin.measureReal_le_eq_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_le_eq_copulaOf

/-- info: 'MathFin.measureReal_oneFactorPD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_oneFactorPD_le

/-- info: 'MathFin.measureReal_poisson_max_gpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_poisson_max_gpd

/-- info: 'MathFin.measureReal_valueAtRisk_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_valueAtRisk_lt

/-- info: 'MathFin.measure_eq_of_integral_call_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_integral_call_eq

/-- info: 'MathFin.measure_eq_of_pricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_pricesGainsAtZero

/-- info: 'MathFin.measure_eq_of_replicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_replicates

/-- info: 'MathFin.measure_inter_hittingAfter_Ici_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_inter_hittingAfter_Ici_add_le

/-- info: 'MathFin.medianShortfall_eq_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.medianShortfall_eq_valueAtRisk

/-- info: 'MathFin.mem_extremePoints_localMartingaleLaws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mem_extremePoints_localMartingaleLaws_iff

/-- info: 'MathFin.mertonCallPrice_eq_classic_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_eq_classic_tsum

/-- info: 'MathFin.mertonCallPrice_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_eq_tsum

/-- info: 'MathFin.mertonCallPrice_strictConvexOn_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_strictConvexOn_spot

/-- info: 'MathFin.mertonCallPrice_strictConvexOn_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_strictConvexOn_strike

/-- info: 'MathFin.mertonCallPrice_strictMonoOn_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_strictMonoOn_sigma

/-- info: 'MathFin.mertonCallPrice_strictMonoOn_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_strictMonoOn_spot

/-- info: 'MathFin.mertonDelta_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonDelta_lt_one

/-- info: 'MathFin.mertonDelta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonDelta_pos

/-- info: 'MathFin.mertonGamma_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonGamma_pos

/-- info: 'MathFin.mertonJump_logContract_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonJump_logContract_variance

/-- info: 'MathFin.mertonTerminalPDF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonTerminalPDF_nonneg

/-- info: 'MathFin.mertonVega_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonVega_pos

/-- info: 'MathFin.merton_put_call_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.merton_put_call_parity

/-- info: 'MathFin.minPortfolioVarTwo_perfect_anticorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.minPortfolioVarTwo_perfect_anticorr

/-- info: 'MathFin.min_le_tailExpMomentIndex_expSpreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.min_le_tailExpMomentIndex_expSpreadLaw

/-- info: 'MathFin.minimum_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.minimum_survival

/-- info: 'MathFin.mmHalfSpread_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mmHalfSpread_const

/-- info: 'MathFin.mmSkew_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mmSkew_linear

/-- info: 'MathFin.modifiedNumerator_eq_macaulayNumerator_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.modifiedNumerator_eq_macaulayNumerator_div

/-- info: 'MathFin.monotone_pow_apply_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.monotone_pow_apply_absorbing

/-- info: 'MathFin.mpLowerEdge_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mpLowerEdge_inv

/-- info: 'MathFin.mpLowerEdge_le_variance_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mpLowerEdge_le_variance_of_le_one

/-- info: 'MathFin.mpUpperEdge_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mpUpperEdge_const_mul

/-- info: 'MathFin.mpUpperEdge_eq_variance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mpUpperEdge_eq_variance_iff

/-- info: 'MathFin.mpUpperEdge_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mpUpperEdge_inv

/-- info: 'MathFin.mpUpperEdge_sub_mpLowerEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mpUpperEdge_sub_mpLowerEdge

/-- info: 'MathFin.mul_le_dotProduct_mulVec_equicorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mul_le_dotProduct_mulVec_equicorrelated

/-- info: 'MathFin.natDegree_bsSpotPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.natDegree_bsSpotPoly_eq

/-- info: 'MathFin.newtonSeq_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.newtonSeq_tendsto_root

/-- info: 'MathFin.newtonStep_quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.newtonStep_quadratic_error

/-- info: 'MathFin.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM

/-- info: 'MathFin.noArbitrage_horizonSpot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_horizonSpot_iff

/-- info: 'MathFin.noArbitrage_iff_exists_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_iff_exists_isEMM

/-- info: 'MathFin.noArbitrage_iff_noArbitrageLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_iff_noArbitrageLocal

/-- info: 'MathFin.noArbitrage_of_emm_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_of_emm_multi

/-- info: 'MathFin.noSemistaticArbitrage_of_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noSemistaticArbitrage_of_calibrated

/-- info: 'MathFin.normalizedSpread_hasLaw_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.normalizedSpread_hasLaw_std

/-- info: 'MathFin.not_differentiableAt_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_differentiableAt_jumpDiffusionCallPrice_strike

/-- info: 'MathFin.not_exists_isCoherentRiskMeasure_log_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_exists_isCoherentRiskMeasure_log_acceptance

/-- info: 'MathFin.not_exists_isCopula_frechetLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_exists_isCopula_frechetLower

/-- info: 'MathFin.not_exists_nonneg_lattice_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_exists_nonneg_lattice_scheme

/-- info: 'MathFin.not_isElicitable_expectedShortfall_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_isElicitable_expectedShortfall_integrable

/-- info: 'MathFin.not_tendsto_qdfpK12_endpoint_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_tendsto_qdfpK12_endpoint_holder

/-- info: 'MathFin.nthMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.nthMoment_terminal

/-- info: 'MathFin.nullSingletonClass_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.nullSingletonClass_jumpDiffusionIncrementLaw

/-- info: 'MathFin.numeraireMeasure_wiener_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.numeraireMeasure_wiener_isBrownianOn

/-- info: 'MathFin.ofReal_exp_le_jumpDiffusionIncrementLaw_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ofReal_exp_le_jumpDiffusionIncrementLaw_singleton

/-- info: 'MathFin.oneFactorPD_tendsto_pi_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactorPD_tendsto_pi_one

/-- info: 'MathFin.oneFactorPD_tendsto_pi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactorPD_tendsto_pi_zero

/-- info: 'MathFin.oneFactorPD_tendsto_rho_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactorPD_tendsto_rho_one_eq

/-- info: 'MathFin.oneFactorPD_tendsto_rho_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactorPD_tendsto_rho_one_gt

/-- info: 'MathFin.oneFactorPD_tendsto_rho_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactorPD_tendsto_rho_one_lt

/-- info: 'MathFin.oneFactorPD_tendsto_rho_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactorPD_tendsto_rho_zero

/-- info: 'MathFin.oneFactor_measureReal_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactor_measureReal_default

/-- info: 'MathFin.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula

/-- info: 'MathFin.oneFactor_measureReal_iInter_default_of_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactor_measureReal_iInter_default_of_thresholds

/-- info: 'MathFin.oneFactor_measureReal_inter_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactor_measureReal_inter_default

/-- info: 'MathFin.oneFactor_measureReal_inter_default_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactor_measureReal_inter_default_sub_mul

/-- info: 'MathFin.one_sub_div_le_prob_healthFactorV2_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.one_sub_div_le_prob_healthFactorV2_lt_one

/-- info: 'MathFin.ouSigmaSqFromVar_variance_ouStepResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ouSigmaSqFromVar_variance_ouStepResidual

/-- info: 'MathFin.ouStepResidual_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ouStepResidual_hasLaw

/-- info: 'MathFin.parSwapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.parSwapRate

/-- info: 'MathFin.pathwiseDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pathwiseDeltaPayoff_mean

/-- info: 'MathFin.pathwiseDelta_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pathwiseDelta_deriv

/-- info: 'MathFin.payerSwapValue_zcbFormula_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.payerSwapValue_zcbFormula_eq_zero_iff

/-- info: 'MathFin.piecewiseLinear_eq_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.piecewiseLinear_eq_knot

/-- info: 'MathFin.piecewiseLinear_eq_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.piecewiseLinear_eq_segment

/-- info: 'MathFin.portfolioVarTwo_at_minVarWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.portfolioVarTwo_at_minVarWeight

/-- info: 'MathFin.portfolioVarTwo_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.portfolioVarTwo_eq_dotProduct

/-- info: 'MathFin.portfolioVarTwo_eq_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.portfolioVarTwo_eq_quad

/-- info: 'MathFin.portfolioVarTwo_eq_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.portfolioVarTwo_eq_variance

/-- info: 'MathFin.portfolioVarTwo_ge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.portfolioVarTwo_ge_min

/-- info: 'MathFin.posSemidef_equicorrelationMatrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.posSemidef_equicorrelationMatrix_iff

/-- info: 'MathFin.powerForward_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.powerForward_price

/-- info: 'MathFin.prefersEU_affine_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prefersEU_affine_invariant

/-- info: 'MathFin.prefersEU_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prefersEU_continuity

/-- info: 'MathFin.prefersEU_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prefersEU_independence

/-- info: 'MathFin.premium_ge_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.premium_ge_mean

/-- info: 'MathFin.price_fixedFlows_expNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.price_fixedFlows_expNumeraire

/-- info: 'MathFin.price_insuredMarket_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.price_insuredMarket_tilted

/-- info: 'MathFin.price_twoAssetMarket_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.price_twoAssetMarket_pay

/-- info: 'MathFin.pricedReturn_le_of_kkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pricedReturn_le_of_kkt

/-- info: 'MathFin.prob_blackCoxDefaultTime_le_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_blackCoxDefaultTime_le_eq_blackCoxPD

/-- info: 'MathFin.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD

/-- info: 'MathFin.prob_exists_pathAssets_le_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_exists_pathAssets_le_eq_blackCoxPD

/-- info: 'MathFin.prob_healthFactorV1_lt_one_eq_kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_healthFactorV1_lt_one_eq_kmvPD

/-- info: 'MathFin.prob_healthFactorV2_lt_one_le_kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_healthFactorV2_lt_one_le_kmvPD

/-- info: 'MathFin.prob_lt_blackCoxDefaultTime_eq_one_sub_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_lt_blackCoxDefaultTime_eq_one_sub_blackCoxPD

/-- info: 'MathFin.processToLpPredictable_coeFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.processToLpPredictable_coeFn

/-- info: 'MathFin.ptCA_down_add_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ptCA_down_add_up

/-- info: 'MathFin.ptCA_down_monitored_full_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ptCA_down_monitored_full_life

/-- info: 'MathFin.ptDownOutCall_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ptDownOutCall_eq_image

/-- info: 'MathFin.ptDownOutCall_eq_image_printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ptDownOutCall_eq_image_printed

/-- info: 'MathFin.ptDownOutCall_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ptDownOutCall_scale

/-- info: 'MathFin.ptDownOutCall_zero_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ptDownOutCall_zero_barrier

/-- info: 'MathFin.putCall_parity_from_no_arbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.putCall_parity_from_no_arbitrage

/-- info: 'MathFin.quantile_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quantile_gaussianReal

/-- info: 'MathFin.quantile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quantile_le_iff

/-- info: 'MathFin.quantile_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quantile_map

/-- info: 'MathFin.quantoForward_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quantoForward_of_gaussian

/-- info: 'MathFin.quantoOption_eq_blackOnQuantoForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quantoOption_eq_blackOnQuantoForward

/-- info: 'MathFin.quanto_correction_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quanto_correction_factor

/-- info: 'MathFin.quoteConstA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quoteConstA

/-- info: 'MathFin.quoteConstB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quoteConstB

/-- info: 'MathFin.realisedCorrelation_eq_pairAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.realisedCorrelation_eq_pairAverage

/-- info: 'MathFin.realisedCorrelation_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.realisedCorrelation_equicorrelation

/-- info: 'MathFin.reflectionPrincipleEquivBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.reflectionPrincipleEquivBelow

/-- info: 'MathFin.reflection_principle_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.reflection_principle_card

/-- info: 'MathFin.relativeDrawdown_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.relativeDrawdown_const_mul

/-- info: 'MathFin.relativeRiskAversion_crraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.relativeRiskAversion_crraUtility

/-- info: 'MathFin.relativeRiskAversion_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.relativeRiskAversion_log

/-- info: 'MathFin.replicating_payoff_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.replicating_payoff_down

/-- info: 'MathFin.replicating_payoff_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.replicating_payoff_up

/-- info: 'MathFin.replicating_portfolio_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.replicating_portfolio_cost

/-- info: 'MathFin.representingSet_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.representingSet_expectedShortfall

/-- info: 'MathFin.reversionary_annuity_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.reversionary_annuity_eq_value

/-- info: 'MathFin.rho_lt_one_of_pairMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.rho_lt_one_of_pairMass_nonneg

/-- info: 'MathFin.riskParityWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.riskParityWeightTwo

/-- info: 'MathFin.risk_parity_equal_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.risk_parity_equal_contribution

/-- info: 'MathFin.rockafellarUryasev_add_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.rockafellarUryasev_add_of_gap

/-- info: 'MathFin.rollSpread_eq_two_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.rollSpread_eq_two_mul_sqrt

/-- info: 'MathFin.sSup_mem_localMartingaleValues_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sSup_mem_localMartingaleValues_iff

/-- info: 'MathFin.sabrATMVol_black_futures_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_black_futures_price

/-- info: 'MathFin.sabrATMVol_bsCallFormula_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_bsCallFormula_delta_chainRule

/-- info: 'MathFin.sabrATMVol_bsCallFormula_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_bsCallFormula_vega_chainRule

/-- info: 'MathFin.sabrATMVol_marketPrice_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_marketPrice_delta_chainRule

/-- info: 'MathFin.sabrATMVol_marketPrice_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_marketPrice_vega_chainRule

/-- info: 'MathFin.saccrEAD_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.saccrEAD_mono

/-- info: 'MathFin.sampleSharpe_eq_sharpeRatio_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sampleSharpe_eq_sharpeRatio_sample

/-- info: 'MathFin.schwartzFuturesPrice_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzFuturesPrice_eq_integral

/-- info: 'MathFin.schwartzSmithChiXi_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithChiXi_covariance

/-- info: 'MathFin.schwartzSmithChi_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithChi_hasLaw

/-- info: 'MathFin.schwartzSmithExpectedSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithExpectedSpot

/-- info: 'MathFin.schwartzSmithFuturesPrice_eq_spotMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithFuturesPrice_eq_spotMean

/-- info: 'MathFin.schwartzSmithLogSpot_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithLogSpot_hasLaw

/-- info: 'MathFin.schwartzSmithMarket_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithMarket_isPricingMeasure

/-- info: 'MathFin.secondMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.secondMoment_terminal

/-- info: 'MathFin.second_FTAP_single_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.second_FTAP_single_period

/-- info: 'MathFin.sharpeRatio_scaleT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sharpeRatio_scaleT

/-- info: 'MathFin.sharpeRatio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sharpeRatio_scale_invariant

/-- info: 'MathFin.sharpeSqTwo_critical_iff_crossProduct_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sharpeSqTwo_critical_iff_crossProduct_FOC

/-- info: 'MathFin.shoutFloorAtmPut_eq_marketPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.shoutFloorAtmPut_eq_marketPut

/-- info: 'MathFin.shoutFloor_g_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.shoutFloor_g_strictMonoOn

/-- info: 'MathFin.smul_dotProduct_mulVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.smul_dotProduct_mulVec_smul

/-- info: 'MathFin.snellEnvelope_discounted_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellEnvelope_discounted_bermudanPrice

/-- info: 'MathFin.snellEnvelope_doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellEnvelope_doob_decomposition

/-- info: 'MathFin.snellEnvelope_optimalStopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellEnvelope_optimalStopping

/-- info: 'MathFin.snellLargestTime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellLargestTime_le

/-- info: 'MathFin.snellLargestTime_stopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellLargestTime_stopping

/-- info: 'MathFin.snell_ae_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snell_ae_eq_snellEnvelope

/-- info: 'MathFin.sortinoRatio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sortinoRatio_scale_invariant

/-- info: 'MathFin.sortinoRatio_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sortinoRatio_translation

/-- info: 'MathFin.spearmanRho_fgmCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.spearmanRho_fgmCopula

/-- info: 'MathFin.spectralRiskMeasure_sum_esSpectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.spectralRiskMeasure_sum_esSpectrum

/-- info: 'MathFin.spectralRisk_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.spectralRisk_translation

/-- info: 'MathFin.sraffaOwnRate_eq_of_no_arbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sraffaOwnRate_eq_of_no_arbitrage

/-- info: 'MathFin.statePricePricing_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.statePricePricing_add

/-- info: 'MathFin.statePricePricing_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.statePricePricing_eq_riskNeutral

/-- info: 'MathFin.stateprice_call_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stateprice_call_butterfly_nonneg

/-- info: 'MathFin.stdDevPrinciple_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stdDevPrinciple_add_le

/-- info: 'MathFin.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFin.stdDevPrinciple_eq_valueAtRisk_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stdDevPrinciple_eq_valueAtRisk_of_hasLaw_gaussianReal

/-- info: 'MathFin.stdDevPrinciple_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stdDevPrinciple_not_monotone

/-- info: 'MathFin.stoppingValue_valuedIn_range_eq_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stoppingValue_valuedIn_range_eq_integral_snellEnvelope

/-- info: 'MathFin.storageForward_at_availability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.storageForward_at_availability

/-- info: 'MathFin.storageForward_from_no_arbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.storageForward_from_no_arbitrage

/-- info: 'MathFin.strictConvexOn_bsCallPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_bsCallPrice_K

/-- info: 'MathFin.strictConvexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_integral_call

/-- info: 'MathFin.strictConvexOn_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_jumpDiffusionCallPrice_strike

/-- info: 'MathFin.strictConvexOn_marketPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_marketPrice_S

/-- info: 'MathFin.strictlyElicits_expectileLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictlyElicits_expectileLoss

/-- info: 'MathFin.strictlyElicits_fisslerZiegelExpScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictlyElicits_fisslerZiegelExpScore

/-- info: 'MathFin.strictlyElicits_pinballLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictlyElicits_pinballLoss

/-- info: 'MathFin.stulz_call_max_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stulz_call_max_price

/-- info: 'MathFin.stulz_call_min_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stulz_call_min_price

/-- info: 'MathFin.sub_certaintyEquivalent_caraUtility_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sub_certaintyEquivalent_caraUtility_gaussianReal

/-- info: 'MathFin.sum_componentVaR_eq_valueAtRisk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_componentVaR_eq_valueAtRisk_sub

/-- info: 'MathFin.sum_deriv_keyRate_eq_deriv_bondPriceDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_deriv_keyRate_eq_deriv_bondPriceDisc

/-- info: 'MathFin.sum_jointMigration_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_jointMigration_left

/-- info: 'MathFin.sum_jointMigration_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_jointMigration_right

/-- info: 'MathFin.superhedgingPrice_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.superhedgingPrice_isLUB

/-- info: 'MathFin.supermartingale_snell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.supermartingale_snell

/-- info: 'MathFin.survival_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survival_at_zero

/-- info: 'MathFin.survival_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survival_pos

/-- info: 'MathFin.survival_probability_eq_Phi_distanceToDefault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survival_probability_eq_Phi_distanceToDefault

/-- info: 'MathFin.survival_strictAnti_of_pos_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survival_strictAnti_of_pos_hazard

/-- info: 'MathFin.survive_eq_exp_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survive_eq_exp_neg_integral

/-- info: 'MathFin.survive_eq_exp_neg_integral_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survive_eq_exp_neg_integral_force

/-- info: 'MathFin.swaption_payer_receiver_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.swaption_payer_receiver_parity

/-- info: 'MathFin.tailExpMomentIndex_expSpreadLaw_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tailExpMomentIndex_expSpreadLaw_eq_min

/-- info: 'MathFin.tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp

/-- info: 'MathFin.tailExpMomentIndex_expSpreadLaw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tailExpMomentIndex_expSpreadLaw_le

/-- info: 'MathFin.tailExpMomentIndex_expSpreadLaw_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tailExpMomentIndex_expSpreadLaw_le_ofReal

/-- info: 'MathFin.tendstoUniformly_empiricalCDF_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendstoUniformly_empiricalCDF_ae

/-- info: 'MathFin.tendsto_bgkDownOutCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_bgkDownOutCall

/-- info: 'MathFin.tendsto_bisectMid_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_bisectMid_valueAtRisk

/-- info: 'MathFin.tendsto_bsCallFormula_gbm_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_bsCallFormula_gbm_payoff

/-- info: 'MathFin.tendsto_bsCallFormula_sigma_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_bsCallFormula_sigma_atTop

/-- info: 'MathFin.tendsto_call_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_call_spread

/-- info: 'MathFin.tendsto_call_spread_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_call_spread_left

/-- info: 'MathFin.tendsto_claytonCopulaFun_diag_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_claytonCopulaFun_diag_div

/-- info: 'MathFin.tendsto_cleanPrice_coupon_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_cleanPrice_coupon_date

/-- info: 'MathFin.tendsto_crr_drift_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_crr_drift_quotient

/-- info: 'MathFin.tendsto_dirtyPrice_coupon_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_dirtyPrice_coupon_date

/-- info: 'MathFin.tendsto_expectedShortfall_div_valueAtRisk_expMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_expectedShortfall_div_valueAtRisk_expMeasure

/-- info: 'MathFin.tendsto_expectedShortfall_div_valueAtRisk_lomaxMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_expectedShortfall_div_valueAtRisk_lomaxMeasure

/-- info: 'MathFin.tendsto_integral_tranchePayoff_oneFactorLossFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_integral_tranchePayoff_oneFactorLossFraction

/-- info: 'MathFin.tendsto_integral_tranchePayoff_oneFactorLossFraction_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_integral_tranchePayoff_oneFactorLossFraction_recovery

/-- info: 'MathFin.tendsto_juValueRaw_zero_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_juValueRaw_zero_rate

/-- info: 'MathFin.tendsto_marketCallPrice_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_marketCallPrice_sigma_zero

/-- info: 'MathFin.tendsto_mpLowerEdge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_mpLowerEdge_one

/-- info: 'MathFin.tendsto_mpLowerEdge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_mpLowerEdge_zero

/-- info: 'MathFin.tendsto_mpUpperEdge_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_mpUpperEdge_atTop

/-- info: 'MathFin.tendsto_mpUpperEdge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_mpUpperEdge_zero

/-- info: 'MathFin.tendsto_oneFactorLossFraction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_oneFactorLossFraction_ae

/-- info: 'MathFin.tendsto_pow_iff_tendsto_nat_mul_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_pow_iff_tendsto_nat_mul_tail

/-- info: 'MathFin.tendsto_qdfpK12_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_qdfpK12_endpoint

/-- info: 'MathFin.tendsto_qdfpK12_endpoint_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_qdfpK12_endpoint_holder

/-- info: 'MathFin.tendsto_quantile_of_tendstoInDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_quantile_of_tendstoInDistribution

/-- info: 'MathFin.tendsto_quantile_of_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_quantile_of_tendsto_ae

/-- info: 'MathFin.tendsto_realizedVariance_gbm_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_realizedVariance_gbm_L2

/-- info: 'MathFin.tendsto_sabrFKOmega0_nu_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_sabrFKOmega0_nu_zero

/-- info: 'MathFin.tendsto_sabrFKY_beta_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_sabrFKY_beta_one

/-- info: 'MathFin.tendsto_sabrImpliedVol_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_sabrImpliedVol_atm

/-- info: 'MathFin.tendsto_stulzCallMax_zero_strike_betterOfTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_stulzCallMax_zero_strike_betterOfTwo

/-- info: 'MathFin.tendsto_valueAtRisk_oneFactorLossFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_valueAtRisk_oneFactorLossFraction

/-- info: 'MathFin.tendsto_value_lifeAnnuityFlows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_value_lifeAnnuityFlows

/-- info: 'MathFin.tendsto_value_termInsurance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_value_termInsurance

/-- info: 'MathFin.tendsto_vasicekBondFormula_zero_meanReversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_vasicekBondFormula_zero_meanReversion

/-- info: 'MathFin.tendsto_vasicekBondPrice_brownianBondPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_vasicekBondPrice_brownianBondPrice

/-- info: 'MathFin.tendsto_vasicekYield_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_vasicekYield_atTop

/-- info: 'MathFin.tendsto_vasicekYield_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_vasicekYield_nhdsGT_zero

/-- info: 'MathFin.termInsurance_add_pureEndowment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.termInsurance_add_pureEndowment_eq

/-- info: 'MathFin.thresholdMatrix_gaussianThresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.thresholdMatrix_gaussianThresholds

/-- info: 'MathFin.thresholdMatrix_mem_rowStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.thresholdMatrix_mem_rowStochastic

/-- info: 'MathFin.trackingErrorSq_ge_diff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trackingErrorSq_ge_diff_sq

/-- info: 'MathFin.trackingErrorSq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trackingErrorSq_self

/-- info: 'MathFin.tradedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tradedGains

/-- info: 'MathFin.treynorRatio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.treynorRatio_scale_invariant

/-- info: 'MathFin.triangleNoArb_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.triangleNoArb_iff

/-- info: 'MathFin.triangleNoArb_solve_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.triangleNoArb_solve_third

/-- info: 'MathFin.trim_eq_of_martingale_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_martingale_of_pricePath

/-- info: 'MathFin.trinomialProb_bsStep_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trinomialProb_bsStep_mean

/-- info: 'MathFin.trinomialProb_bsStep_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trinomialProb_bsStep_variance

/-- info: 'MathFin.trinomialProb_mem_Icc_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trinomialProb_mem_Icc_classical

/-- info: 'MathFin.trinomialProb_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trinomialProb_unique

/-- info: 'MathFin.trinomial_exp_moment_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trinomial_exp_moment_of_isPricingMeasure

/-- info: 'MathFin.twoFactorBondPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.twoFactorBondPrice_eq

/-- info: 'MathFin.upCapture_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.upCapture_smul

/-- info: 'MathFin.valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk

/-- info: 'MathFin.valueAtRisk_add_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_add_affine

/-- info: 'MathFin.valueAtRisk_add_const_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_add_const_of_hasGaussianLaw

/-- info: 'MathFin.valueAtRisk_add_gt_of_paretoHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_add_gt_of_paretoHalf

/-- info: 'MathFin.valueAtRisk_add_le_iff_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_add_le_iff_of_hasGaussianLaw

/-- info: 'MathFin.valueAtRisk_add_le_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_add_le_of_hasGaussianLaw

/-- info: 'MathFin.valueAtRisk_add_of_comonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_add_of_comonotone

/-- info: 'MathFin.valueAtRisk_const_mul_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_const_mul_of_hasGaussianLaw

/-- info: 'MathFin.valueAtRisk_exceptionCount_binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_exceptionCount_binomial

/-- info: 'MathFin.valueAtRisk_gbm_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_gbm_loss

/-- info: 'MathFin.valueAtRisk_le_expectedShortfall_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_le_expectedShortfall_of_hasLaw_studentT

/-- info: 'MathFin.valueAtRisk_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_of_hasGaussianLaw

/-- info: 'MathFin.valueAtRisk_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_of_hasLaw_gaussianReal

/-- info: 'MathFin.valueAtRisk_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_of_hasLaw_studentT

/-- info: 'MathFin.valueAtRisk_portfolio_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_portfolio_add_le

/-- info: 'MathFin.valueAtRisk_portfolio_gaussian_eq_portfolioVaRN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_portfolio_gaussian_eq_portfolioVaRN

/-- info: 'MathFin.valueAtRisk_portfolio_gaussian_uncorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_portfolio_gaussian_uncorrelated

/-- info: 'MathFin.valueAtRisk_sum_bernoulli_superadditive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_sum_bernoulli_superadditive_iff

/-- info: 'MathFin.valueAtRisk_sum_le_of_capCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_sum_le_of_capCall

/-- info: 'MathFin.valueAtRisk_sum_le_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueAtRisk_sum_le_of_dual

/-- info: 'MathFin.valueFunction_satisfies_approxHJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.valueFunction_satisfies_approxHJ

/-- info: 'MathFin.value_digitalCall_eq_bboB1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.value_digitalCall_eq_bboB1

/-- info: 'MathFin.value_zeroCouponBond_vasicek_girsanov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.value_zeroCouponBond_vasicek_girsanov

/-- info: 'MathFin.varianceSwap_log_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.varianceSwap_log_contribution

/-- info: 'MathFin.varianceSwap_log_eq_QV_limit_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.varianceSwap_log_eq_QV_limit_value

/-- info: 'MathFin.variance_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_compoundSum_of_poissonCount

/-- info: 'MathFin.variance_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_gaussianPair

/-- info: 'MathFin.variance_hedged_min_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_hedged_min_eq_beta

/-- info: 'MathFin.variance_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_id_jumpDiffusionIncrementLaw

/-- info: 'MathFin.variance_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_le_of_lagrangian_FOC

/-- info: 'MathFin.variance_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_sampleMean

/-- info: 'MathFin.variance_shock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_shock

/-- info: 'MathFin.variance_singleIndex_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_singleIndex_portfolio

/-- info: 'MathFin.variance_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_terminal

/-- info: 'MathFin.vasicekBondFormula_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekBondFormula_solves_pde

/-- info: 'MathFin.vasicekBondPrice_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekBondPrice_affine

/-- info: 'MathFin.vasicekBondPrice_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekBondPrice_condExp

/-- info: 'MathFin.vasicekBondPrice_girsanov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekBondPrice_girsanov

/-- info: 'MathFin.vasicekBondPrice_girsanov_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekBondPrice_girsanov_affine

/-- info: 'MathFin.vasicekDeterministic_at_halfLife' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekDeterministic_at_halfLife

/-- info: 'MathFin.vasicekDeterministic_solves_ODE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekDeterministic_solves_ODE

/-- info: 'MathFin.vasicekShortRate_hasLaw_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekShortRate_hasLaw_gaussian

/-- info: 'MathFin.vasicekShortRate_hasLaw_girsanov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekShortRate_hasLaw_girsanov

/-- info: 'MathFin.vasicekYield_eq_nssSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekYield_eq_nssSlope

/-- info: 'MathFin.vnm_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vnm_representation

/-- info: 'MathFin.volSwapFairStrike_lt_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.volSwapFairStrike_lt_sqrt

/-- info: 'MathFin.volSwapValue_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.volSwapValue_forwardMeasure

/-- info: 'MathFin.wangTransform_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.wangTransform_one

/-- info: 'MathFin.wangTransform_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.wangTransform_zero

/-- info: 'MathFin.weakForwardUniqueConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.weakForwardUniqueConst

/-- info: 'MathFin.willowBeta_eq_sqrt_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowBeta_eq_sqrt_div

/-- info: 'MathFin.willowBeta_eq_sqrt_div'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowBeta_eq_sqrt_div'

/-- info: 'MathFin.willowMarginal_crossMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowMarginal_crossMoment

/-- info: 'MathFin.willowMarginal_crossMoment_eq_willowBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowMarginal_crossMoment_eq_willowBeta

/-- info: 'MathFin.willowMarginal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowMarginal_eq

/-- info: 'MathFin.willowMarginal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowMarginal_mass

/-- info: 'MathFin.willowMarginal_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowMarginal_mean

/-- info: 'MathFin.willowMarginal_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowMarginal_secondMoment

/-- info: 'MathFin.willowScaled_crossMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowScaled_crossMoment

/-- info: 'MathFin.willowScaled_crossMoment_eq_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowScaled_crossMoment_eq_integral_mul

/-- info: 'MathFin.willowScaled_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowScaled_secondMoment

/-- info: 'MathFin.willowScaled_secondMoment_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowScaled_secondMoment_eq_integral_sq

/-- info: 'MathFin.worstCase_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.worstCase_isLUB

/-- info: 'MathFin.zcbFormula_at_maturity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.zcbFormula_at_maturity

/-- info: 'MathFin.zcbFormula_convexity_eq_time_to_maturity_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.zcbFormula_convexity_eq_time_to_maturity_sq

/-- info: 'MathFin.zcbFormula_duration_eq_time_to_maturity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.zcbFormula_duration_eq_time_to_maturity

/-- info: 'MathFin.zcbFormula_yield_eq_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.zcbFormula_yield_eq_rate

/-- info: 'MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le

/-- info: 'MeasureTheory.Submartingale.lintegral_iSup_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.lintegral_iSup_rpow_le

/-- info: 'MeasureTheory.maximal_ineq_Lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.maximal_ineq_Lp

/-- info: 'ProbabilityTheory.BoundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.BoundedReplication

/-- info: 'ProbabilityTheory.Covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Covered

/-- info: 'ProbabilityTheory.IsAdmissibleGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsAdmissibleGain

/-- info: 'ProbabilityTheory.IsBrownianReal.reflection_inter_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.reflection_inter_lt

/-- info: 'ProbabilityTheory.IsBrownianReal.reflection_principle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.reflection_principle

/-- info: 'ProbabilityTheory.IsBrownianReal.strong_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.strong_markov

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.condExp_call_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.condExp_call_eq_bsCallFormula

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.condExp_put_eq_bsPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.condExp_put_eq_bsPut

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.jumpDiffusionProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.jumpDiffusionProcess

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.logContract_realizedVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.logContract_realizedVariance

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.waldExponential_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.waldExponential_isMartingale

/-- info: 'ProbabilityTheory.IsPreBrownianReal.ae_not_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.ae_not_differentiableAt

/-- info: 'ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian_natFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian_natFiltration

/-- info: 'ProbabilityTheory.existsUnique_trim_localMartingaleLaw_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.existsUnique_trim_localMartingaleLaw_iff_boundedReplication

/-- info: 'ProbabilityTheory.exists_admissibleGain_of_maximal_valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.exists_admissibleGain_of_maximal_valuation

/-- info: 'ProbabilityTheory.exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk

/-- info: 'ProbabilityTheory.exitFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.exitFamily

/-- info: 'ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths

/-- info: 'ProbabilityTheory.studentTPDFReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentTPDFReal_eq

/-- info: 'ProbabilityTheory.studentT_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentT_one

/-- info: 'ProbabilityTheory.terminalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.terminalSpace

/-! ## Upstream constants cited by `library_wrapper` entries

A `library_wrapper` entry re-exports a Mathlib or BrownianMotion theorem, and it
counts as delivered. BrownianMotion at the current pin has `sorry`s of its own,
so these are pinned here rather than left to upstream. -/

/-- info: 'ConvexOn.map_condExp_le_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConvexOn.map_condExp_le_of_finiteDimensional

/-- info: 'Eq.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Eq.symm

/-- info: 'LT.lt.ne'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LT.lt.ne'

/-- info: 'MeasureTheory.Integrable.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Integrable.smul

/-- info: 'MeasureTheory.IsProbabilityMeasure.measure_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.IsProbabilityMeasure.measure_univ

/-- info: 'MeasureTheory.Martingale.stoppedProcess_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Martingale.stoppedProcess_indicator

/-- info: 'MeasureTheory.Measure.trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.trim

/-- info: 'MeasureTheory.MeasurePreserving.map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.MeasurePreserving.map_eq

/-- info: 'MeasureTheory.SigmaFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.SigmaFinite

/-- info: 'MeasureTheory.Submartingale.ae_tendsto_limitProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.ae_tendsto_limitProcess

/-- info: 'MeasureTheory.Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part

/-- info: 'MeasureTheory.Submartingale.stoppedValue_min_ae_le_condExp_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.stoppedValue_min_ae_le_condExp_nat

/-- info: 'MeasureTheory.condExp_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.condExp_add

/-- info: 'MeasureTheory.condExp_condExp_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.condExp_condExp_of_le

/-- info: 'MeasureTheory.condExp_indep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.condExp_indep_eq

/-- info: 'MeasureTheory.condExp_mul_of_stronglyMeasurable_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.condExp_mul_of_stronglyMeasurable_left

/-- info: 'MeasureTheory.condExp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.condExp_smul

/-- info: 'MeasureTheory.maximal_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.maximal_ineq

/-- info: 'MeasureTheory.measure_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.measure_empty

/-- info: 'Pi.add_apply' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Pi.add_apply

/-- info: 'ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance

/-- info: 'ProbabilityTheory.IsPreBrownianReal.isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.isMartingale

/-- info: 'ProbabilityTheory.IsPreBrownianReal.memHolder_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.memHolder_mk

/-- info: 'ProbabilityTheory.gaussianReal_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.gaussianReal_add_const

/-- info: 'ProbabilityTheory.gaussianReal_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.gaussianReal_const_mul

/-- info: 'ProbabilityTheory.maximal_ineq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.maximal_ineq_nonneg

/-- info: 'ProbabilityTheory.measurePreserving_eval_multivariateGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.measurePreserving_eval_multivariateGaussian

/-- info: 'Real.log_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.log_div

/-- info: 'inferInstance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms inferInstance

/-- info: 'min_eq_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms min_eq_left

end MathFin.AxiomAuditGen
