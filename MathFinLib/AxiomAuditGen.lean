/-
  GENERATED FILE — do not edit by hand.

  Regenerate:  python3 -m tools.verify.axiom_audit_gen --write
  Freshness:   tests/test_values.py::test_axiom_audit_gen_is_fresh
-/
module

public import MathFinLib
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

Every constant declared in MathFinLib/ that a benchmark snippet's proof cites is
#guard_msgs-pinned to its exact axiom set, so no benchmark-cited theorem can
pick up `sorryAx` (a `sorry`) or a non-standard axiom without breaking
`lake build`.

The curated, storied audit is MathFinLib/AxiomAudit.lean (headliners + dated
narrative); THIS file is its machine-written closure over the benchmark
corpus (2781 MathFinLib constants, 30 upstream). Citations
are resolved by declaration (tools/verify/mathfinlib_index.py), so a name cited
unqualified under `open`, by dot notation on a hypothesis, or declared
outside the MathFinLib namespace is pinned like any other. Statement-position
defs are exercised by elaboration + the verification ledger. The second
section pins the Mathlib and BrownianMotion constants that library_wrapper
entries cite (UPSTREAM_CITATIONS in the generator).

(Excluded from CI kernel replay like AxiomAudit: whole-library closure.)
-/

@[expose] public section

-- The `#guard_msgs` docstrings below are Lean's own output, matched as printed.
set_option linter.style.longLine false

namespace MathFinLib.AxiomAuditGen

/-- info: 'ConvexOn.ae_exists_hasFDerivAt_subgradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConvexOn.ae_exists_hasFDerivAt_subgradient

/-- info: 'MathFinLib.AdaptedQuadraticVariation.tendsto_qv_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedQuadraticVariation.tendsto_qv_adapted

/-- info: 'MathFinLib.AdaptedQuadraticVariation.tendsto_weighted_qv_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedQuadraticVariation.tendsto_weighted_qv_adapted

/-- info: 'MathFinLib.AdaptedRiemannStieltjes.coeFn_mulLI_integrandLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedRiemannStieltjes.coeFn_mulLI_integrandLp

/-- info: 'MathFinLib.AdaptedRiemannStieltjes.itoIntegralAgainst_integrandLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedRiemannStieltjes.itoIntegralAgainst_integrandLp

/-- info: 'MathFinLib.AdaptedRiemannStieltjes.itoIntegralAgainst_stepσ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedRiemannStieltjes.itoIntegralAgainst_stepσ

/-- info: 'MathFinLib.AdaptedRiemannStieltjes.tendsto_integral_sq_riemannStieltjes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedRiemannStieltjes.tendsto_integral_sq_riemannStieltjes_sub

/-- info: 'MathFinLib.AdaptedRiemannStieltjes.tendsto_itoIntegralAgainst_stepσ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AdaptedRiemannStieltjes.tendsto_itoIntegralAgainst_stepσ

/-- info: 'MathFinLib.AsianAverageStrike.avgStrikeWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.avgStrikeWeight

/-- info: 'MathFinLib.AsianAverageStrike.condBoundCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.condBoundCall

/-- info: 'MathFinLib.AsianAverageStrike.condBoundCall_le_integral_max_of_gaussianPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.condBoundCall_le_integral_max_of_gaussianPairs

/-- info: 'MathFinLib.AsianAverageStrike.condRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.condRate

/-- info: 'MathFinLib.AsianAverageStrike.condShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.condShift

/-- info: 'MathFinLib.AsianAverageStrike.expSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.expSum

/-- info: 'MathFinLib.AsianAverageStrike.expSum_pos_iff_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.expSum_pos_iff_of_root

/-- info: 'MathFinLib.AsianAverageStrike.integral_max_expSum_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.AsianAverageStrike.integral_max_expSum_hasLaw

/-- info: 'MathFinLib.Bachelier.integral_correlatedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.integral_correlatedProduct

/-- info: 'MathFinLib.Bachelier.isPricingMeasure_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.isPricingMeasure_market

/-- info: 'MathFinLib.Bachelier.martingale_correlatedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.martingale_correlatedProduct

/-- info: 'MathFinLib.Bachelier.not_exists_isLocalMartingale_correlatedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.not_exists_isLocalMartingale_correlatedProduct

/-- info: 'MathFinLib.Bachelier.price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.price_europeanCall

/-- info: 'MathFinLib.Bachelier.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFinLib.Bachelier.price_straddle_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.price_straddle_atm

/-- info: 'MathFinLib.Bachelier.superReplicationPrice_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.superReplicationPrice_europeanCall

/-- info: 'MathFinLib.BivariateGaussianHyp.conditional_expectation_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BivariateGaussianHyp.conditional_expectation_formula

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Geometry.physical_strict_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Geometry.physical_strict_recovery

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Hyper.canonicalMarketPrice_dividendPutSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Hyper.canonicalMarketPrice_dividendPutSolution

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Hyper.realBoundaryGaps_not_completelyMonotoneFrom_lowRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Hyper.realBoundaryGaps_not_completelyMonotoneFrom_lowRate

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_attained

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_contDiffAt

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_hasDerivAt_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_hasDerivAt_boundary

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_ode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_ode

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianRightAugAmericanPut_eq_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianRightAugAmericanPut_eq_raw

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut_market

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation_dividend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation_dividend

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_pos_iff

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualFiltration

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualTotalReturnMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualTotalReturnMarket

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_le_americanPutValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_le_americanPutValue

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_le_brownianUsualAmericanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_le_brownianUsualAmericanPut

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_lt_americanPutValue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_lt_americanPutValue_iff

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.deriv_deriv_brownianUsualExerciseBoundary_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.deriv_deriv_brownianUsualExerciseBoundary_pos

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.dividendPutExercisePayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.dividendPutExercisePayoff

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.expectedReward_eq_initial_iff_stopped_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.expectedReward_eq_initial_iff_stopped_martingale

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.local_price_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.local_price_ito

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.payoff_lt_brownianPerpetualPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.payoff_lt_brownianPerpetualPut

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.putRewardTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.putRewardTop

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry

/-- info: 'MathFinLib.Bootstrapping.boot_reprices_swapChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bootstrapping.boot_reprices_swapChain

/-- info: 'MathFinLib.Bootstrapping.payerSwapValue_lastCoupon_eq_zero_iff_couponBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bootstrapping.payerSwapValue_lastCoupon_eq_zero_iff_couponBond

/-- info: 'MathFinLib.Bootstrapping.swapBootstrap_recovers_couponBondFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bootstrapping.swapBootstrap_recovers_couponBondFactor

/-- info: 'MathFinLib.BracketCompensator.condExp_sq_sub_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BracketCompensator.condExp_sq_sub_bracket

/-- info: 'MathFinLib.Btheta_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isBrownianOn

/-- info: 'MathFinLib.Btheta_isBrownianOn_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isBrownianOn_adapted

/-- info: 'MathFinLib.Btheta_isBrownianOn_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isBrownianOn_predictable_of_bdd

/-- info: 'MathFinLib.Btheta_isBrownianReal_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isBrownianReal_predictable_of_bdd

/-- info: 'MathFinLib.Btheta_isFilteredPreBrownian_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isFilteredPreBrownian_predictable_of_bdd

/-- info: 'MathFinLib.Btheta_map_eq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_map_eq_gaussianReal

/-- info: 'MathFinLib.Btheta_simple_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_simple_isBrownianOn

/-- info: 'MathFinLib.CEV.IsAbsorbedCEV.equation_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.IsAbsorbedCEV.equation_all

/-- info: 'MathFinLib.CEV.exists_space_isAbsorbedCEV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.exists_space_isAbsorbedCEV

/-- info: 'MathFinLib.CEV.isAbsorbedSABR_zero_iff_isAbsorbedCEV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.isAbsorbedSABR_zero_iff_isAbsorbedCEV

/-- info: 'MathFinLib.CEV.isPricingMeasure_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.isPricingMeasure_market

/-- info: 'MathFinLib.CEV.price_europeanCall_of_rate_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.price_europeanCall_of_rate_ne_zero

/-- info: 'MathFinLib.CIRSquaredOU.cirVariance_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CIRSquaredOU.cirVariance_mean

/-- info: 'MathFinLib.CMS.cmsCurveRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CMS.cmsCurveRate

/-- info: 'MathFinLib.CMS.cmsCurveRate_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CMS.cmsCurveRate_convexOn

/-- info: 'MathFinLib.CMS.cmsCurveRate_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CMS.cmsCurveRate_spanning

/-- info: 'MathFinLib.CMS.parSwapRate_update_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CMS.parSwapRate_update_eq

/-- info: 'MathFinLib.CVA.collateralizedExposure_brownian_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.collateralizedExposure_brownian_gaussian

/-- info: 'MathFinLib.CVA.cva_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.cva_gaussian

/-- info: 'MathFinLib.CVA.dva_eq_integral_expectedNegativeExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.dva_eq_integral_expectedNegativeExposure

/-- info: 'MathFinLib.CVA.expectedExposure_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.expectedExposure_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.CVA.expectedNegativeExposure_eq_sub_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.expectedNegativeExposure_eq_sub_integral

/-- info: 'MathFinLib.CVA.expectedNegativeExposure_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.expectedNegativeExposure_gaussian

/-- info: 'MathFinLib.CVA.integral_posPart_finsetSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.integral_posPart_finsetSum_le

/-- info: 'MathFinLib.CVA.potentialFutureExposure_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.potentialFutureExposure_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_cdsParSpread_add_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_cdsParSpread_add_covariance

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_grid

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_grid_add_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_grid_add_covariance

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_prod_eq_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_prod_eq_density

/-- info: 'MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk

/-- info: 'MathFinLib.CalibrationProblem.payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CalibrationProblem.payoff

/-- info: 'MathFinLib.CalibrationProblem.semistaticGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CalibrationProblem.semistaticGains

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.eq_zero_iff

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.forward_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.forward_anti

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.forward_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.forward_lt

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.forward_lt_forward_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.forward_lt_forward_zero

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.mem_Icc

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.spot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.spot_eq

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.yield_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.yield_eq

/-- info: 'MathFinLib.CompetitiveStorage.existsUnique_isEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.existsUnique_isEquilibrium

/-- info: 'MathFinLib.CompetitiveStorage.value_forward_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.value_forward_eq_zero_iff

/-- info: 'MathFinLib.CompletelyMixable.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompletelyMixable.mul

/-- info: 'MathFinLib.ConditionalLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws

/-- info: 'MathFinLib.ConditionalLaws.IsReward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.IsReward

/-- info: 'MathFinLib.ConditionalLaws.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.envelope

/-- info: 'MathFinLib.ConditionalLaws.isCadlag_rightValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.isCadlag_rightValue

/-- info: 'MathFinLib.ConditionalLaws.isSnellEnvelope_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.isSnellEnvelope_envelope

/-- info: 'MathFinLib.ConditionalLaws.isStrongSupermartingale_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.isStrongSupermartingale_envelope

/-- info: 'MathFinLib.ConditionalLaws.rightValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.rightValue

/-- info: 'MathFinLib.ContinuousMarket.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.Admissible

/-- info: 'MathFinLib.ContinuousMarket.IsSelfFinancing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.IsSelfFinancing

/-- info: 'MathFinLib.ContinuousMarket.SimpleStrategy.isSelfFinancingPortfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.SimpleStrategy.isSelfFinancingPortfolio

/-- info: 'MathFinLib.ContinuousMarket.SimpleStrategy.terminalValue_eq_martingaleTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.SimpleStrategy.terminalValue_eq_martingaleTransform

/-- info: 'MathFinLib.ContinuousMarket.isEMM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isEMM_noArbitrageSimple

/-- info: 'MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_bank_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_bank_iff

/-- info: 'MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_div_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_div_iff

/-- info: 'MathFinLib.ContinuousMarket.martingale_comp_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.martingale_comp_monotone

/-- info: 'MathFinLib.ContinuousMarket.portfolioValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.portfolioValue

/-- info: 'MathFinLib.ContinuousMarket.sampledFiltration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.sampledFiltration

/-- info: 'MathFinLib.Contracts.Binomial.americanPrice_isLeast_exerciseSuperhedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.americanPrice_isLeast_exerciseSuperhedge

/-- info: 'MathFinLib.Contracts.Binomial.americanPrice_market_europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.americanPrice_market_europeanPutPayoff

/-- info: 'MathFinLib.Contracts.Binomial.assets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.assets

/-- info: 'MathFinLib.Contracts.Binomial.discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.discount

/-- info: 'MathFinLib.Contracts.Binomial.exists_hedge_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.exists_hedge_eq_value

/-- info: 'MathFinLib.Contracts.Binomial.exists_isPricingMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.exists_isPricingMeasure_iff

/-- info: 'MathFinLib.Contracts.Binomial.isPricingMeasure_coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.isPricingMeasure_coinFlipMeasure

/-- info: 'MathFinLib.Contracts.Binomial.pathPV_eq_value_add_gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.pathPV_eq_value_add_gains

/-- info: 'MathFinLib.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation

/-- info: 'MathFinLib.Contracts.Binomial.price_market_pay_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.price_market_pay_eq_binomialPrice

/-- info: 'MathFinLib.Contracts.Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.Binomial.price_upAndIn_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.price_upAndIn_market

/-- info: 'MathFinLib.Contracts.Binomial.tendsto_crr_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.tendsto_crr_price_europeanCall

/-- info: 'MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch

/-- info: 'MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch_blackScholes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch_blackScholes

/-- info: 'MathFinLib.Contracts.Binomial.valueAtRisk_hedged_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.valueAtRisk_hedged_eq_zero

/-- info: 'MathFinLib.Contracts.Binomial.value_cappedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.value_cappedCall

/-- info: 'MathFinLib.Contracts.Binomial.value_pay_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.value_pay_eq_binomialPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.americanPrice_eq_price_europeanPut_add_premium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.americanPrice_eq_price_europeanPut_add_premium

/-- info: 'MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.averageStrike_price_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.averageStrike_price_bounds

/-- info: 'MathFinLib.Contracts.BlackScholes.averageStrike_price_one_fixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.averageStrike_price_one_fixing

/-- info: 'MathFinLib.Contracts.BlackScholes.blackApproximation_eq_expiry_of_dividend_le_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.blackApproximation_eq_expiry_of_dividend_le_threshold

/-- info: 'MathFinLib.Contracts.BlackScholes.blackApproximation_le_americanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.blackApproximation_le_americanPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.boundedReplication_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.boundedReplication_of_measurable

/-- info: 'MathFinLib.Contracts.BlackScholes.brownianUsualMarket_price_europeanCall_sub_eq_integral_localTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.brownianUsualMarket_price_europeanCall_sub_eq_integral_localTime

/-- info: 'MathFinLib.Contracts.BlackScholes.callGridLoss_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.callGridLoss_secondMoment

/-- info: 'MathFinLib.Contracts.BlackScholes.compoundOption_payoff_ae_eq_priceAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.compoundOption_payoff_ae_eq_priceAt

/-- info: 'MathFinLib.Contracts.BlackScholes.constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.constGirsanovMeasure_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.constGirsanovMeasure_isProbabilityMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.continuous_girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.continuous_girsanovDriver

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_admissible

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_deltaHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_deltaHedge

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_hedge_in_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_hedge_in_stock

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_hedge_in_stock_eq_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_hedge_in_stock_eq_delta

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing_stockNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing_stockNumeraire

/-- info: 'MathFinLib.Contracts.BlackScholes.eventually_abs_callCellRemainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.eventually_abs_callCellRemainder_le

/-- info: 'MathFinLib.Contracts.BlackScholes.existsUnique_criticalPrice_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.existsUnique_criticalPrice_put

/-- info: 'MathFinLib.Contracts.BlackScholes.exists_admissibleGain_callStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.exists_admissibleGain_callStrip

/-- info: 'MathFinLib.Contracts.BlackScholes.exists_admissibleGain_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.exists_admissibleGain_europeanCall

/-- info: 'MathFinLib.Contracts.BlackScholes.exists_hasDerivAt_europeanCall_europeanPut_of_tangentFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.exists_hasDerivAt_europeanCall_europeanPut_of_tangentFlow

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_eq_bsCallFormula

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_le_expectedExercise_expiry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_le_expectedExercise_expiry

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedExercise_expiry_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedExercise_expiry_eq_bsCallFormula

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedShortfall_callGridLoss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedShortfall_callGridLoss_le

/-- info: 'MathFinLib.Contracts.BlackScholes.geomAsian_le_arithAsian_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.geomAsian_le_arithAsian_price

/-- info: 'MathFinLib.Contracts.BlackScholes.girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.girsanovDriver

/-- info: 'MathFinLib.Contracts.BlackScholes.hasItoDifferential_discounted_pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.hasItoDifferential_discounted_pathAssets

/-- info: 'MathFinLib.Contracts.BlackScholes.isPreBrownianReal_girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.isPreBrownianReal_girsanovDriver

/-- info: 'MathFinLib.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.isPricingMeasure_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.isPricingMeasure_riskNeutral

/-- info: 'MathFinLib.Contracts.BlackScholes.knockOutValue_eq_heynenKatA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.knockOutValue_eq_heynenKatA

/-- info: 'MathFinLib.Contracts.BlackScholes.longStock_isSelfFinancing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.longStock_isSelfFinancing

/-- info: 'MathFinLib.Contracts.BlackScholes.market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.market

/-- info: 'MathFinLib.Contracts.BlackScholes.measurable_girsanovDriver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.measurable_girsanovDriver

/-- info: 'MathFinLib.Contracts.BlackScholes.measure_exists_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.measure_exists_drift_le

/-- info: 'MathFinLib.Contracts.BlackScholes.monteCarlo_european_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.monteCarlo_european_price

/-- info: 'MathFinLib.Contracts.BlackScholes.noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.noFreeLunchVanishingRisk

/-- info: 'MathFinLib.Contracts.BlackScholes.not_isCompleteMarket_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.not_isCompleteMarket_onGrid

/-- info: 'MathFinLib.Contracts.BlackScholes.pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.pathAssets

/-- info: 'MathFinLib.Contracts.BlackScholes.pathAssets_strong_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.pathAssets_strong_solution

/-- info: 'MathFinLib.Contracts.BlackScholes.portfolioValue_hedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.portfolioValue_hedge

/-- info: 'MathFinLib.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_callOnCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_callOnCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_compoundOption_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_compoundOption_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_compoundOption_sub_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_compoundOption_sub_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_le_americanPutValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_le_americanPutValue

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_partialBarrierCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_partialBarrierCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_gapCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_gapCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_gapOption_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_gapOption_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_gapPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_gapPut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.stockVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.stockVol

/-- info: 'MathFinLib.Contracts.BlackScholes.tendsto_americanPrice_market_brownianPerpetualPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.tendsto_americanPrice_market_brownianPerpetualPut

/-- info: 'MathFinLib.Contracts.BlackScholes.tendsto_expectedShortfall_callGridLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.tendsto_expectedShortfall_callGridLoss

/-- info: 'MathFinLib.Contracts.BlackScholes.value_callOnMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_callOnMax

/-- info: 'MathFinLib.Contracts.BlackScholes.value_callOnMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_callOnMin

/-- info: 'MathFinLib.Contracts.BlackScholes.value_cappedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_cappedCall

/-- info: 'MathFinLib.Contracts.BlackScholes.value_chooser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_chooser

/-- info: 'MathFinLib.Contracts.BlackScholes.value_chooser_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_chooser_physical

/-- info: 'MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_dividends_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_dividends_eq_image

/-- info: 'MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_eq_image

/-- info: 'MathFinLib.Contracts.BlackScholes.value_digitalCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_digitalCall

/-- info: 'MathFinLib.Contracts.BlackScholes.value_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_europeanCall

/-- info: 'MathFinLib.Contracts.BlackScholes.value_europeanCall_pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_europeanCall_pathAssets

/-- info: 'MathFinLib.Contracts.BlackScholes.value_europeanCall_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_europeanCall_physical

/-- info: 'MathFinLib.Contracts.BlackScholes.value_europeanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_europeanPut

/-- info: 'MathFinLib.Contracts.BlackScholes.value_exchangeOption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_exchangeOption

/-- info: 'MathFinLib.Contracts.BlackScholes.value_geomAsianCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_geomAsianCall

/-- info: 'MathFinLib.Contracts.BlackScholes.value_geomAsianCall_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_geomAsianCall_physical

/-- info: 'MathFinLib.Contracts.BlackScholes.value_knockIn_add_knockOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_knockIn_add_knockOut

/-- info: 'MathFinLib.Contracts.BlackScholes.value_onAsset_knockOut_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_onAsset_knockOut_eq_image

/-- info: 'MathFinLib.Contracts.BlackScholes.value_partialBarrierCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_partialBarrierCall

/-- info: 'MathFinLib.Contracts.BlackScholes.value_physical_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_physical_eq_riskNeutral

/-- info: 'MathFinLib.Contracts.BlackScholes.value_powerCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_powerCall

/-- info: 'MathFinLib.Contracts.Contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract

/-- info: 'MathFinLib.Contracts.Contract.exists_unique_hedge_in_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.exists_unique_hedge_in_price

/-- info: 'MathFinLib.Contracts.Contract.integrable_pathPV_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.integrable_pathPV_of_bounded

/-- info: 'MathFinLib.Contracts.Contract.pathPV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.pathPV

/-- info: 'MathFinLib.Contracts.Contract.pathPV_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.pathPV_both

/-- info: 'MathFinLib.Contracts.Contract.value_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.value_both

/-- info: 'MathFinLib.Contracts.Contract.value_deliverAsset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.value_deliverAsset

/-- info: 'MathFinLib.Contracts.Contract.value_eq_of_pathPV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.value_eq_of_pathPV_eq

/-- info: 'MathFinLib.Contracts.DiscreteMarket.exists_isPricingMeasure_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.DiscreteMarket.exists_isPricingMeasure_parity

/-- info: 'MathFinLib.Contracts.DiscreteMarket.noArbitrage_iff_exists_isPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.DiscreteMarket.noArbitrage_iff_exists_isPricingMeasure_of_finite

/-- info: 'MathFinLib.Contracts.HasBondPrice.discYield_forward_le_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasBondPrice.discYield_forward_le_integral

/-- info: 'MathFinLib.Contracts.HasBondPrice.discYield_forward_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasBondPrice.discYield_forward_le_value

/-- info: 'MathFinLib.Contracts.HasCashflows.pathPV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasCashflows.pathPV

/-- info: 'MathFinLib.Contracts.LiborMarketData.exists_liborMarketModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.LiborMarketData.exists_liborMarketModel

/-- info: 'MathFinLib.Contracts.LiborMarketData.libor_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.LiborMarketData.libor_consistency

/-- info: 'MathFinLib.Contracts.Merton.calibration_existsUnique_market_equityVolatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_existsUnique_market_equityVolatility

/-- info: 'MathFinLib.Contracts.Merton.creditSpread_defaultableZCB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.creditSpread_defaultableZCB

/-- info: 'MathFinLib.Contracts.Merton.equityVolatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.equityVolatility

/-- info: 'MathFinLib.Contracts.Merton.equity_initial_eq_market_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.equity_initial_eq_market_price

/-- info: 'MathFinLib.Contracts.Merton.hasItoDifferential_equity_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.hasItoDifferential_equity_physical

/-- info: 'MathFinLib.Contracts.Merton.merton_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.merton_market

/-- info: 'MathFinLib.Contracts.Payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Payoff

/-- info: 'MathFinLib.Contracts.Payoff.IsPiecewiseLinear.pathPV_staticHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Payoff.IsPiecewiseLinear.pathPV_staticHedge

/-- info: 'MathFinLib.Contracts.Payoff.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Payoff.call

/-- info: 'MathFinLib.Contracts.Payoff.measurable_eval_of_obsList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Payoff.measurable_eval_of_obsList_le

/-- info: 'MathFinLib.Contracts.Payoff.put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Payoff.put

/-- info: 'MathFinLib.Contracts.SwapModel.cmsCurveRate_integral_le_forwardSwapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.cmsCurveRate_integral_le_forwardSwapRate

/-- info: 'MathFinLib.Contracts.SwapModel.cms_adjustment_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.cms_adjustment_linear

/-- info: 'MathFinLib.Contracts.SwapModel.integral_swapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.integral_swapRate

/-- info: 'MathFinLib.Contracts.SwapModel.le_value_cashSettledPayerSwaption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.le_value_cashSettledPayerSwaption

/-- info: 'MathFinLib.Contracts.SwapModel.value_cashSettledPayerSwaption_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.value_cashSettledPayerSwaption_le

/-- info: 'MathFinLib.Contracts.SwapModel.value_cmsSwaplet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.value_cmsSwaplet_eq

/-- info: 'MathFinLib.Contracts.SwapModel.zeroCurve_mul_forwardSwapRate_le_value_cmsSwaplet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.zeroCurve_mul_forwardSwapRate_le_value_cmsSwaplet

/-- info: 'MathFinLib.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.averageStrikeCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.averageStrikeCall

/-- info: 'MathFinLib.Contracts.bermudanSwaption_eq_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bermudanSwaption_eq_integral_snellEnvelope

/-- info: 'MathFinLib.Contracts.bermudanValue_eq_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bermudanValue_eq_integral_snellEnvelope

/-- info: 'MathFinLib.Contracts.bondPrice_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bondPrice_gsr

/-- info: 'MathFinLib.Contracts.bondPrice_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bondPrice_hullWhite

/-- info: 'MathFinLib.Contracts.bondPrice_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bondPrice_vasicek

/-- info: 'MathFinLib.Contracts.callableBond_eq_neg_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.callableBond_eq_neg_integral_snellEnvelope

/-- info: 'MathFinLib.Contracts.callableBond_le_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.callableBond_le_straight

/-- info: 'MathFinLib.Contracts.cappedCall_payoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.cappedCall_payoff_eq

/-- info: 'MathFinLib.Contracts.cashflows_autocallUnit_of_firstAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.cashflows_autocallUnit_of_firstAbove

/-- info: 'MathFinLib.Contracts.discount_eq_of_two_strikes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.discount_eq_of_two_strikes

/-- info: 'MathFinLib.Contracts.europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.europeanCall

/-- info: 'MathFinLib.Contracts.europeanCallPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.europeanCallPayoff

/-- info: 'MathFinLib.Contracts.europeanPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.europeanPut

/-- info: 'MathFinLib.Contracts.europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.europeanPutPayoff

/-- info: 'MathFinLib.Contracts.exerciseSide' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.exerciseSide

/-- info: 'MathFinLib.Contracts.existsUnique_swaption_root_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.existsUnique_swaption_root_hullWhite

/-- info: 'MathFinLib.Contracts.exists_rule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.exists_rule_eq

/-- info: 'MathFinLib.Contracts.exists_rule_eq_callableBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.exists_rule_eq_callableBond

/-- info: 'MathFinLib.Contracts.expectedShortfall_loss_both_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.expectedShortfall_loss_both_le

/-- info: 'MathFinLib.Contracts.integrable_integral_discounted_of_yield_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.integrable_integral_discounted_of_yield_martingale

/-- info: 'MathFinLib.Contracts.map_eq_of_trancheLeg_values_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.map_eq_of_trancheLeg_values_eq

/-- info: 'MathFinLib.Contracts.martingale_forwardLibor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.martingale_forwardLibor

/-- info: 'MathFinLib.Contracts.mk_cap_sub_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.mk_cap_sub_floor

/-- info: 'MathFinLib.Contracts.pathPV_fixedFlows_yieldDiscount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.pathPV_fixedFlows_yieldDiscount

/-- info: 'MathFinLib.Contracts.pathPV_fixedFlows_zcbPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.pathPV_fixedFlows_zcbPrice

/-- info: 'MathFinLib.Contracts.payFlows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.payFlows

/-- info: 'MathFinLib.Contracts.scenarioAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.scenarioAt

/-- info: 'MathFinLib.Contracts.shortRateDiscount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.shortRateDiscount

/-- info: 'MathFinLib.Contracts.tendsto_americanPrice_crrMarket_europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_americanPrice_crrMarket_europeanPutPayoff

/-- info: 'MathFinLib.Contracts.tendsto_americanPrice_sub_price_crrMarket_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_americanPrice_sub_price_crrMarket_put

/-- info: 'MathFinLib.Contracts.tendsto_binomial_value_digitalCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_binomial_value_digitalCall

/-- info: 'MathFinLib.Contracts.tendsto_binomial_value_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_binomial_value_europeanCall

/-- info: 'MathFinLib.Contracts.tendsto_cdsLossesGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_cdsLossesGrid

/-- info: 'MathFinLib.Contracts.tendsto_value_cdsBuyer_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_value_cdsBuyer_coxDefaultTime

/-- info: 'MathFinLib.Contracts.tendsto_value_cdsProtectionLeg_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_value_cdsProtectionLeg_coxDefaultTime

/-- info: 'MathFinLib.Contracts.twoFactorBondPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.twoFactorBondPrice_eq_formula

/-- info: 'MathFinLib.Contracts.valueAtRisk_loss_europeanCall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.valueAtRisk_loss_europeanCall_le

/-- info: 'MathFinLib.Contracts.value_autocallUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_autocallUnit

/-- info: 'MathFinLib.Contracts.value_bondPut_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_bondPut_gsr

/-- info: 'MathFinLib.Contracts.value_bondPut_gsr_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_bondPut_gsr_self

/-- info: 'MathFinLib.Contracts.value_bondPut_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_bondPut_hullWhite

/-- info: 'MathFinLib.Contracts.value_bondPut_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_bondPut_vasicek

/-- info: 'MathFinLib.Contracts.value_boxSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_boxSpread

/-- info: 'MathFinLib.Contracts.value_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cap

/-- info: 'MathFinLib.Contracts.value_cap_eq_bondPuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cap_eq_bondPuts

/-- info: 'MathFinLib.Contracts.value_cap_sub_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cap_sub_floor

/-- info: 'MathFinLib.Contracts.value_caplet_black76_forwardRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_black76_forwardRate

/-- info: 'MathFinLib.Contracts.value_caplet_eq_bondPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_eq_bondPut

/-- info: 'MathFinLib.Contracts.value_caplet_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_gsr

/-- info: 'MathFinLib.Contracts.value_caplet_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_hullWhite

/-- info: 'MathFinLib.Contracts.value_caplet_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_vasicek

/-- info: 'MathFinLib.Contracts.value_cdsAccrualLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsAccrualLeg

/-- info: 'MathFinLib.Contracts.value_cdsBuyerAccrual_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyerAccrual_mark

/-- info: 'MathFinLib.Contracts.value_cdsBuyerAccrual_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyerAccrual_sub

/-- info: 'MathFinLib.Contracts.value_cdsBuyer_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyer_coxDefaultTime

/-- info: 'MathFinLib.Contracts.value_cdsPremiumLegAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsPremiumLegAccrual

/-- info: 'MathFinLib.Contracts.value_cdsProtectionAtDefault_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsProtectionAtDefault_coxDefaultTime

/-- info: 'MathFinLib.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual

/-- info: 'MathFinLib.Contracts.value_cmsCaplet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cmsCaplet

/-- info: 'MathFinLib.Contracts.value_continuousCds_legs_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_continuousCds_legs_eq_iff

/-- info: 'MathFinLib.Contracts.value_continuousCds_legs_eq_iff_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_continuousCds_legs_eq_iff_const

/-- info: 'MathFinLib.Contracts.value_europeanCall_eq_assetOrNothing_sub_digital' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanCall_eq_assetOrNothing_sub_digital

/-- info: 'MathFinLib.Contracts.value_europeanCall_ge_of_yield_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanCall_ge_of_yield_martingale

/-- info: 'MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale

/-- info: 'MathFinLib.Contracts.value_europeanPut_ge_of_yield_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanPut_ge_of_yield_martingale

/-- info: 'MathFinLib.Contracts.value_fixedFlows_eq_zeroCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_eq_zeroCurve

/-- info: 'MathFinLib.Contracts.value_fixedFlows_gsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_gsr

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hjm_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hjm_flat

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hjm_of_boundedVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hjm_of_boundedVol

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hjm_of_detVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hjm_of_detVol

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hjm_of_driftCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hjm_of_driftCondition

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hjm_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hjm_of_martingale

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hoLee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hoLee

/-- info: 'MathFinLib.Contracts.value_fixedFlows_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_hullWhite

/-- info: 'MathFinLib.Contracts.value_fixedFlows_twoFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_twoFactor

/-- info: 'MathFinLib.Contracts.value_fixedFlows_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_vasicek

/-- info: 'MathFinLib.Contracts.value_floorlet_black76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_floorlet_black76

/-- info: 'MathFinLib.Contracts.value_forward_eq_zero_iff_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_forward_eq_zero_iff_of_integral

/-- info: 'MathFinLib.Contracts.value_forward_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_forward_of_martingale

/-- info: 'MathFinLib.Contracts.value_le_bermudanValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_le_bermudanValue

/-- info: 'MathFinLib.Contracts.value_payerSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwap

/-- info: 'MathFinLib.Contracts.value_payerSwap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwap_eq_zero_iff

/-- info: 'MathFinLib.Contracts.value_payerSwap_one_eq_fraValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwap_one_eq_fraValue

/-- info: 'MathFinLib.Contracts.value_payerSwaption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption

/-- info: 'MathFinLib.Contracts.value_payerSwaption_black_forwardSwapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_black_forwardSwapRate

/-- info: 'MathFinLib.Contracts.value_payerSwaption_eq_sum_bondPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_eq_sum_bondPut

/-- info: 'MathFinLib.Contracts.value_payerSwaption_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_hullWhite

/-- info: 'MathFinLib.Contracts.value_payerSwaption_le_bermudanSwaption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_le_bermudanSwaption

/-- info: 'MathFinLib.Contracts.value_scale_cdsProtectionAtDefault_sub_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_scale_cdsProtectionAtDefault_sub_pay

/-- info: 'MathFinLib.Contracts.value_trancheLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_trancheLeg

/-- info: 'MathFinLib.Contracts.value_trancheLeg_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_trancheLeg_oneFactorPD

/-- info: 'MathFinLib.Contracts.value_treasuryRecoveryBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_treasuryRecoveryBond

/-- info: 'MathFinLib.Contracts.value_upAndIn_add_upAndOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_upAndIn_add_upAndOut

/-- info: 'MathFinLib.Contracts.value_zeroCouponBond_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_zeroCouponBond_vasicek

/-- info: 'MathFinLib.Contracts.zeroCouponBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.zeroCouponBond

/-- info: 'MathFinLib.Cox.IsHazardProcess.condExp_lt_defaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsHazardProcess.condExp_lt_defaultTime

/-- info: 'MathFinLib.Cox.IsIntensity.isHazardProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsIntensity.isHazardProcess

/-- info: 'MathFinLib.Cox.IsIntensity.value_defaultable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsIntensity.value_defaultable

/-- info: 'MathFinLib.Cox.cir_survival_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cir_survival_prod

/-- info: 'MathFinLib.Cox.cox_mixedSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_mixedSurvival_ge_meanIntensitySurvival

/-- info: 'MathFinLib.Cox.cox_mixingSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_mixingSurvival_ge_meanIntensitySurvival

/-- info: 'MathFinLib.Cox.cox_mixingSurvival_gt_or_intensityConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_mixingSurvival_gt_or_intensityConst

/-- info: 'MathFinLib.CubicSpline.exists_unique_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CubicSpline.exists_unique_moments

/-- info: 'MathFinLib.CubicSpline.exists_unique_natural_spline_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CubicSpline.exists_unique_natural_spline_moments

/-- info: 'MathFinLib.DCF.BinomialCashFlows.proportional_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.BinomialCashFlows.proportional_value

/-- info: 'MathFinLib.DCF.BoundedRatio.transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.BoundedRatio.transversality

/-- info: 'MathFinLib.DCF.ConstantCostCounterexample.globally_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.ConstantCostCounterexample.globally_equivalent

/-- info: 'MathFinLib.DCF.ConstantCostCounterexample.pricing_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.ConstantCostCounterexample.pricing_step

/-- info: 'MathFinLib.DCF.ConstantCostCounterexample.riskNeutral_transversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.ConstantCostCounterexample.riskNeutral_transversal

/-- info: 'MathFinLib.DCF.ConstantCostCounterexample.subjective_infinite_DCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.ConstantCostCounterexample.subjective_infinite_DCF

/-- info: 'MathFinLib.DCF.ConstantCostCounterexample.subjective_residual_not_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.ConstantCostCounterexample.subjective_residual_not_zero

/-- info: 'MathFinLib.DCF.LaitenbergerLoeffler.perpetual_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.LaitenbergerLoeffler.perpetual_equivalences

/-- info: 'MathFinLib.DCF.MilesEzzellDeterministicExample.adjusted_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.MilesEzzellDeterministicExample.adjusted_continuation

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.fundamental

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.residual_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.residual_martingale

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_continuation

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_unique

/-- info: 'MathFinLib.DCF.PositiveDCFExample.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.PositiveDCFExample.counterexample

/-- info: 'MathFinLib.DCF.PositiveDCFExample.exit_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.PositiveDCFExample.exit_counterexample

/-- info: 'MathFinLib.DCF.PositiveDCFExample.fundamentalDeflatedValue_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.PositiveDCFExample.fundamentalDeflatedValue_riskNeutral

/-- info: 'MathFinLib.DCF.PositiveDCFExample.fundamentalDeflatedValue_subjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.PositiveDCFExample.fundamentalDeflatedValue_subjective

/-- info: 'MathFinLib.DCF.PositiveDCFExample.not_unifIntegrable_subjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.PositiveDCFExample.not_unifIntegrable_subjective

/-- info: 'MathFinLib.DCF.TrinomialExample.cashFlow_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.TrinomialExample.cashFlow_martingale

/-- info: 'MathFinLib.DCF.TrinomialExample.solution_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.TrinomialExample.solution_exists

/-- info: 'MathFinLib.DCF.TwoPeriodExample.value_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.TwoPeriodExample.value_one

/-- info: 'MathFinLib.DCF.TwoPeriodExample.value_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.TwoPeriodExample.value_zero

/-- info: 'MathFinLib.DCF.continuationValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.continuationValue

/-- info: 'MathFinLib.DCF.discountDenom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.discountDenom

/-- info: 'MathFinLib.DCF.discountedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.discountedGains

/-- info: 'MathFinLib.DCF.dynamicValue_payFlows_withContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.dynamicValue_payFlows_withContinuation

/-- info: 'MathFinLib.DCF.exDividendPriceAt_payFlows_withContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.exDividendPriceAt_payFlows_withContinuation

/-- info: 'MathFinLib.DCF.exists_predictable_gains_discountedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.exists_predictable_gains_discountedGains

/-- info: 'MathFinLib.DCF.firmCashFlowAfterTax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.firmCashFlowAfterTax

/-- info: 'MathFinLib.DCF.gordon_growth_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.gordon_growth_diverges

/-- info: 'MathFinLib.DCF.gordon_growth_iff_transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.gordon_growth_iff_transversality

/-- info: 'MathFinLib.DCF.infinite_deflated_valuation_of_unifIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.infinite_deflated_valuation_of_unifIntegrable

/-- info: 'MathFinLib.DCF.isEMM_discountedGains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.isEMM_discountedGains_iff

/-- info: 'MathFinLib.DCF.milesEzzell_constant_value_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_constant_value_exists

/-- info: 'MathFinLib.DCF.milesEzzell_from_unlevered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_from_unlevered

/-- info: 'MathFinLib.DCF.milesEzzell_from_wacc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_from_wacc

/-- info: 'MathFinLib.DCF.milesEzzell_perpetual_from_unlevered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_perpetual_from_unlevered

/-- info: 'MathFinLib.DCF.milesEzzell_residual_continuationValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_residual_continuationValue

/-- info: 'MathFinLib.DCF.milesEzzell_residual_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_residual_identity

/-- info: 'MathFinLib.DCF.milesEzzell_values_eq_iff_adjusted_transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_values_eq_iff_adjusted_transversality

/-- info: 'MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral

/-- info: 'MathFinLib.DCF.priceAt_eq_of_discountedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.priceAt_eq_of_discountedGains

/-- info: 'MathFinLib.DCF.subjective_transversality_iff_unifIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.subjective_transversality_iff_unifIntegrable

/-- info: 'MathFinLib.DCF.subjective_transversality_iff_unifIntegrable_of_ordered_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.subjective_transversality_iff_unifIntegrable_of_ordered_rates

/-- info: 'MathFinLib.DCF.valuation_eq_iff_conditional_transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_eq_iff_conditional_transversality

/-- info: 'MathFinLib.DCF.valuation_equivalence_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_equivalence_finite

/-- info: 'MathFinLib.DCF.valuation_equivalence_perpetual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_equivalence_perpetual

/-- info: 'MathFinLib.DCF.valuation_equivalence_perpetual_of_transversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_equivalence_perpetual_of_transversality

/-- info: 'MathFinLib.DCF.valuation_under_subjective_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_under_subjective_measure

/-- info: 'MathFinLib.DCF.valuation_under_subjective_measure_zero_constRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_under_subjective_measure_zero_constRate

/-- info: 'MathFinLib.DCF.value_eq_ratio_add_continuationValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.value_eq_ratio_add_continuationValue

/-- info: 'MathFinLib.DCF.waccCostOfCapital' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.waccCostOfCapital

/-- info: 'MathFinLib.DeFi.Compound.borrowIndex_le_inv_zcbPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.Compound.borrowIndex_le_inv_zcbPrice

/-- info: 'MathFinLib.DeFi.Compound.exchangeRate_accrued_eq_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.Compound.exchangeRate_accrued_eq_mul_iff

/-- info: 'MathFinLib.DeFi.Compound.tendsto_borrowIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.Compound.tendsto_borrowIndex

/-- info: 'MathFinLib.DeFi.Dai.debt_mul_zcbPrice_log_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.Dai.debt_mul_zcbPrice_log_eq

/-- info: 'MathFinLib.DeFi.IsRebalancingValue.sub_cpPoolValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.IsRebalancingValue.sub_cpPoolValue_eq

/-- info: 'MathFinLib.DeFi.arbitragePresent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.arbitragePresent_iff

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_const_mul

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_eq_value_sub_upperQuantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_eq_value_sub_upperQuantile

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_le_value

/-- info: 'MathFinLib.DeFi.constantMeanInvariant_two_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.constantMeanInvariant_two_sq_eq

/-- info: 'MathFinLib.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff

/-- info: 'MathFinLib.DeFi.contDiffOn_cpPoolValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.contDiffOn_cpPoolValue

/-- info: 'MathFinLib.DeFi.coveredCall_sub_v3PositionValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.coveredCall_sub_v3PositionValue

/-- info: 'MathFinLib.DeFi.eval_constantMeanPayoff_eq_reserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.eval_constantMeanPayoff_eq_reserves

/-- info: 'MathFinLib.DeFi.exists_isRebalancingValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.exists_isRebalancingValue

/-- info: 'MathFinLib.DeFi.hasDerivAt_swapOut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.hasDerivAt_swapOut_zero

/-- info: 'MathFinLib.DeFi.impermanentLoss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.impermanentLoss_eq

/-- info: 'MathFinLib.DeFi.impermanentLoss_eq_neg_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.impermanentLoss_eq_neg_sq

/-- info: 'MathFinLib.DeFi.impermanentLoss_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.impermanentLoss_eq_zero_iff

/-- info: 'MathFinLib.DeFi.impermanentLoss_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.impermanentLoss_nonpos

/-- info: 'MathFinLib.DeFi.ne_spotPrice_iff_exists_profitable_swapOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.ne_spotPrice_iff_exists_profitable_swapOut

/-- info: 'MathFinLib.DeFi.price_constantMeanPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_constantMeanPayoff

/-- info: 'MathFinLib.DeFi.price_constantMeanPayoff_eq_hodl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_constantMeanPayoff_eq_hodl

/-- info: 'MathFinLib.DeFi.price_lpPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_lpPayoff

/-- info: 'MathFinLib.DeFi.price_lpPayoff_add_feeClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_lpPayoff_add_feeClaim

/-- info: 'MathFinLib.DeFi.spotPrice_two_eq_internalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.spotPrice_two_eq_internalPrice

/-- info: 'MathFinLib.DeFi.stableswap_root_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_root_exists

/-- info: 'MathFinLib.DeFi.stableswap_root_mem_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_root_mem_limits

/-- info: 'MathFinLib.DeFi.stableswap_root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_root_unique

/-- info: 'MathFinLib.DeFi.stableswap_sum_deviation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_sum_deviation_le

/-- info: 'MathFinLib.DeFi.stableswap_two_zero_eq_constantMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_two_zero_eq_constantMean

/-- info: 'MathFinLib.DeFi.stableswap_two_zero_swap_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_two_zero_swap_preserves

/-- info: 'MathFinLib.DeFi.swapOut_two_eq_swapOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.swapOut_two_eq_swapOutput

/-- info: 'MathFinLib.DeFi.swap_preserves_constantMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.swap_preserves_constantMean

/-- info: 'MathFinLib.DeFi.v3PositionValue_at_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_at_lower

/-- info: 'MathFinLib.DeFi.v3PositionValue_at_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_at_upper

/-- info: 'MathFinLib.DeFi.v3PositionValue_eq_coveredCall_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_eq_coveredCall_of_le

/-- info: 'MathFinLib.DeFi.v3PositionValue_eq_coveredCall_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_eq_coveredCall_of_lt

/-- info: 'MathFinLib.DeFi.v3PositionValue_le_coveredCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_le_coveredCall

/-- info: 'MathFinLib.DefaultDensity.protectionLeg_eq_integral_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DefaultDensity.protectionLeg_eq_integral_coxDefaultTime

/-- info: 'MathFinLib.DiscreteVaR.condTailMean_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DiscreteVaR.condTailMean_one_bond

/-- info: 'MathFinLib.DiscreteVaR.finiteES_eq_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DiscreteVaR.finiteES_eq_expectedShortfall

/-- info: 'MathFinLib.DiscreteVaR.finiteES_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DiscreteVaR.finiteES_one_bond

/-- info: 'MathFinLib.DiscreteVaR.oneL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DiscreteVaR.oneL

/-- info: 'MathFinLib.DiscreteVaR.oneQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DiscreteVaR.oneQ

/-- info: 'MathFinLib.DiscreteVaR.valueAtRisk_ofWeights_subadditivity_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DiscreteVaR.valueAtRisk_ofWeights_subadditivity_fails

/-- info: 'MathFinLib.DividendModel.HasExponentialClaims.exists_isWaitingBoundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.HasExponentialClaims.exists_isWaitingBoundaryPoint

/-- info: 'MathFinLib.DividendModel.Strategy.value_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.Strategy.value_le_ofReal

/-- info: 'MathFinLib.DividendModel.twoInsurers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.twoInsurers

/-- info: 'MathFinLib.DividendModel.twoInsurers_isWaitingBoundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.twoInsurers_isWaitingBoundaryPoint

/-- info: 'MathFinLib.DividendModel.twoInsurers_not_lump_not_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.twoInsurers_not_lump_not_slide

/-- info: 'MathFinLib.DividendModel.value_eq_iSup_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.value_eq_iSup_lintegral

/-- info: 'MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero

/-- info: 'MathFinLib.Dupire.dupire_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Dupire.dupire_pointwise

/-- info: 'MathFinLib.Dupire.dupire_pointwise_discounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Dupire.dupire_pointwise_discounted

/-- info: 'MathFinLib.ErlangSum.sum_iidExp_law_gammaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ErlangSum.sum_iidExp_law_gammaMeasure

/-- info: 'MathFinLib.Execution.condExp_payoff_eq_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.condExp_payoff_eq_quote

/-- info: 'MathFinLib.Execution.gmQuote_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.gmQuote_isPricingMeasure

/-- info: 'MathFinLib.Execution.isPricingMeasure_toMarket_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.isPricingMeasure_toMarket_condExp

/-- info: 'MathFinLib.Execution.measureReal_mul_ask_add_measureReal_mul_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.measureReal_mul_ask_add_measureReal_mul_bid

/-- info: 'MathFinLib.Execution.spread_pos_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.spread_pos_of_model

/-- info: 'MathFinLib.Execution.spread_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.spread_pos_witness

/-- info: 'MathFinLib.FeynmanKacHeatEquation.feynmanKac_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.feynmanKac_boundary

/-- info: 'MathFinLib.FeynmanKacHeatEquation.feynmanU_eq_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.feynmanU_eq_expectation

/-- info: 'MathFinLib.FilteredIto.HasMatrixBracket.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.HasMatrixBracket.exists_extension

/-- info: 'MathFinLib.FilteredIto.HasPredictableRepresentation.nullAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.HasPredictableRepresentation.nullAugmentation

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.filtered

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.norm_le_norm_itoIntegral_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.norm_le_norm_itoIntegral_sub

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.norm_sum_itoIntegralCLM_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.norm_sum_itoIntegralCLM_sq

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.nullAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.nullAugmentation

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.singleton

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.sup_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.sup_const

/-- info: 'MathFinLib.FilteredIto.IsHolderCoeff.exists_unique_solvesSDE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsHolderCoeff.exists_unique_solvesSDE

/-- info: 'MathFinLib.FilteredIto.IsItoProcessUntil.integral_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsItoProcessUntil.integral_comp_eq

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.existsUnique_isWeakSolutionLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.existsUnique_isWeakSolutionLaw

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solutionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solutionMap

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.exists_unique_solvesSDE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.exists_unique_solvesSDE

/-- info: 'MathFinLib.FilteredIto.IsQuadraticDriver.exists_unique_isScalarBSDESolution_jointNatFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsQuadraticDriver.exists_unique_isScalarBSDESolution_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.IsSDESolution.condExp_discounted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSDESolution.condExp_discounted_eq

/-- info: 'MathFinLib.FilteredIto.IsSDESolution.lintegral_iSup_sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSDESolution.lintegral_iSup_sub_sq_le

/-- info: 'MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le

/-- info: 'MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le_of_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le_of_quadratic

/-- info: 'MathFinLib.FilteredIto.IsScalarSDESolution.integral_discounted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsScalarSDESolution.integral_discounted_eq

/-- info: 'MathFinLib.FilteredIto.IsSecondTangentFlow.ae_forall_apply_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSecondTangentFlow.ae_forall_apply_comm

/-- info: 'MathFinLib.FilteredIto.IsTangentFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTangentFlow

/-- info: 'MathFinLib.FilteredIto.IsTangentFlow.exists_lintegral_runningSup_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTangentFlow.exists_lintegral_runningSup_rpow_le

/-- info: 'MathFinLib.FilteredIto.IsTangentFlow.hasFDerivAt_integral_transitionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTangentFlow.hasFDerivAt_integral_transitionKernel

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow

/-- info: 'MathFinLib.FilteredIto.IsVolterraSolution.ae_forall_eq_of_lipschitzWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsVolterraSolution.ae_forall_eq_of_lipschitzWith

/-- info: 'MathFinLib.FilteredIto.ItoProc.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ItoProc.lift

/-- info: 'MathFinLib.FilteredIto.LocalIto.PathwiseSquareIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.PathwiseSquareIntegrable

/-- info: 'MathFinLib.FilteredIto.LocalIto.PathwiseSquareIntegrable.ofContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.PathwiseSquareIntegrable.ofContinuous

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_continuousOn

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_eq_energyMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_eq_energyMod

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_eq_until' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_eq_until

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_isStronglyPredictable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_isStronglyPredictable

/-- info: 'MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solutionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solutionMap

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solvesSDE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solvesSDE

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.sdeUniqueInLawOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.sdeUniqueInLawOn

/-- info: 'MathFinLib.FilteredIto.SolvesSDE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.condExp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.condExp_eq

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.map_eq_transitionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.map_eq_transitionKernel

/-- info: 'MathFinLib.FilteredIto.continuousMod_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.continuousMod_commutes

/-- info: 'MathFinLib.FilteredIto.continuous_integral_solutionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.continuous_integral_solutionKernel

/-- info: 'MathFinLib.FilteredIto.continuous_integral_transitionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.continuous_integral_transitionKernel

/-- info: 'MathFinLib.FilteredIto.exists_ae_eq_integral_add_sum_localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_ae_eq_integral_add_sum_localItoMod

/-- info: 'MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessCLM

/-- info: 'MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessL2Inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessL2Inf

/-- info: 'MathFinLib.FilteredIto.exists_continuous_modification_itoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_continuous_modification_itoProcess

/-- info: 'MathFinLib.FilteredIto.exists_hasItoDifferential_jointNatFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_hasItoDifferential_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.exists_isScalarSDESolution_hasDerivAt_integral_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_isScalarSDESolution_hasDerivAt_integral_comp

/-- info: 'MathFinLib.FilteredIto.exists_isVolterraSolution_of_isLipschitzCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_isVolterraSolution_of_isLipschitzCoeff

/-- info: 'MathFinLib.FilteredIto.exists_isVolterraSolution_rpow_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_isVolterraSolution_rpow_const

/-- info: 'MathFinLib.FilteredIto.exists_solutionMap_unitBall_neg_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_solutionMap_unitBall_neg_mul

/-- info: 'MathFinLib.FilteredIto.exists_tendstoInMeasure_pathLeftSum_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_tendstoInMeasure_pathLeftSum_brownian

/-- info: 'MathFinLib.FilteredIto.exists_unique_isBSDESolution_jointNatFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_unique_isBSDESolution_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.exists_unique_isScalarSDESolution_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_unique_isScalarSDESolution_of_abs_le

/-- info: 'MathFinLib.FilteredIto.hasMatrixBracket_iff_exists_brownianFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.hasMatrixBracket_iff_exists_brownianFamily

/-- info: 'MathFinLib.FilteredIto.hasPredictableRepresentation_jointNatFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.hasPredictableRepresentation_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.integralL2_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.integralL2_commutes

/-- info: 'MathFinLib.FilteredIto.isBrownianFamily_natFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isBrownianFamily_natFiltration

/-- info: 'MathFinLib.FilteredIto.isLipschitzCoeff_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isLipschitzCoeff_scalar

/-- info: 'MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_of_contDiff

/-- info: 'MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_of_continuous

/-- info: 'MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_scalar_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isTwiceDifferentiableCoeff_scalar_of_continuous

/-- info: 'MathFinLib.FilteredIto.isVolterraSolution_convCoeff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isVolterraSolution_convCoeff_iff

/-- info: 'MathFinLib.FilteredIto.isVolterraSolution_convCoeff_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isVolterraSolution_convCoeff_one_iff

/-- info: 'MathFinLib.FilteredIto.itoCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoCutoff

/-- info: 'MathFinLib.FilteredIto.itoIntegralCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralCLM_apply

/-- info: 'MathFinLib.FilteredIto.itoIntegralCLM_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralCLM_norm

/-- info: 'MathFinLib.FilteredIto.itoIntegralL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralL2_norm

/-- info: 'MathFinLib.FilteredIto.itoIntegralProcessGen_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralProcessGen_isMartingale

/-- info: 'MathFinLib.FilteredIto.itoIntegralProcessGen_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralProcessGen_l2_continuous

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_norm_sq

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_norm_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_norm_terminal

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_terminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_terminal_eq

/-- info: 'MathFinLib.FilteredIto.itoProcess_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcess_ae_eq

/-- info: 'MathFinLib.FilteredIto.itoProcess_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcess_martingale

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcessLp_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcessLp_l2_continuous

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_isLocalMartingale

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_isMartingale

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_isometry_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_isometry_time

/-- info: 'MathFinLib.FilteredIto.ito_formula_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_all

/-- info: 'MathFinLib.FilteredIto.ito_formula_brownian_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_brownian_contDiff

/-- info: 'MathFinLib.FilteredIto.ito_formula_brownian_itoProcessCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_brownian_itoProcessCLM

/-- info: 'MathFinLib.FilteredIto.ito_formula_brownian_localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_brownian_localItoMod

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_c12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_c12

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_contDiff

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_itoProcessCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_itoProcessCLM

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_scalar

/-- info: 'MathFinLib.FilteredIto.ito_formula_localised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localised

/-- info: 'MathFinLib.FilteredIto.ito_formula_predictable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_predictable

/-- info: 'MathFinLib.FilteredIto.ito_formula_stochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_stochasticIntegral

/-- info: 'MathFinLib.FilteredIto.lifted_modification_isStochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.lifted_modification_isStochasticIntegral

/-- info: 'MathFinLib.FilteredIto.localState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.localState

/-- info: 'MathFinLib.FilteredIto.memLp_itoSimpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.memLp_itoSimpleProcess

/-- info: 'MathFinLib.FilteredIto.pd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.pd

/-- info: 'MathFinLib.FilteredIto.pd2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.pd2

/-- info: 'MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall

/-- info: 'MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall_neg_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall_neg_mul

/-- info: 'MathFinLib.FilteredIto.sdeUniqueInLawOn_unitBall_neg_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdeUniqueInLawOn_unitBall_neg_mul

/-- info: 'MathFinLib.FilteredIto.tendstoInMeasure_pathLeftSum_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.tendstoInMeasure_pathLeftSum_brownian

/-- info: 'MathFinLib.FilteredIto.tendstoInMeasure_pathLeftSum_localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.tendstoInMeasure_pathLeftSum_localItoMod

/-- info: 'MathFinLib.FilteredIto.transitionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.transitionKernel

/-- info: 'MathFinLib.FilteredIto.transitionKernel_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.transitionKernel_comp

/-- info: 'MathFinLib.FilteredIto.transitionKernel_eq_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.transitionKernel_eq_of_const

/-- info: 'MathFinLib.FilteredIto.transitionKernel_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.transitionKernel_of_le

/-- info: 'MathFinLib.FiniteMarkov.existsUnique_isStationary_of_isIrreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.existsUnique_isStationary_of_isIrreducible

/-- info: 'MathFinLib.FiniteMarkov.finite_chain_ergodicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.finite_chain_ergodicity

/-- info: 'MathFinLib.FiniteMarkov.tendsto_integral_sq_timeAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.tendsto_integral_sq_timeAverage

/-- info: 'MathFinLib.FiniteMarkov.tendsto_pow_of_isStationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.tendsto_pow_of_isStationary

/-- info: 'MathFinLib.ForwardSmile.dupireRatio_sqrt_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ForwardSmile.dupireRatio_sqrt_slope

/-- info: 'MathFinLib.ForwardSmile.dupireRatio_sqrt_slope_eq_mul_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ForwardSmile.dupireRatio_sqrt_slope_eq_mul_skew

/-- info: 'MathFinLib.ForwardSmile.tendsto_dupireRatio_sqrt_slope_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ForwardSmile.tendsto_dupireRatio_sqrt_slope_nhdsGT_zero

/-- info: 'MathFinLib.Funding.tendsto_fundedUnitRoll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Funding.tendsto_fundedUnitRoll

/-- info: 'MathFinLib.Funding.unitStream_eq_cdsAnnuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Funding.unitStream_eq_cdsAnnuity

/-- info: 'MathFinLib.GammaPoissonMixturePgf.mgf_id_gammaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GammaPoissonMixturePgf.mgf_id_gammaMeasure

/-- info: 'MathFinLib.GarchEwma.archVar_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.archVar_valueAtRisk

/-- info: 'MathFinLib.GarchEwma.dotProduct_ewmaCov_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.dotProduct_ewmaCov_mulVec

/-- info: 'MathFinLib.GarchEwma.ewmaVar_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.ewmaVar_valueAtRisk

/-- info: 'MathFinLib.GarchEwma.exists_entrywise_ewma_not_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.exists_entrywise_ewma_not_posSemidef

/-- info: 'MathFinLib.GarchEwma.exp_garchLogLik' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.exp_garchLogLik

/-- info: 'MathFinLib.GarchEwma.garchForecast_valueAtRisk_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.garchForecast_valueAtRisk_tendsto

/-- info: 'MathFinLib.GarchEwma.garchVar_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.garchVar_valueAtRisk

/-- info: 'MathFinLib.GarchEwma.posSemidef_ewmaCov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.posSemidef_ewmaCov

/-- info: 'MathFinLib.HJM.HJMModel.HasExponentialVol.bond_eq_vasicek_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.HasExponentialVol.bond_eq_vasicek_value

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bankAccount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bankAccount

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bond

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_discountedBond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_discountedBond

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_log_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_log_bond

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.isPricingMeasure_bondMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.isPricingMeasure_bondMarket

/-- info: 'MathFinLib.HJM.HJMModel.bankAccount_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.bankAccount_eq_integral

/-- info: 'MathFinLib.HJM.HJMModel.drift_of_const_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.drift_of_const_vol

/-- info: 'MathFinLib.HJM.HJMModel.drift_of_exp_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.drift_of_exp_vol

/-- info: 'MathFinLib.HJM.HJMModel.integral_discount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.integral_discount_eq

/-- info: 'MathFinLib.HJM.HJMModel.integral_discount_eq_of_detVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.integral_discount_eq_of_detVol

/-- info: 'MathFinLib.HJM.HJMModel.log_bond_dynamics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.log_bond_dynamics

/-- info: 'MathFinLib.HJM.HJMModel.log_bond_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.log_bond_eq

/-- info: 'MathFinLib.HJM.HJMModel.starDrift_eq_half_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.starDrift_eq_half_sq_iff

/-- info: 'MathFinLib.HJM.continuous_hoLeeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.continuous_hoLeeCurve

/-- info: 'MathFinLib.HJM.expVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.expVol

/-- info: 'MathFinLib.HJM.expVol_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.expVol_isPricingMeasure

/-- info: 'MathFinLib.HJM.expVol_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.expVol_isRegular

/-- info: 'MathFinLib.HJM.expVol_starDrift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.expVol_starDrift_eq

/-- info: 'MathFinLib.HJM.hoLee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee

/-- info: 'MathFinLib.HJM.hoLeeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLeeCurve

/-- info: 'MathFinLib.HJM.hoLee_bond_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee_bond_affine

/-- info: 'MathFinLib.HJM.hoLee_bond_financed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee_bond_financed

/-- info: 'MathFinLib.HJM.hoLee_integral_discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee_integral_discount

/-- info: 'MathFinLib.HJM.hoLee_integral_discount_eq_shortRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee_integral_discount_eq_shortRate

/-- info: 'MathFinLib.HJM.hoLee_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee_isRegular

/-- info: 'MathFinLib.HasC12On.of_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasC12On.of_scalar

/-- info: 'MathFinLib.HasCovariationAlong.ito_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasCovariationAlong.ito_formula

/-- info: 'MathFinLib.HasItoDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential

/-- info: 'MathFinLib.HasItoDifferential.comp_time₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.comp_time₂

/-- info: 'MathFinLib.HasItoDifferential.condExp_affineExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.condExp_affineExp

/-- info: 'MathFinLib.HasItoDifferential.condExp_discounted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.condExp_discounted_eq

/-- info: 'MathFinLib.HasItoDifferential.exists_isLocalMartingale_discounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.exists_isLocalMartingale_discounted

/-- info: 'MathFinLib.HasItoDifferential.exists_isSemimartingaleDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.exists_isSemimartingaleDecomposition

/-- info: 'MathFinLib.HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top

/-- info: 'MathFinLib.HasItoDifferential.integral_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.integral_comp_eq

/-- info: 'MathFinLib.HasItoDifferential.isLocalMartingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.isLocalMartingale_iff

/-- info: 'MathFinLib.HasItoDifferential.lintegral_runningSup_le_posLog_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.lintegral_runningSup_le_posLog_terminal

/-- info: 'MathFinLib.HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff

/-- info: 'MathFinLib.HasItoDifferential.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.mul

/-- info: 'MathFinLib.HasJumpIntensity.exists_isCompensator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasJumpIntensity.exists_isCompensator

/-- info: 'MathFinLib.HasJumpIntensity.exists_isCompensator_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasJumpIntensity.exists_isCompensator_count

/-- info: 'MathFinLib.HasMalliavinDeriv.comp_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDeriv.comp_lipschitz

/-- info: 'MathFinLib.HasMalliavinDeriv.exists_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDeriv.exists_process

/-- info: 'MathFinLib.HasMalliavinDeriv.of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDeriv.of_smooth

/-- info: 'MathFinLib.HasMalliavinDerivProcess.integral_mul_vectorItoIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDerivProcess.integral_mul_vectorItoIsometry

/-- info: 'MathFinLib.HasSecondOrderExpansionAt.hasGradientAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasSecondOrderExpansionAt.hasGradientAt

/-- info: 'MathFinLib.Heston.IsHestonState.charFun_bates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.charFun_bates

/-- info: 'MathFinLib.Heston.IsHestonState.charFun_logSpot_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.charFun_logSpot_trap

/-- info: 'MathFinLib.Heston.IsHestonState.exists_isLocalMartingale_discounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.exists_isLocalMartingale_discounted

/-- info: 'MathFinLib.Heston.IsHestonState.integral_discounted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.integral_discounted_eq

/-- info: 'MathFinLib.Heston.existsUnique_isWeakSolutionLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.existsUnique_isWeakSolutionLaw

/-- info: 'MathFinLib.Heston.exists_isHestonState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.exists_isHestonState

/-- info: 'MathFinLib.Heston.globalAffineTransform_eq_hestonTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.globalAffineTransform_eq_hestonTransform

/-- info: 'MathFinLib.Heston.hestonDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonDisc

/-- info: 'MathFinLib.Heston.hestonTransform_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTransform_pde

/-- info: 'MathFinLib.Heston.hestonTransform_terminal_eq_mgf_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTransform_terminal_eq_mgf_dirac

/-- info: 'MathFinLib.Heston.hestonTrapC_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTrapC_ofReal

/-- info: 'MathFinLib.Heston.hestonTrapD_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTrapD_ofReal

/-- info: 'MathFinLib.Heston.hestonTrapTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTrapTransform

/-- info: 'MathFinLib.Heston.tendsto_hestonProfile_smallVolOfVol_blackScholes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.tendsto_hestonProfile_smallVolOfVol_blackScholes

/-- info: 'MathFinLib.HoLee.bondA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HoLee.bondA

/-- info: 'MathFinLib.HoLee.bondPrice_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HoLee.bondPrice_affine

/-- info: 'MathFinLib.HoLee.tendsto_vasicekBondPrice_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HoLee.tendsto_vasicekBondPrice_zero_drift

/-- info: 'MathFinLib.HullWhite.bondFormula_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HullWhite.bondFormula_const

/-- info: 'MathFinLib.HullWhite.forwardMeasure_shortRate_mean_eq_forwardCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HullWhite.forwardMeasure_shortRate_mean_eq_forwardCurve

/-- info: 'MathFinLib.HullWhite.integral_shortRate_sub_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HullWhite.integral_shortRate_sub_forwardMeasure

/-- info: 'MathFinLib.HullWhite.integratedRate_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HullWhite.integratedRate_condExp

/-- info: 'MathFinLib.HullWhite.reprices_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HullWhite.reprices_curve

/-- info: 'MathFinLib.Inflation.Convexity.integral_exp_hwD_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.Convexity.integral_exp_hwD_forwardMeasure

/-- info: 'MathFinLib.Inflation.JarrowYildirim.JYDrivers.zcCaplet_eq_curves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.JYDrivers.zcCaplet_eq_curves

/-- info: 'MathFinLib.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyAccount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyAccount

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyIndexTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyIndexTerminal

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyRealMeasureAccount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyRealMeasureAccount

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyVariance

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyYoyCaplet_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyYoyCaplet_price

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyYoyPayment_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyYoyPayment_price

/-- info: 'MathFinLib.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure

/-- info: 'MathFinLib.Inflation.KernelGap.forwardMeasure_mean_eq_add_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.KernelGap.forwardMeasure_mean_eq_add_cov

/-- info: 'MathFinLib.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap

/-- info: 'MathFinLib.IsBLPosteriorMean.blLoss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsBLPosteriorMean.blLoss_le

/-- info: 'MathFinLib.IsBracket.tendsto_integral_abs_sqSum_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsBracket.tendsto_integral_abs_sqSum_sub

/-- info: 'MathFinLib.IsCadlagFiniteVariation.exists_isCompensator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCadlagFiniteVariation.exists_isCompensator_iff

/-- info: 'MathFinLib.IsCanonicalDecomposition.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCanonicalDecomposition.ae_eq

/-- info: 'MathFinLib.IsCanonicalDecomposition.isLocallyBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCanonicalDecomposition.isLocallyBounded

/-- info: 'MathFinLib.IsCoherentOnBoundedLosses.leastPenalty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentOnBoundedLosses.leastPenalty_eq

/-- info: 'MathFinLib.IsCoherentRiskMeasure.ae_exists_contribution_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentRiskMeasure.ae_exists_contribution_eq

/-- info: 'MathFinLib.IsCoherentRiskMeasure.hasGradientAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentRiskMeasure.hasGradientAt_iff

/-- info: 'MathFinLib.IsCompensator.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompensator.ae_eq

/-- info: 'MathFinLib.IsCompleteMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompleteMarket

/-- info: 'MathFinLib.IsCompoundPoisson.integral_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompoundPoisson.integral_compoundSum

/-- info: 'MathFinLib.IsCompoundPoisson.memLp_two_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompoundPoisson.memLp_two_compoundSum

/-- info: 'MathFinLib.IsCompoundPoisson.variance_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompoundPoisson.variance_compoundSum

/-- info: 'MathFinLib.IsCopula.sum_sub_le_measureReal_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCopula.sum_sub_le_measureReal_Iic

/-- info: 'MathFinLib.IsDensityProcess.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.ae_eq

/-- info: 'MathFinLib.IsDensityProcess.ae_exists_pos_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.ae_exists_pos_forall_le

/-- info: 'MathFinLib.IsDensityProcess.ae_forall_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.ae_forall_eq_zero

/-- info: 'MathFinLib.IsDensityProcess.exists_eq_mul_stochasticExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.exists_eq_mul_stochasticExp

/-- info: 'MathFinLib.IsDensityProcess.exists_isCompensator_jump_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.exists_isCompensator_jump_zero

/-- info: 'MathFinLib.IsDensityProcess.isCanonicalDecomposition_of_isCompensator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isCanonicalDecomposition_of_isCompensator

/-- info: 'MathFinLib.IsDensityProcess.isFilteredPreBrownian_sub_covariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isFilteredPreBrownian_sub_covariation

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_iff

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_iff_ae_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_iff_ae_eq_neg

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_iff_isPredictableBracket_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_iff_isPredictableBracket_neg

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_log

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_compensator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_compensator

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_of_mul

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_add

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_leftProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_leftProcess

/-- info: 'MathFinLib.IsDensityProcess.martingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.martingale_iff

/-- info: 'MathFinLib.IsDynkinValue.exists_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDynkinValue.exists_saddle

/-- info: 'MathFinLib.IsEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM

/-- info: 'MathFinLib.IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket

/-- info: 'MathFinLib.IsEMM.noArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.noArbitrage

/-- info: 'MathFinLib.IsEMM.of_condExp_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.of_condExp_succ

/-- info: 'MathFinLib.IsEMM.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.sampled

/-- info: 'MathFinLib.IsEllipticMarket.exists_isGreatest_integral_caraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEllipticMarket.exists_isGreatest_integral_caraUtility

/-- info: 'MathFinLib.IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic

/-- info: 'MathFinLib.IsExerciseSuperhedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsExerciseSuperhedge

/-- info: 'MathFinLib.IsFilteredPreBrownian.isLocalMartingale_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsFilteredPreBrownian.isLocalMartingale_ito

/-- info: 'MathFinLib.IsInadaUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility

/-- info: 'MathFinLib.IsInadaUtility.asymptoticElasticity_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility.asymptoticElasticity_mem_Icc

/-- info: 'MathFinLib.IsInadaUtility.deriv_inverseMarginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility.deriv_inverseMarginal

/-- info: 'MathFinLib.IsInadaUtility.eq_iInf_utilityConjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility.eq_iInf_utilityConjugate

/-- info: 'MathFinLib.IsInadaUtility.hasDerivAt_utilityConjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility.hasDerivAt_utilityConjugate

/-- info: 'MathFinLib.IsInadaUtility.inverseMarginal_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility.inverseMarginal_pos

/-- info: 'MathFinLib.IsInadaUtility.utilityConjugate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsInadaUtility.utilityConjugate_eq

/-- info: 'MathFinLib.IsIntegralOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator

/-- info: 'MathFinLib.IsIntegralOperator.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.add

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_add_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_add_integral

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_cutIoc_of_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_cutIoc_of_stopped

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_setIntegral_vectorMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_setIntegral_vectorMeasure

/-- info: 'MathFinLib.IsIntegralOperator.eLpNorm_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.eLpNorm_two_eq

/-- info: 'MathFinLib.IsIntegralOperator.exists_measurable_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.exists_measurable_version

/-- info: 'MathFinLib.IsIntegralOperator.isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.isLocalMartingale

/-- info: 'MathFinLib.IsIntegralOperator.isSemimartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.isSemimartingale

/-- info: 'MathFinLib.IsIntegralOperator.isStochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.isStochasticIntegral

/-- info: 'MathFinLib.IsIntegralOperator.jump_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.jump_ae_eq

/-- info: 'MathFinLib.IsIntegralOperator.localItoMod_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.localItoMod_ae_eq

/-- info: 'MathFinLib.IsIntegralOperator.martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.martingale

/-- info: 'MathFinLib.IsIntegralOperator.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.mul

/-- info: 'MathFinLib.IsIntegralOperator.mul_measure_supUpTo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.mul_measure_supUpTo_le

/-- info: 'MathFinLib.IsIntegralOperator.stochFubini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.stochFubini

/-- info: 'MathFinLib.IsIntegralOperator.tendstoUcp_leftSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.tendstoUcp_leftSum

/-- info: 'MathFinLib.IsIntegralOperator.zero_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.zero_ae_eq

/-- info: 'MathFinLib.IsIntegrator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegrator

/-- info: 'MathFinLib.IsIntegrator.isIntegralOperator_stochInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegrator.isIntegralOperator_stochInt

/-- info: 'MathFinLib.IsItoLevyProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess

/-- info: 'MathFinLib.IsItoLevyProcess.exists_hasItoDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess.exists_hasItoDifferential

/-- info: 'MathFinLib.IsItoLevyProcess.martingale_of_integrable_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess.martingale_of_integrable_min

/-- info: 'MathFinLib.IsKunitaWatanabeDecomposition.ae_eq_of_isKunitaWatanabeDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsKunitaWatanabeDecomposition.ae_eq_of_isKunitaWatanabeDecomposition

/-- info: 'MathFinLib.IsLawInvariant.portfolio_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLawInvariant.portfolio_gaussian

/-- info: 'MathFinLib.IsLocalBracket.lintegral_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.lintegral_rpow_le

/-- info: 'MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le

/-- info: 'MathFinLib.IsLocalBracket.martingale_exp_of_condMeanLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.martingale_exp_of_condMeanLE

/-- info: 'MathFinLib.IsLocalBracket.tendsto_measure_sqSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.tendsto_measure_sqSum

/-- info: 'MathFinLib.IsLocalTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalTime

/-- info: 'MathFinLib.IsLocalTime.ito_tanaka_meyer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalTime.ito_tanaka_meyer

/-- info: 'MathFinLib.IsLocalTime.lintegral_pathMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalTime.lintegral_pathMeasure_eq

/-- info: 'MathFinLib.IsLocallyBounded.exists_pathwiseSquareIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocallyBounded.exists_pathwiseSquareIntegrable

/-- info: 'MathFinLib.IsMackRow.condExp_chainPrediction_succ_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMackRow.condExp_chainPrediction_succ_sub

/-- info: 'MathFinLib.IsMackRow.condExp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMackRow.condExp_eq

/-- info: 'MathFinLib.IsMackRow.isEMM_chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMackRow.isEMM_chainPrediction

/-- info: 'MathFinLib.IsMarkovMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMarkovMartingale

/-- info: 'MathFinLib.IsMinEntropy.exists_isVectorIntegral_llr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMinEntropy.exists_isVectorIntegral_llr_eq

/-- info: 'MathFinLib.IsMinEntropy.exists_tendsto_integral_abs_llr_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMinEntropy.exists_tendsto_integral_abs_llr_sub

/-- info: 'MathFinLib.IsMinEntropy.isEquivProbMeasure_of_finiteEntropyMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMinEntropy.isEquivProbMeasure_of_finiteEntropyMartingaleLaws

/-- info: 'MathFinLib.IsMinEntropy.klDiv_add_klDiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMinEntropy.klDiv_add_klDiv_le

/-- info: 'MathFinLib.IsNormalizedCallPrice.putRatioSq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.putRatioSq_tendsto

/-- info: 'MathFinLib.IsNormalizedCallPrice.putRatio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.putRatio_tendsto

/-- info: 'MathFinLib.IsNormalizedCallPrice.smallStrikeIntegral_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.smallStrikeIntegral_diverge

/-- info: 'MathFinLib.IsNormalizedCallPrice.stripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.stripTail_le

/-- info: 'MathFinLib.IsPeacock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPeacock

/-- info: 'MathFinLib.IsPeacock.exists_isMarkovMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPeacock.exists_isMarkovMartingale

/-- info: 'MathFinLib.IsPoissonProcess.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.add

/-- info: 'MathFinLib.IsPoissonProcess.embedded_ruin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.embedded_ruin_le

/-- info: 'MathFinLib.IsPoissonProcess.eq_ruin_of_renewal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.eq_ruin_of_renewal

/-- info: 'MathFinLib.IsPoissonProcess.interarrival_iid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.interarrival_iid

/-- info: 'MathFinLib.IsPoissonProcess.map_arrivalTime_interarrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.map_arrivalTime_interarrival

/-- info: 'MathFinLib.IsPoissonProcess.ruin_eq_embedded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.ruin_eq_embedded

/-- info: 'MathFinLib.IsPoissonProcess.ruin_renewal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.ruin_renewal

/-- info: 'MathFinLib.IsPoissonProcess.survival_hasSum_convPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.survival_hasSum_convPow

/-- info: 'MathFinLib.IsPoissonProcess.tendsto_exp_mul_ruin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.tendsto_exp_mul_ruin

/-- info: 'MathFinLib.IsPoissonProcess.thinned_streams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.thinned_streams

/-- info: 'MathFinLib.IsPoissonRandomMeasure.ae_exists_eq_count_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonRandomMeasure.ae_exists_eq_count_restrict

/-- info: 'MathFinLib.IsPoissonRandomMeasure.lintegral_exp_neg_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonRandomMeasure.lintegral_exp_neg_lintegral

/-- info: 'MathFinLib.IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff

/-- info: 'MathFinLib.IsPredictableBracket.lintegral_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableBracket.lintegral_sq_eq

/-- info: 'MathFinLib.IsPredictableLProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableLProjection

/-- info: 'MathFinLib.IsPredictableLProjection.ae_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableLProjection.ae_forall_eq

/-- info: 'MathFinLib.IsPredictableLProjection.lintegral_lintegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableLProjection.lintegral_lintegral_eq

/-- info: 'MathFinLib.IsPredictableProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableProjection

/-- info: 'MathFinLib.IsPredictableProjection.valueAt_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableProjection.valueAt_ae_eq

/-- info: 'MathFinLib.IsPriorSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPriorSet

/-- info: 'MathFinLib.IsRepresentedByPenalty.isLUB_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsRepresentedByPenalty.isLUB_toReal

/-- info: 'MathFinLib.IsRepresentedByPenalty.leastPenalty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsRepresentedByPenalty.leastPenalty_le

/-- info: 'MathFinLib.IsSellerPriceProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSellerPriceProcess

/-- info: 'MathFinLib.IsSellerPriceProcess.le_iff_exists_hedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSellerPriceProcess.le_iff_exists_hedge

/-- info: 'MathFinLib.IsSemimartingale.exists_isIntegralOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingale.exists_isIntegralOperator

/-- info: 'MathFinLib.IsSemimartingale.exists_isLocalTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingale.exists_isLocalTime

/-- info: 'MathFinLib.IsSemimartingale.isIntegralOperator_stochInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingale.isIntegralOperator_stochInt

/-- info: 'MathFinLib.IsSemimartingale.isIntegrator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingale.isIntegrator

/-- info: 'MathFinLib.IsSemimartingaleDecomposition.exists_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleDecomposition.exists_integral

/-- info: 'MathFinLib.IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff

/-- info: 'MathFinLib.IsSemimartingaleDecomposition.isVectorIntegrable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleDecomposition.isVectorIntegrable_iff

/-- info: 'MathFinLib.IsSemimartingaleEquationSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleEquationSolution

/-- info: 'MathFinLib.IsSemimartingaleEquationSolution.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleEquationSolution.ae_eq

/-- info: 'MathFinLib.IsSemimartingaleEquationSolution.isIntegrator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleEquationSolution.isIntegrator_iff

/-- info: 'MathFinLib.IsSemimartingaleEquationSolution.tendstoEmery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleEquationSolution.tendstoEmery

/-- info: 'MathFinLib.IsSemimartingaleEquationSolution.tendstoUcp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleEquationSolution.tendstoUcp

/-- info: 'MathFinLib.IsSemimartingaleIntegral.tendsto_measure_leftPointSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleIntegral.tendsto_measure_leftPointSum

/-- info: 'MathFinLib.IsStochasticDifferentialUtility.ae_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsStochasticDifferentialUtility.ae_le_of_le

/-- info: 'MathFinLib.IsStochasticDifferentialUtility.smul_add_smul_ae_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsStochasticDifferentialUtility.smul_add_smul_ae_le

/-- info: 'MathFinLib.IsSuperhedgingPair.mem_polarL0_setOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSuperhedgingPair.mem_polarL0_setOf_iff

/-- info: 'MathFinLib.IsTransportPlan.compProd_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsTransportPlan.compProd_kernel

/-- info: 'MathFinLib.IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le

/-- info: 'MathFinLib.IsUtilityDualPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair

/-- info: 'MathFinLib.IsUtilityDualPair.contDiffOn_primalUtilityValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.contDiffOn_primalUtilityValue

/-- info: 'MathFinLib.IsUtilityDualPair.dualUtilityValue_eq_iSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.dualUtilityValue_eq_iSup

/-- info: 'MathFinLib.IsUtilityDualPair.dualUtilityValue_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.dualUtilityValue_lt_top

/-- info: 'MathFinLib.IsUtilityDualPair.exists_dual_optimiser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.exists_dual_optimiser

/-- info: 'MathFinLib.IsUtilityDualPair.exists_forall_dualUtilityValue_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.exists_forall_dualUtilityValue_lt_top

/-- info: 'MathFinLib.IsUtilityDualPair.exists_optimisers_of_asymptoticElasticity_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.exists_optimisers_of_asymptoticElasticity_lt_one

/-- info: 'MathFinLib.IsUtilityDualPair.isInadaUtility_primalUtilityValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.isInadaUtility_primalUtilityValue

/-- info: 'MathFinLib.IsUtilityDualPair.primalUtilityValue_eq_iInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.primalUtilityValue_eq_iInf

/-- info: 'MathFinLib.IsUtilityDualPair.primalUtilityValue_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.primalUtilityValue_lt_top

/-- info: 'MathFinLib.IsUtilityDualPair.strictConvexOn_dualUtilityValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.strictConvexOn_dualUtilityValue

/-- info: 'MathFinLib.IsVectorIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral

/-- info: 'MathFinLib.IsVectorIntegral.add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral.add_smul

/-- info: 'MathFinLib.IsVectorIntegral.assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral.assoc

/-- info: 'MathFinLib.IsVectorIntegral.integrable_and_integral_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral.integrable_and_integral_nonpos

/-- info: 'MathFinLib.IsVectorIntegral.isSigmaMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral.isSigmaMartingale

/-- info: 'MathFinLib.IsVectorIntegral.of_le_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral.of_le_of_absolutelyContinuous

/-- info: 'MathFinLib.IsViscositySolution.of_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsViscositySolution.of_tendstoLocallyUniformlyOn

/-- info: 'MathFinLib.IsViscositySubsolution.le_of_discounted_hjb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsViscositySubsolution.le_of_discounted_hjb

/-- info: 'MathFinLib.IsWealthProcessSet.exists_tendstoEmery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsWealthProcessSet.exists_tendstoEmery

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.bracketMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.bracketMeasure

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainstCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainstCLM

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary

/-- info: 'MathFinLib.ItoIntegralCovariation.covariation_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralCovariation.covariation_itoIntegralCLM

/-- info: 'MathFinLib.ItoIntegralL2.timeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralL2.timeMeasure

/-- info: 'MathFinLib.ItoProcessQV.tendsto_qv_ito_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoProcessQV.tendsto_qv_ito_process

/-- info: 'MathFinLib.JumpDiffusion.exists_isPricingMeasure_price_call_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.exists_isPricingMeasure_price_call_ne

/-- info: 'MathFinLib.JumpDiffusion.isPricingMeasure_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.isPricingMeasure_esscher

/-- info: 'MathFinLib.JumpDiffusion.isPricingMeasure_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.isPricingMeasure_merton

/-- info: 'MathFinLib.JumpDiffusion.price_europeanCall_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.price_europeanCall_esscher

/-- info: 'MathFinLib.JumpDiffusion.price_europeanCall_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.price_europeanCall_merton

/-- info: 'MathFinLib.JumpDiffusion.varianceSwap_strip_sub_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.varianceSwap_strip_sub_variance

/-- info: 'MathFinLib.JumpDiffusionDrivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers

/-- info: 'MathFinLib.JumpDiffusionDrivers.integral_exp_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.integral_exp_withDensity

/-- info: 'MathFinLib.JumpDiffusionDrivers.isCompensator_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.isCompensator_compoundSum

/-- info: 'MathFinLib.JumpDiffusionDrivers.isDensityProcess_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.isDensityProcess_jumpDiffusion

/-- info: 'MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff

/-- info: 'MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff_integral_mul

/-- info: 'MathFinLib.JumpDiffusionDrivers.isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.isProbabilityMeasure

/-- info: 'MathFinLib.JumpDiffusionDrivers.ito_levy_formula_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.ito_levy_formula_jumps

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionHyp

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_terminal

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionProcess

/-- info: 'MathFinLib.JumpDiffusionDrivers.martingale_compoundSum_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.martingale_compoundSum_sub

/-- info: 'MathFinLib.JumpDiffusionDrivers.martingale_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.martingale_generator

/-- info: 'MathFinLib.JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff

/-- info: 'MathFinLib.JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos

/-- info: 'MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos

/-- info: 'MathFinLib.JumpDiffusionDrivers.stronglyAdapted_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.stronglyAdapted_compoundSum

/-- info: 'MathFinLib.JumpDiffusionHyp.call_eq_integral_infinitePi_bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_eq_integral_infinitePi_bsCallPrice

/-- info: 'MathFinLib.JumpDiffusionHyp.call_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_eq_mertonCallFormula

/-- info: 'MathFinLib.JumpDiffusionHyp.call_price_mixtures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_price_mixtures

/-- info: 'MathFinLib.JumpDiffusionHyp.discounted_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.discounted_terminal

/-- info: 'MathFinLib.JumpDiffusionHyp.discounted_terminal_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.discounted_terminal_eq_iff

/-- info: 'MathFinLib.JumpDiffusionHyp.discounted_terminal_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.discounted_terminal_merton

/-- info: 'MathFinLib.JumpDiffusionHyp.impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.impliedVol_gt

/-- info: 'MathFinLib.JumpDiffusionHyp.jumpCounts_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.jumpCounts_split

/-- info: 'MathFinLib.JumpDiffusionHyp.put_eq_mertonPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.put_eq_mertonPutFormula

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call_eq_merton

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call_eq_mertonCallFormula

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call_impliedVol_gt

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_comp

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_put

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_put_eq_mertonPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_put_eq_mertonPutFormula

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_rpow

/-- info: 'MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted

/-- info: 'MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted_kou' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted_kou

/-- info: 'MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff

/-- info: 'MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted

/-- info: 'MathFinLib.JumpDiffusionProcess.integral_logContract_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.integral_logContract_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.integral_sum_sq_increment_equipartition

/-- info: 'MathFinLib.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.map_path_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.map_path_tilted

/-- info: 'MathFinLib.JumpDiffusionProcess.martingale_exp_const_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.martingale_exp_const_mul_sub

/-- info: 'MathFinLib.JumpDiffusionProcess.martingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.martingale_iff

/-- info: 'MathFinLib.JumpDiffusionProcess.martingale_iff_kou' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.martingale_iff_kou

/-- info: 'MathFinLib.JumpDiffusionProcess.measure_exists_nonpos_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.measure_exists_nonpos_le_exp

/-- info: 'MathFinLib.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition

/-- info: 'MathFinLib.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.tendsto_variance_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.tendsto_variance_sum_sq_increment_equipartition

/-- info: 'MathFinLib.JumpDiffusionProcess.variance_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.variance_sum_sq_increment_equipartition

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_one_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_one_iff_exists

/-- info: 'MathFinLib.KyleSequential.kyleSequentialEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.kyleSequentialEquilibrium

/-- info: 'MathFinLib.LSV.cointossM_atm_lt_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LSV.cointossM_atm_lt_uncond

/-- info: 'MathFinLib.LSV.cointossM_comp_ae_eq_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LSV.cointossM_comp_ae_eq_condExp

/-- info: 'MathFinLib.LSV.cointossM_eq_strike_convexity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LSV.cointossM_eq_strike_convexity

/-- info: 'MathFinLib.LSV.cointossM_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LSV.cointossM_nonconstant

/-- info: 'MathFinLib.LSV.cointossM_wing_limit_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LSV.cointossM_wing_limit_atTop

/-- info: 'MathFinLib.LevyCharacterization.isBrownianReal_of_localMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LevyCharacterization.isBrownianReal_of_localMartingale

/-- info: 'MathFinLib.LevyCharacterization.isFilteredPreBrownian_of_localMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LevyCharacterization.isFilteredPreBrownian_of_localMartingale

/-- info: 'MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure

/-- info: 'MathFinLib.LongstaffSchwartz.regressionEmp_eLpNorm_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.regressionEmp_eLpNorm_tendsto_ae

/-- info: 'MathFinLib.Market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market

/-- info: 'MathFinLib.Market.CashflowValueInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.CashflowValueInputs

/-- info: 'MathFinLib.Market.HasCovarianceRate.posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.HasCovarianceRate.posSemidef

/-- info: 'MathFinLib.Market.HasCovarianceRate.price_basketCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.HasCovarianceRate.price_basketCall

/-- info: 'MathFinLib.Market.IsPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure

/-- info: 'MathFinLib.Market.IsPricingMeasure.abs_sharpeRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.abs_sharpeRatio_le

/-- info: 'MathFinLib.Market.IsPricingMeasure.antitone_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.antitone_price_europeanCall

/-- info: 'MathFinLib.Market.IsPricingMeasure.capm_of_affine_sdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.capm_of_affine_sdf

/-- info: 'MathFinLib.Market.IsPricingMeasure.existsUnique_impliedVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.existsUnique_impliedVol

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_admissibleGain_deflatedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_admissibleGain_deflatedGains

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_isEquivProbMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_isEquivProbMeasure

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_isLocalTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_isLocalTime

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_isNormalizedCallPrice_price_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_isNormalizedCallPrice_price_pay

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_predictable_gains_deflatedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_predictable_gains_deflatedGains

/-- info: 'MathFinLib.Market.IsPricingMeasure.expectedLogStripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.expectedLogStripTail_le

/-- info: 'MathFinLib.Market.IsPricingMeasure.forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.forwardMeasure

/-- info: 'MathFinLib.Market.IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.gammaSwapFairStrike_eq_weightedVariance

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_eq_carrMadan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_eq_carrMadan

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_eq_gammaSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_eq_gammaSwap

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_forwardMeasure_asset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_forwardMeasure_asset

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip

/-- info: 'MathFinLib.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one

/-- info: 'MathFinLib.Market.IsPricingMeasure.isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.isNormalizedCallPrice

/-- info: 'MathFinLib.Market.IsPricingMeasure.le_price_european' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.le_price_european

/-- info: 'MathFinLib.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope

/-- info: 'MathFinLib.Market.IsPricingMeasure.monteCarlo_european' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.monteCarlo_european

/-- info: 'MathFinLib.Market.IsPricingMeasure.of_pricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.of_pricesGainsAtZero

/-- info: 'MathFinLib.Market.IsPricingMeasure.of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.of_trim_eq

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov_of_marginalUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov_of_marginalUtility

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_european_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_european_le

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_pay_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_pay_obs

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_contract

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim_onGrid

/-- info: 'MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_isMaxOn_logUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_isMaxOn_logUtility

/-- info: 'MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal

/-- info: 'MathFinLib.Market.IsPricingMeasure.withNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.withNumeraire

/-- info: 'MathFinLib.Market.IsStockPriceModel.initial_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsStockPriceModel.initial_pos

/-- info: 'MathFinLib.Market.IsStockPriceModel.measure_lt_asset_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsStockPriceModel.measure_lt_asset_ne_zero

/-- info: 'MathFinLib.Market.IsStockPriceModel.of_frequently_price_europeanCall_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsStockPriceModel.of_frequently_price_europeanCall_pos

/-- info: 'MathFinLib.Market.IsStockPriceModel.price_pay_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsStockPriceModel.price_pay_obs

/-- info: 'MathFinLib.Market.absolutelyContinuous_of_forall_trim_revealedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.absolutelyContinuous_of_forall_trim_revealedSpace

/-- info: 'MathFinLib.Market.absolutelyContinuous_trim_revealedSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.absolutelyContinuous_trim_revealedSpace_iff

/-- info: 'MathFinLib.Market.asset_ofLaw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.asset_ofLaw_zero

/-- info: 'MathFinLib.Market.continuousGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.continuousGains

/-- info: 'MathFinLib.Market.counterpartyCloseout_eq_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout_eq_grid

/-- info: 'MathFinLib.Market.counterpartyCloseout_eq_neg_unilateral_of_no_bank_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout_eq_neg_unilateral_of_no_bank_default

/-- info: 'MathFinLib.Market.counterpartyCloseout_mono_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout_mono_margin

/-- info: 'MathFinLib.Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment

/-- info: 'MathFinLib.Market.deflatedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflatedGains

/-- info: 'MathFinLib.Market.deflatedGains_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflatedGains_martingale

/-- info: 'MathFinLib.Market.deflatedVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflatedVector

/-- info: 'MathFinLib.Market.deflator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflator

/-- info: 'MathFinLib.Market.deflator_mul_netExDividendValue_ae_eq_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflator_mul_netExDividendValue_ae_eq_condExp

/-- info: 'MathFinLib.Market.exDividendPriceAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt

/-- info: 'MathFinLib.Market.exDividendPriceAt_payFlows_withNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt_payFlows_withNumeraire

/-- info: 'MathFinLib.Market.exDividendPriceAt_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt_recursion

/-- info: 'MathFinLib.Market.exDividendPriceAt_stopping_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt_stopping_recursion

/-- info: 'MathFinLib.Market.existsUnique_pricingLaw_iff_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.existsUnique_pricingLaw_iff_replication

/-- info: 'MathFinLib.Market.existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral

/-- info: 'MathFinLib.Market.exists_coherentRisk_eq_superPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_coherentRisk_eq_superPrice

/-- info: 'MathFinLib.Market.exists_forall_measure_holdingGain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_forall_measure_holdingGain_le

/-- info: 'MathFinLib.Market.exists_hasCovarianceRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_hasCovarianceRate

/-- info: 'MathFinLib.Market.exists_integralGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_integralGains

/-- info: 'MathFinLib.Market.exists_isLeast_isGreatest_exponentialHedge_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isLeast_isGreatest_exponentialHedge_of_continuousOn

/-- info: 'MathFinLib.Market.exists_isPricingMeasure_revealed_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isPricingMeasure_revealed_not_integrable

/-- info: 'MathFinLib.Market.exists_isPricingMeasure_with_prices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isPricingMeasure_with_prices_iff

/-- info: 'MathFinLib.Market.exists_isSnellEnvelope_exerciseValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isSnellEnvelope_exerciseValue

/-- info: 'MathFinLib.Market.exists_isStockPriceModel_map_asset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isStockPriceModel_map_asset_eq

/-- info: 'MathFinLib.Market.exists_priceAt_of_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_priceAt_of_boundedReplication

/-- info: 'MathFinLib.Market.expectedExposure_netExDividendValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.expectedExposure_netExDividendValue_le

/-- info: 'MathFinLib.Market.exposureMeasures_netExDividendValue_eq_of_setIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exposureMeasures_netExDividendValue_eq_of_setIntegral_eq

/-- info: 'MathFinLib.Market.forall_isPricingMeasure_revealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.forall_isPricingMeasure_revealed_iff

/-- info: 'MathFinLib.Market.forall_isPricingMeasure_revealed_iff_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.forall_isPricingMeasure_revealed_iff_of_nonneg

/-- info: 'MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.Market.forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.Market.holdingGain_revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.holdingGain_revealed

/-- info: 'MathFinLib.Market.holdingGain_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.holdingGain_simple

/-- info: 'MathFinLib.Market.integrable_deflator_mul_collateralizedExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.integrable_deflator_mul_collateralizedExposure

/-- info: 'MathFinLib.Market.integrable_of_isPricingMeasure_revealed_of_negPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.integrable_of_isPricingMeasure_revealed_of_negPart

/-- info: 'MathFinLib.Market.integrable_of_isPricingMeasure_revealed_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.integrable_of_isPricingMeasure_revealed_of_nonneg

/-- info: 'MathFinLib.Market.integral_sum_holdingGain_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.integral_sum_holdingGain_nonpos

/-- info: 'MathFinLib.Market.intervalFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.intervalFiltration

/-- info: 'MathFinLib.Market.isIntegralOperator_holdingGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isIntegralOperator_holdingGain

/-- info: 'MathFinLib.Market.isLeast_superhedge_sSup_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isLeast_superhedge_sSup_price

/-- info: 'MathFinLib.Market.isPricingMeasure_revealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isPricingMeasure_revealed_iff

/-- info: 'MathFinLib.Market.isSemimartingaleIntegral_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isSemimartingaleIntegral_ae_eq

/-- info: 'MathFinLib.Market.isStockPriceModel_ofLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isStockPriceModel_ofLaw

/-- info: 'MathFinLib.Market.limsup_impliedVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.limsup_impliedVol_eq

/-- info: 'MathFinLib.Market.limsup_impliedVol_eq_piterbargValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.limsup_impliedVol_eq_piterbargValue

/-- info: 'MathFinLib.Market.map_asset_ofLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.map_asset_ofLaw

/-- info: 'MathFinLib.Market.mean_holdingGain_revealed_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.mean_holdingGain_revealed_prod

/-- info: 'MathFinLib.Market.mean_holdingGain_revealed_prod_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.mean_holdingGain_revealed_prod_of_bounded

/-- info: 'MathFinLib.Market.mul_measure_holdingGain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.mul_measure_holdingGain_le

/-- info: 'MathFinLib.Market.neg_log_priceAt_zeroCouponBond_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.neg_log_priceAt_zeroCouponBond_div

/-- info: 'MathFinLib.Market.neg_unilateral_le_counterpartyCloseout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.neg_unilateral_le_counterpartyCloseout

/-- info: 'MathFinLib.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw

/-- info: 'MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure

/-- info: 'MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite

/-- info: 'MathFinLib.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure

/-- info: 'MathFinLib.Market.no_arbitrage_integralGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.no_arbitrage_integralGains

/-- info: 'MathFinLib.Market.no_arbitrage_sum_holdingGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.no_arbitrage_sum_holdingGain

/-- info: 'MathFinLib.Market.not_piterbargFormula_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.not_piterbargFormula_of_lt

/-- info: 'MathFinLib.Market.optionalDecomposition_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.optionalDecomposition_unique

/-- info: 'MathFinLib.Market.piterbargFormula_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.piterbargFormula_id

/-- info: 'MathFinLib.Market.piterbargFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.piterbargFormula_iff

/-- info: 'MathFinLib.Market.piterbargFormula_of_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.piterbargFormula_of_hasNoSharpRises

/-- info: 'MathFinLib.Market.potentialFutureExposure_netExDividendValue_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.potentialFutureExposure_netExDividendValue_sub_const

/-- info: 'MathFinLib.Market.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price

/-- info: 'MathFinLib.Market.priceAt_ae_eq_value_of_bankAccount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_ae_eq_value_of_bankAccount

/-- info: 'MathFinLib.Market.priceAt_eq_exDividendPriceAt_add_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_eq_exDividendPriceAt_add_paid

/-- info: 'MathFinLib.Market.priceAt_zeroCouponBond_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_zeroCouponBond_self

/-- info: 'MathFinLib.Market.price_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_butterfly_nonneg

/-- info: 'MathFinLib.Market.price_eq_of_map_observation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_eq_of_map_observation_eq

/-- info: 'MathFinLib.Market.price_eq_of_sdeUniqueInLawOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_eq_of_sdeUniqueInLawOn

/-- info: 'MathFinLib.Market.price_europeanCall_eq_fourierCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_europeanCall_eq_fourierCallPrice

/-- info: 'MathFinLib.Market.price_forward_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_forward_eq_zero_iff

/-- info: 'MathFinLib.Market.price_payFlows_withNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_payFlows_withNumeraire

/-- info: 'MathFinLib.Market.price_pay_eq_statePricePricing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_pay_eq_statePricePricing

/-- info: 'MathFinLib.Market.statePrice_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.statePrice_nonneg

/-- info: 'MathFinLib.Market.superPrice_onGrid_eq_dynamicSuperhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superPrice_onGrid_eq_dynamicSuperhedgingPrice

/-- info: 'MathFinLib.Market.superPrice_onGrid_eq_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superPrice_onGrid_eq_superhedgingPrice

/-- info: 'MathFinLib.Market.superReplicationPrice_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superReplicationPrice_eq_price

/-- info: 'MathFinLib.Market.superhedgingPrice_isLUB_price_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superhedgingPrice_isLUB_price_onGrid

/-- info: 'MathFinLib.Market.supermartingale_sum_holdingGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.supermartingale_sum_holdingGain

/-- info: 'MathFinLib.Market.tendsto_integral_div_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.tendsto_integral_div_sub

/-- info: 'MathFinLib.Market.theta_gamma_le_value_sub_sum_holdingGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.theta_gamma_le_value_sub_sum_holdingGain

/-- info: 'MathFinLib.Market.value_sub_holdingGain_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.value_sub_holdingGain_ae_eq

/-- info: 'MathFinLib.Market.value_sub_sum_holdingGain_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.value_sub_sum_holdingGain_ae_eq

/-- info: 'MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price

/-- info: 'MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff

/-- info: 'MathFinLib.MarketCompletenessInPrice.pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MarketCompletenessInPrice.pricePath

/-- info: 'MathFinLib.MartingaleTransport.isGreatest_erealIntegral_callPortfolios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isGreatest_erealIntegral_callPortfolios

/-- info: 'MathFinLib.MartingaleTransport.isHedgingClass_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isHedgingClass_top

/-- info: 'MathFinLib.MartingaleTransport.isLeast_erealIntegral_callPortfolios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isLeast_erealIntegral_callPortfolios

/-- info: 'MathFinLib.MartingaleTransport.isLeast_erealIntegral_martingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isLeast_erealIntegral_martingaleLaws

/-- info: 'MathFinLib.MertonPortfolio.IsWealth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.IsWealth

/-- info: 'MathFinLib.MertonPortfolio.fractionWealth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.fractionWealth

/-- info: 'MathFinLib.MertonPortfolio.growthRate_mertonFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.growthRate_mertonFraction

/-- info: 'MathFinLib.MertonPortfolio.integral_utility_fractionWealth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.integral_utility_fractionWealth

/-- info: 'MathFinLib.MertonPortfolio.isGreatest_integral_crraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isGreatest_integral_crraUtility

/-- info: 'MathFinLib.MertonPortfolio.isMaxOn_integral_utility_fractionWealth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isMaxOn_integral_utility_fractionWealth_iff

/-- info: 'MathFinLib.MertonPortfolio.isWealth_fractionWealth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isWealth_fractionWealth

/-- info: 'MathFinLib.MertonPortfolio.mertonFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.mertonFraction

/-- info: 'MathFinLib.MonteCarlo.antithetic_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.antithetic_variance

/-- info: 'MathFinLib.MonteCarlo.antithetic_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.antithetic_variance_le

/-- info: 'MathFinLib.MonteCarlo.bs_antithetic_consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.bs_antithetic_consistency_canonical

/-- info: 'MathFinLib.MonteCarlo.bs_cv_consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.bs_cv_consistency_canonical

/-- info: 'MathFinLib.MonteCarlo.consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.consistency_canonical

/-- info: 'MathFinLib.MonteCarlo.cv_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance

/-- info: 'MathFinLib.MonteCarlo.cv_variance_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance_min

/-- info: 'MathFinLib.MonteCarlo.cv_variance_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance_minimal

/-- info: 'MathFinLib.MonteCarlo.cv_variance_optimal_one_minus_rho_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance_optimal_one_minus_rho_sq

/-- info: 'MathFinLib.MonteCarlo.hasLaw_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.hasLaw_canonical

/-- info: 'MathFinLib.MonteCarlo.mc_call_clt_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.mc_call_clt_canonical

/-- info: 'MathFinLib.MonteCarlo.mc_call_consistency_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.mc_call_consistency_canonical

/-- info: 'MathFinLib.MonteCarlo.mc_call_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.mc_call_variance

/-- info: 'MathFinLib.MonteCarlo.sampleMean_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.sampleMean_tendsto_ae

/-- info: 'MathFinLib.NoFreeLunchWithQuotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.NoFreeLunchWithQuotes

/-- info: 'MathFinLib.OUSemigroup.differentiableAt_deriv_ouSemigroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.differentiableAt_deriv_ouSemigroup

/-- info: 'MathFinLib.OUSemigroup.differentiable_ouFlux_ouDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.differentiable_ouFlux_ouDensity

/-- info: 'MathFinLib.OUSemigroup.hasDerivAt_integral_comp_solvesSDE_ou' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.hasDerivAt_integral_comp_solvesSDE_ou

/-- info: 'MathFinLib.OUSemigroup.hasDerivAt_integral_mul_ouMarginalDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.hasDerivAt_integral_mul_ouMarginalDensity

/-- info: 'MathFinLib.OUSemigroup.hasDerivAt_ouSemigroup_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.hasDerivAt_ouSemigroup_t

/-- info: 'MathFinLib.OUSemigroup.hasDerivAt_ouSemigroup_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.hasDerivAt_ouSemigroup_x

/-- info: 'MathFinLib.OUSemigroup.hasLaw_of_solvesSDE_ou' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.hasLaw_of_solvesSDE_ou

/-- info: 'MathFinLib.OUSemigroup.integral_mul_ouMarginalDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.integral_mul_ouMarginalDensity

/-- info: 'MathFinLib.OUSemigroup.integral_vasicekShortRate_eq_ouSemigroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.integral_vasicekShortRate_eq_ouSemigroup

/-- info: 'MathFinLib.OUSemigroup.ouDensity_continuity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouDensity_continuity_eq

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_backward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_backward_eq

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_comp

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_deriv_of_uniform_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_deriv_of_uniform_limit

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_dynkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_dynkin

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_generator_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_generator_limit

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_uniform_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_uniform_generator

/-- info: 'MathFinLib.OUSemigroup.ouVar_eq_vasicekSDEVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouVar_eq_vasicekSDEVariance

/-- info: 'MathFinLib.OnePeriod.ftap_one_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriod.ftap_one_period

/-- info: 'MathFinLib.OnePeriodVector.existsUnique_isOptimalPortfolio_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.existsUnique_isOptimalPortfolio_iff

/-- info: 'MathFinLib.OnePeriodVector.exists_isOptimalPortfolio_iff_noArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.exists_isOptimalPortfolio_iff_noArbitrage

/-- info: 'MathFinLib.OnePeriodVector.ftap_one_period_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.ftap_one_period_vector

/-- info: 'MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isCentringMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isCentringMeasure

/-- info: 'MathFinLib.Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Phi

/-- info: 'MathFinLib.Phi_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Phi_le_one

/-- info: 'MathFinLib.PointwiseBracket.condExp_band_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PointwiseBracket.condExp_band_second_moment

/-- info: 'MathFinLib.PoissonCounting.map_count_eq_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonCounting.map_count_eq_poissonMeasure

/-- info: 'MathFinLib.PoissonPgf.integral_pow_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonPgf.integral_pow_poissonMeasure

/-- info: 'MathFinLib.PoissonRandomMeasure.ae_count_instant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.ae_count_instant

/-- info: 'MathFinLib.PoissonRandomMeasure.compensatedMarkIntegral_indicator_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.compensatedMarkIntegral_indicator_fst

/-- info: 'MathFinLib.PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess

/-- info: 'MathFinLib.PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt

/-- info: 'MathFinLib.PoissonRandomMeasure.integral_sq_stochInt_compensatedProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.integral_sq_stochInt_compensatedProcess

/-- info: 'MathFinLib.PoissonRandomMeasure.integral_stochInt_compensatedProcess_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.integral_stochInt_compensatedProcess_eq_zero

/-- info: 'MathFinLib.PoissonRandomMeasure.memLp_stochInt_compensatedProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.memLp_stochInt_compensatedProcess

/-- info: 'MathFinLib.PoissonRandomMeasure.stochInt_compensatedProcess_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.stochInt_compensatedProcess_ae_eq

/-- info: 'MathFinLib.PoissonSuperposition.exists_isPoissonProcess_add_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonSuperposition.exists_isPoissonProcess_add_count

/-- info: 'MathFinLib.PoissonThinning.exists_thinned_streams_of_arrival_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonThinning.exists_thinned_streams_of_arrival_times

/-- info: 'MathFinLib.PoissonThinning.thinned_streams_of_iid_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonThinning.thinned_streams_of_iid_marks

/-- info: 'MathFinLib.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange

/-- info: 'MathFinLib.PricePathDrift.gainsDrift_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricePathDrift.gainsDrift_eq_setIntegral

/-- info: 'MathFinLib.PricingMeasureL2Density.measure_eq_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricingMeasureL2Density.measure_eq_of_density

/-- info: 'MathFinLib.Propagator.antitone_indicatorKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Propagator.antitone_indicatorKernel

/-- info: 'MathFinLib.Propagator.impactCost_indicator_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Propagator.impactCost_indicator_roundTrip

/-- info: 'MathFinLib.Propagator.noPriceManipulation_iff_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Propagator.noPriceManipulation_iff_posSemidef

/-- info: 'MathFinLib.Propagator.posSemidef_propagatorMatrix_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Propagator.posSemidef_propagatorMatrix_exp

/-- info: 'MathFinLib.ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread

/-- info: 'MathFinLib.ProportionalCostMarket.liquidation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ProportionalCostMarket.liquidation_le

/-- info: 'MathFinLib.QuadraticVariationL2.tendstoInMeasure_qv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.QuadraticVariationL2.tendstoInMeasure_qv

/-- info: 'MathFinLib.QuadraticVariationL2.tendsto_qv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.QuadraticVariationL2.tendsto_qv

/-- info: 'MathFinLib.Rates.ae_forall_eq_gaussRatePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.ae_forall_eq_gaussRatePath

/-- info: 'MathFinLib.Rates.bondPortfolioValue_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.bondPortfolioValue_eq_price

/-- info: 'MathFinLib.Rates.bondPrice_gaussRatePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.bondPrice_gaussRatePath

/-- info: 'MathFinLib.Rates.cirBondPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.cirBondPrice_eq

/-- info: 'MathFinLib.Rates.hasDerivAt_deriv_price_yield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.hasDerivAt_deriv_price_yield

/-- info: 'MathFinLib.Rates.hasDerivAt_price_yield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.hasDerivAt_price_yield

/-- info: 'MathFinLib.Rates.hasDerivAt_price_yield_macaulay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.hasDerivAt_price_yield_macaulay

/-- info: 'MathFinLib.Rates.hasItoDifferential_bondFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.hasItoDifferential_bondFormula

/-- info: 'MathFinLib.Rates.integral_vasicekShortRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.integral_vasicekShortRate

/-- info: 'MathFinLib.Rates.isPricingMeasure_deterministicMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.isPricingMeasure_deterministicMarket

/-- info: 'MathFinLib.Rates.isPricingMeasure_vasicekMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.isPricingMeasure_vasicekMarket

/-- info: 'MathFinLib.Rates.isScalarSDESolution_gaussRatePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.isScalarSDESolution_gaussRatePath

/-- info: 'MathFinLib.Rates.price_fixedFlows_vasicek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_fixedFlows_vasicek

/-- info: 'MathFinLib.Rates.price_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_immunization_first_order

/-- info: 'MathFinLib.Rates.price_pay_deterministicMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_pay_deterministicMarket

/-- info: 'MathFinLib.Rates.price_pay_vasicekMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_pay_vasicekMarket

/-- info: 'MathFinLib.Rates.price_surplus_isLocalMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_surplus_isLocalMin

/-- info: 'MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_bondRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_bondRate

/-- info: 'MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_integratedRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_integratedRate

/-- info: 'MathFinLib.Rates.sum_deriv_keyRate_eq_deriv_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.sum_deriv_keyRate_eq_deriv_price

/-- info: 'MathFinLib.Rates.vasicekBondPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.vasicekBondPrice

/-- info: 'MathFinLib.Rates.vasicekBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.vasicekBondPrice_solves_pde

/-- info: 'MathFinLib.Rates.vasicekMarket_price_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.vasicekMarket_price_solves_pde

/-- info: 'MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw

/-- info: 'MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_eq

/-- info: 'MathFinLib.ReflectedSDE.exists_isReflectedSDESolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ReflectedSDE.exists_isReflectedSDESolution

/-- info: 'MathFinLib.RegimeFilter.cond_next_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RegimeFilter.cond_next_observation

/-- info: 'MathFinLib.RegimeFilter.posterior_eq_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RegimeFilter.posterior_eq_cond

/-- info: 'MathFinLib.RobustBinomialModel.hasLInftyDuality_laws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RobustBinomialModel.hasLInftyDuality_laws_iff

/-- info: 'MathFinLib.RobustBinomialModel.hasLInftyDuality_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RobustBinomialModel.hasLInftyDuality_tfae

/-- info: 'MathFinLib.SABR.IsAbsorbedSABR.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.IsAbsorbedSABR.ae_eq

/-- info: 'MathFinLib.SABR.exists_isAbsorbedSABR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.exists_isAbsorbedSABR

/-- info: 'MathFinLib.SABR.sabr_right_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.sabr_right_tail

/-- info: 'MathFinLib.SABR.sabr_right_tail_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.sabr_right_tail_ge

/-- info: 'MathFinLib.SVI.bsSmile_calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.bsSmile_calendar_free_iff

/-- info: 'MathFinLib.SVI.bsSmile_convex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.bsSmile_convex_iff

/-- info: 'MathFinLib.SVI.butterflyFreeFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.butterflyFreeFormula_iff

/-- info: 'MathFinLib.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice

/-- info: 'MathFinLib.SVI.butterflyFreeFormula_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.butterflyFreeFormula_of_isPricingMeasure

/-- info: 'MathFinLib.SVI.convexOn_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.convexOn_variance

/-- info: 'MathFinLib.SVI.durrleman_eq_one_add_smileDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.durrleman_eq_one_add_smileDelta

/-- info: 'MathFinLib.SVI.durrleman_nonneg_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.durrleman_nonneg_of_isPricingMeasure

/-- info: 'MathFinLib.SVI.eval_crossingQuartic_of_variance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.eval_crossingQuartic_of_variance_eq

/-- info: 'MathFinLib.SVI.exists_market_call_lt_of_eval_crossingQuartic_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_call_lt_of_eval_crossingQuartic_ne

/-- info: 'MathFinLib.SVI.exists_market_of_butterflyFreeFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_of_butterflyFreeFormula

/-- info: 'MathFinLib.SVI.exists_market_of_jwFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_of_jwFix

/-- info: 'MathFinLib.SVI.exists_market_of_naturalVarianceGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_of_naturalVarianceGate

/-- info: 'MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex

/-- info: 'MathFinLib.SVI.fullCertificateFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.fullCertificateFormula_iff

/-- info: 'MathFinLib.SVI.ssvi_tail_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.ssvi_tail_of_isPricingMeasure

/-- info: 'MathFinLib.SVI.tendsto_bsSmile_ssviParams_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.tendsto_bsSmile_ssviParams_zero_iff

/-- info: 'MathFinLib.SVI.tendsto_bsSmile_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.tendsto_bsSmile_zero_iff

/-- info: 'MathFinLib.SVI.tendsto_dpl_atBot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.tendsto_dpl_atBot_iff

/-- info: 'MathFinLib.SVI.tendsto_variance_div_abs_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.tendsto_variance_div_abs_atBot

/-- info: 'MathFinLib.SVI.tendsto_variance_div_abs_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.tendsto_variance_div_abs_atTop

/-- info: 'MathFinLib.SVI.variance_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.variance_nonneg_iff

/-- info: 'MathFinLib.SemistaticStrategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SemistaticStrategy

/-- info: 'MathFinLib.SemistaticStrategy.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SemistaticStrategy.Admissible

/-- info: 'MathFinLib.SemistaticStrategy.gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SemistaticStrategy.gain

/-- info: 'MathFinLib.ShadowPriceCounterexample.bid_le_ask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.bid_le_ask

/-- info: 'MathFinLib.ShadowPriceCounterexample.bid_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.bid_pos

/-- info: 'MathFinLib.ShadowPriceCounterexample.isOptimalPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.isOptimalPlan

/-- info: 'MathFinLib.ShadowPriceCounterexample.measureReal_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.measureReal_singleton

/-- info: 'MathFinLib.ShadowPriceCounterexample.not_exists_shadowPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.not_exists_shadowPrice

/-- info: 'MathFinLib.ShadowPriceCounterexample.stronglyAdapted_ask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.stronglyAdapted_ask

/-- info: 'MathFinLib.ShadowPriceCounterexample.stronglyAdapted_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.stronglyAdapted_bid

/-- info: 'MathFinLib.ShadowPriceCounterexample.utility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.utility

/-- info: 'MathFinLib.SignedGraph.correlationGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.correlationGraph

/-- info: 'MathFinLib.SignedGraph.correlationSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.correlationSigns

/-- info: 'MathFinLib.SignedGraph.exists_returns_conditioningRatio_eq_one_not_isBalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.exists_returns_conditioningRatio_eq_one_not_isBalanced

/-- info: 'MathFinLib.SignedGraph.isBalanced_correlationSigns_singleIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.isBalanced_correlationSigns_singleIndex

/-- info: 'MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials

/-- info: 'MathFinLib.SpxVix.exists_isCalibratingWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.exists_isCalibratingWeight

/-- info: 'MathFinLib.SpxVix.exists_isMinEntropy_without_potentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.exists_isMinEntropy_without_potentials

/-- info: 'MathFinLib.SpxVix.exists_potentials_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.exists_potentials_not_integrable

/-- info: 'MathFinLib.SpxVix.integrable_potentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.integrable_potentials

/-- info: 'MathFinLib.SpxVix.potentials_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.potentials_tfae

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.eq_of_isViscositySolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.eq_of_isViscositySolution

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.expectedReward_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.expectedReward_le

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_isViscositySolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_isViscositySolution

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsSupersolution.isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsSupersolution.isGreatest

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsTransversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsTransversal

/-- info: 'MathFinLib.StochasticControl.ControlProblem.activeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.activeSet

/-- info: 'MathFinLib.StochasticControl.ControlProblem.discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.discount

/-- info: 'MathFinLib.StochasticControl.ControlProblem.hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.hamiltonian

/-- info: 'MathFinLib.StochasticControl.ControlProblem.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.lifetime

/-- info: 'MathFinLib.StochasticFubini.stochFubini_exists_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_exists_versions

/-- info: 'MathFinLib.StochasticFubini.stochFubini_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_ito

/-- info: 'MathFinLib.StochasticFubini.stochFubini_ofCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_ofCLM

/-- info: 'MathFinLib.StochasticFubini.stochFubini_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_wiener

/-- info: 'MathFinLib.StochasticIntegralCharacterisation.isStochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticIntegralCharacterisation.isStochasticIntegral

/-- info: 'MathFinLib.SurvivalModel.completeExpectation_eq_integral_survive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.completeExpectation_eq_integral_survive

/-- info: 'MathFinLib.SurvivalModel.cond_curtate_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.cond_curtate_eq_mul

/-- info: 'MathFinLib.SurvivalModel.cond_curtate_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.cond_curtate_ge

/-- info: 'MathFinLib.SurvivalModel.dieDeferred_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.dieDeferred_eq_mul

/-- info: 'MathFinLib.SurvivalModel.hasSum_survive_curtateExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.hasSum_survive_curtateExpectation

/-- info: 'MathFinLib.SurvivalModel.netReserve_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.netReserve_recursion

/-- info: 'MathFinLib.SurvivalModel.survive_add_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.survive_add_eq_mul

/-- info: 'MathFinLib.SurvivalModel.survive_eq_survivalFunction_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.survive_eq_survivalFunction_div

/-- info: 'MathFinLib.SurvivalModel.survive_lifeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.survive_lifeTable

/-- info: 'MathFinLib.SurvivalModel.temporaryCompleteExpectation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.temporaryCompleteExpectation_eq

/-- info: 'MathFinLib.TenorGrid.piecewiseLinear_rate_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TenorGrid.piecewiseLinear_rate_between

/-- info: 'MathFinLib.TenorGrid.piecewiseLinear_rate_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TenorGrid.piecewiseLinear_rate_left

/-- info: 'MathFinLib.TenorGrid.piecewiseLinear_rate_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TenorGrid.piecewiseLinear_rate_right

/-- info: 'MathFinLib.TriplingScale.continuous_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.continuous_scale

/-- info: 'MathFinLib.TriplingScale.expMomentIndex_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.expMomentIndex_law

/-- info: 'MathFinLib.TriplingScale.expMomentIndex_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.expMomentIndex_spreadLaw

/-- info: 'MathFinLib.TriplingScale.integrable_exp_spreadLaw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.integrable_exp_spreadLaw_iff

/-- info: 'MathFinLib.TriplingScale.integrable_pow_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.integrable_pow_law

/-- info: 'MathFinLib.TriplingScale.integrable_pow_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.integrable_pow_spreadLaw

/-- info: 'MathFinLib.TriplingScale.law_Ioi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.law_Ioi_ne_zero

/-- info: 'MathFinLib.TriplingScale.limsup_impliedVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.limsup_impliedVol

/-- info: 'MathFinLib.TriplingScale.limsup_impliedVol_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.limsup_impliedVol_spreadLaw

/-- info: 'MathFinLib.TriplingScale.not_hasNoSharpRises_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.not_hasNoSharpRises_scale

/-- info: 'MathFinLib.TriplingScale.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.scale_pos

/-- info: 'MathFinLib.TriplingScale.spreadLaw_Ioi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.spreadLaw_Ioi_ne_zero

/-- info: 'MathFinLib.TriplingScale.spreadLaw_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.spreadLaw_absolutelyContinuous

/-- info: 'MathFinLib.TriplingScale.strictMono_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.strictMono_scale

/-- info: 'MathFinLib.TriplingScale.succ_le_scale_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.succ_le_scale_succ

/-- info: 'MathFinLib.TriplingScale.tailExpMomentIndex_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.tailExpMomentIndex_law

/-- info: 'MathFinLib.TriplingScale.tailExpMomentIndex_spreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.tailExpMomentIndex_spreadLaw

/-- info: 'MathFinLib.TriplingScale.tailExpMomentIndex_spreadLaw_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.tailExpMomentIndex_spreadLaw_of_two_le

/-- info: 'MathFinLib.TriplingScale.tailExpMomentIndex_spreadLaw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.tailExpMomentIndex_spreadLaw_zero

/-- info: 'MathFinLib.TriplingScale.tendsto_scale_div_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TriplingScale.tendsto_scale_div_log

/-- info: 'MathFinLib.VannaVolga.det_greekMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.det_greekMatrix

/-- info: 'MathFinLib.VannaVolga.eq_vegaWeightedVol_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.eq_vegaWeightedVol_iff

/-- info: 'MathFinLib.VannaVolga.exists_brokerStrangleVol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.exists_brokerStrangleVol

/-- info: 'MathFinLib.VannaVolga.hasVolGreeks_portfolio_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.hasVolGreeks_portfolio_iff

/-- info: 'MathFinLib.VannaVolga.isDeltaStrikes_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.isDeltaStrikes_flat

/-- info: 'MathFinLib.VannaVolga.price_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.price_eq

/-- info: 'MathFinLib.VannaVolga.price_strategies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.price_strategies

/-- info: 'MathFinLib.VannaVolga.vegaWeightedVol_eq_half_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.vegaWeightedVol_eq_half_sum

/-- info: 'MathFinLib.Volterra.eq_of_volterra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Volterra.eq_of_volterra

/-- info: 'MathFinLib.Volterra.exists_stronglyAdapted_volterra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Volterra.exists_stronglyAdapted_volterra

/-- info: 'MathFinLib.WienerIntegralIto.wienerIntegralLp_eq_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralIto.wienerIntegralLp_eq_itoIntegralCLM

/-- info: 'MathFinLib.WienerIntegralL2.covariance_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.covariance_wienerIntegralLp

/-- info: 'MathFinLib.WienerIntegralL2.integral_exp_neg_add_mul_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.integral_exp_neg_add_mul_wienerIntegralLp

/-- info: 'MathFinLib.WienerIntegralL2.wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.wienerIntegralLp

/-- info: 'MathFinLib.WienerIntegralL2.wienerIntegralLp_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.wienerIntegralLp_integral_sq

/-- info: 'MathFinLib.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal

/-- info: 'MathFinLib.WillowMomentConstraints.bivariateNormal_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WillowMomentConstraints.bivariateNormal_moments

/-- info: 'MathFinLib.abcdForward_call_eq_black76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abcdForward_call_eq_black76

/-- info: 'MathFinLib.abcdWienerIntegral_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abcdWienerIntegral_hasLaw

/-- info: 'MathFinLib.abs_binomialPrice_call_sub_bs_le_inverse_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_binomialPrice_call_sub_bs_le_inverse_steps

/-- info: 'MathFinLib.abs_hedgingError_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_hedgingError_sub_le

/-- info: 'MathFinLib.abs_knockIn_sub_bgkKnockIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_knockIn_sub_bgkKnockIn_le

/-- info: 'MathFinLib.abs_pathHedgingError_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_pathHedgingError_sub_le

/-- info: 'MathFinLib.abs_sharpeRatio_le_of_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_sharpeRatio_le_of_discountFactor

/-- info: 'MathFinLib.absoluteRiskAversion_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.absoluteRiskAversion_affine

/-- info: 'MathFinLib.absoluteRiskAversion_caraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.absoluteRiskAversion_caraUtility

/-- info: 'MathFinLib.absoluteRiskAversion_crraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.absoluteRiskAversion_crraUtility

/-- info: 'MathFinLib.acceptableUnderUtility_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.acceptableUnderUtility_convex

/-- info: 'MathFinLib.acceptableUnderUtility_exp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.acceptableUnderUtility_exp_iff

/-- info: 'MathFinLib.acceptableUnderUtility_log_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.acceptableUnderUtility_log_convex

/-- info: 'MathFinLib.acceptableUnderUtility_log_iff_kellyGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.acceptableUnderUtility_log_iff_kellyGrowth

/-- info: 'MathFinLib.adaptedDist_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_comm

/-- info: 'MathFinLib.adaptedDist_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_eq_zero_iff

/-- info: 'MathFinLib.adaptedDist_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_ne_top

/-- info: 'MathFinLib.adaptedDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_triangle

/-- info: 'MathFinLib.admissibleGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.admissibleGains

/-- info: 'MathFinLib.ae_exists_contribution_eq_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_exists_contribution_eq_expectedShortfall

/-- info: 'MathFinLib.ae_forall_eq_of_isZakaiSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_forall_eq_of_isZakaiSolution

/-- info: 'MathFinLib.ae_forall_eq_of_predictableTimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_forall_eq_of_predictableTimes

/-- info: 'MathFinLib.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation

/-- info: 'MathFinLib.ae_hasDerivAt_discountedCall_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_hasDerivAt_discountedCall_spot

/-- info: 'MathFinLib.ae_hasSum_covariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_hasSum_covariation

/-- info: 'MathFinLib.ae_le_snellLargestTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_le_snellLargestTime

/-- info: 'MathFinLib.ae_monotone_covariation_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_monotone_covariation_self

/-- info: 'MathFinLib.ae_notMem_Ioo_of_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_notMem_Ioo_of_lattice

/-- info: 'MathFinLib.ae_stochasticExp_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_stochasticExp_ne_zero_iff

/-- info: 'MathFinLib.ae_stochasticExp_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_stochasticExp_pos_iff

/-- info: 'MathFinLib.affineBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.affineBondPrice_solves_pde

/-- info: 'MathFinLib.almgrenChrissPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.almgrenChrissPath

/-- info: 'MathFinLib.almgrenChrissPath_satisfies_EL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.almgrenChrissPath_satisfies_EL

/-- info: 'MathFinLib.americanCallPrice_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.americanCallPrice_eq_binomialPrice

/-- info: 'MathFinLib.americanPrice_call_sub_put_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.americanPrice_call_sub_put_mem_Icc

/-- info: 'MathFinLib.americanPrice_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.americanPrice_eq_snellEnvelope

/-- info: 'MathFinLib.annuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.annuity

/-- info: 'MathFinLib.annuityDue_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.annuityDue_closed_form

/-- info: 'MathFinLib.annuityValue_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.annuityValue_closed_form

/-- info: 'MathFinLib.antitoneOn_piecewiseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.antitoneOn_piecewiseLinear

/-- info: 'MathFinLib.asianGeom_driver_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asianGeom_driver_hasLaw

/-- info: 'MathFinLib.asian_payoff_geom_le_arith_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asian_payoff_geom_le_arith_n

/-- info: 'MathFinLib.asrfQuantile_tendsto_pi_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asrfQuantile_tendsto_pi_one

/-- info: 'MathFinLib.asrfQuantile_tendsto_pi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asrfQuantile_tendsto_pi_zero

/-- info: 'MathFinLib.asrfQuantile_tendsto_rho_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asrfQuantile_tendsto_rho_one_eq

/-- info: 'MathFinLib.asrfQuantile_tendsto_rho_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asrfQuantile_tendsto_rho_one_gt

/-- info: 'MathFinLib.asrfQuantile_tendsto_rho_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asrfQuantile_tendsto_rho_one_lt

/-- info: 'MathFinLib.asrfQuantile_tendsto_rho_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.asrfQuantile_tendsto_rho_zero

/-- info: 'MathFinLib.attainableClaim_characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.attainableClaim_characterization

/-- info: 'MathFinLib.average_eigenvalue_mem_Icc_mpEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.average_eigenvalue_mem_Icc_mpEdges

/-- info: 'MathFinLib.bachelier_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bachelier_call_formula

/-- info: 'MathFinLib.bachelier_spread_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bachelier_spread_call

/-- info: 'MathFinLib.backwardCaplet_black_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.backwardCaplet_black_integral

/-- info: 'MathFinLib.barrierReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.barrierReflection

/-- info: 'MathFinLib.basketMomentMatchPrice_single_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.basketMomentMatchPrice_single_eq_integral

/-- info: 'MathFinLib.bass_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bass_martingale

/-- info: 'MathFinLib.bboB1_eq_Phi_bsd2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bboB1_eq_Phi_bsd2

/-- info: 'MathFinLib.bboDownIn_add_DownOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bboDownIn_add_DownOut

/-- info: 'MathFinLib.bboUpIn_add_UpOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bboUpIn_add_UpOut

/-- info: 'MathFinLib.bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice

/-- info: 'MathFinLib.bermudanPrice_hedgeWithConsumption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice_hedgeWithConsumption

/-- info: 'MathFinLib.bermudanPrice_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice_mono

/-- info: 'MathFinLib.bermudanPrice_snell_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice_snell_minimal

/-- info: 'MathFinLib.betSize_sqrt_mul_zScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.betSize_sqrt_mul_zScore

/-- info: 'MathFinLib.beta_cash_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.beta_cash_mix

/-- info: 'MathFinLib.beta_covariance_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.beta_covariance_finset

/-- info: 'MathFinLib.beta_covariance_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.beta_covariance_two

/-- info: 'MathFinLib.beta_latentMean_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.beta_latentMean_sampleMean

/-- info: 'MathFinLib.beta_singleIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.beta_singleIndex

/-- info: 'MathFinLib.bgkDownOutCall_timeScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bgkDownOutCall_timeScale

/-- info: 'MathFinLib.bgkDownOutCall_zero_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bgkDownOutCall_zero_barrier

/-- info: 'MathFinLib.bgkKnockIn_zero_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bgkKnockIn_zero_barrier

/-- info: 'MathFinLib.binomialExerciseReward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialExerciseReward

/-- info: 'MathFinLib.binomialOptionPriceOnePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialOptionPriceOnePeriod

/-- info: 'MathFinLib.binomialPrice_call_tendsto_bs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_call_tendsto_bs_closed

/-- info: 'MathFinLib.binomialPrice_cash_or_nothing_tendsto_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_cash_or_nothing_tendsto_bs

/-- info: 'MathFinLib.binomialPrice_eq_integral_coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_eq_integral_coinFlipMeasure

/-- info: 'MathFinLib.binomialPrice_le_bermudanPrice_le_americanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_le_bermudanPrice_le_americanPrice

/-- info: 'MathFinLib.binomialPrice_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_replication

/-- info: 'MathFinLib.binomialRN_expectation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialRN_expectation_one

/-- info: 'MathFinLib.binomial_martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_martingale_representation

/-- info: 'MathFinLib.binomial_maximal_distribution_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_maximal_distribution_card

/-- info: 'MathFinLib.binomial_replicatingPortfolio_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_replicatingPortfolio_unique

/-- info: 'MathFinLib.binomial_replication_cost_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_replication_cost_eq_price

/-- info: 'MathFinLib.binomial_replication_cost_eq_pricingKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_replication_cost_eq_pricingKernel

/-- info: 'MathFinLib.binomial_upAndIn_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_upAndIn_reflection

/-- info: 'MathFinLib.bisect_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bisect_tendsto_root

/-- info: 'MathFinLib.bivariateNormalCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bivariateNormalCDF

/-- info: 'MathFinLib.blackCaplet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.blackCaplet

/-- info: 'MathFinLib.blackForm_tendsto_zero_iff_dpl_tendsto_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.blackForm_tendsto_zero_iff_dpl_tendsto_atBot

/-- info: 'MathFinLib.blackLitterman_mean_eq_precision_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.blackLitterman_mean_eq_precision_weighted

/-- info: 'MathFinLib.blackLitterman_var_eq_inv_sum_precision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.blackLitterman_var_eq_inv_sum_precision

/-- info: 'MathFinLib.black_futures_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.black_futures_formula

/-- info: 'MathFinLib.bondPortfolio_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_immunization_first_order

/-- info: 'MathFinLib.bondPortfolio_immunization_second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_immunization_second_order

/-- info: 'MathFinLib.bondPortfolio_single_bond_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_single_bond_conv

/-- info: 'MathFinLib.bondPortfolio_single_bond_dur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_single_bond_dur

/-- info: 'MathFinLib.bondPortfolio_surplus_isLocalMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_surplus_isLocalMin

/-- info: 'MathFinLib.bossuProxy_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bossuProxy_between

/-- info: 'MathFinLib.bossuProxy_eq_add_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bossuProxy_eq_add_gap

/-- info: 'MathFinLib.boundedReplication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.boundedReplication_iff_bounded_changes

/-- info: 'MathFinLib.breedenLitzenberger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.breedenLitzenberger

/-- info: 'MathFinLib.breedenLitzenberger_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.breedenLitzenberger_jumpDiffusion

/-- info: 'MathFinLib.brownian_markov_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.brownian_markov_property

/-- info: 'MathFinLib.bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula

/-- info: 'MathFinLib.bsCallFormula_le_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_le_jumpDiffusion_call

/-- info: 'MathFinLib.bsCallFormula_le_lookbackCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_le_lookbackCall

/-- info: 'MathFinLib.bsCallFormula_lt_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_lt_jumpDiffusion_call

/-- info: 'MathFinLib.bsCallFormula_safeguarded_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_safeguarded_tendsto_root

/-- info: 'MathFinLib.bsCallFormula_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_scale

/-- info: 'MathFinLib.bsCallFormula_strict_gt_immediate_exercise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_strict_gt_immediate_exercise

/-- info: 'MathFinLib.bsCallFormula_timeScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_timeScale

/-- info: 'MathFinLib.bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice

/-- info: 'MathFinLib.bsCallPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_eq_formula

/-- info: 'MathFinLib.bsCallPrice_ge_forward_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_ge_forward_lower_bound

/-- info: 'MathFinLib.bsCallPrice_le_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_le_mertonCallPrice

/-- info: 'MathFinLib.bsCallPrice_le_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_le_spot

/-- info: 'MathFinLib.bsCallPrice_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_nonneg

/-- info: 'MathFinLib.bsCallPrice_satisfies_bs_pde_via_feynmanKac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_satisfies_bs_pde_via_feynmanKac

/-- info: 'MathFinLib.bsCallPrice_zero_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice_zero_tau

/-- info: 'MathFinLib.bsCallPut_boxSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPut_boxSpread

/-- info: 'MathFinLib.bsLogReturn_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsLogReturn_hasLaw

/-- info: 'MathFinLib.bsPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsPutFormula

/-- info: 'MathFinLib.bsPutPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsPutPrice_eq_formula

/-- info: 'MathFinLib.bsPutPrice_le_discounted_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsPutPrice_le_discounted_strike

/-- info: 'MathFinLib.bsSpotPoly_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsSpotPoly_zero_right

/-- info: 'MathFinLib.bs_asset_or_nothing_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_asset_or_nothing_formula

/-- info: 'MathFinLib.bs_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_call_formula

/-- info: 'MathFinLib.bs_cash_or_nothing_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_cash_or_nothing_formula

/-- info: 'MathFinLib.bs_discounted_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_discounted_isEMM

/-- info: 'MathFinLib.bs_discounted_isQMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_discounted_isQMartingale

/-- info: 'MathFinLib.bs_dividends_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_dividends_call_formula

/-- info: 'MathFinLib.bs_pde_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_pde_holds

/-- info: 'MathFinLib.bs_put_call_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_put_call_parity

/-- info: 'MathFinLib.bs_put_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_put_formula

/-- info: 'MathFinLib.bsd1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsd1

/-- info: 'MathFinLib.bsd2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsd2

/-- info: 'MathFinLib.buhlmann_mse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.buhlmann_mse_le

/-- info: 'MathFinLib.cagr_eq_log_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cagr_eq_log_form

/-- info: 'MathFinLib.calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.calendar_free_iff

/-- info: 'MathFinLib.calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators

/-- info: 'MathFinLib.caplet_floorlet_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.caplet_floorlet_parity

/-- info: 'MathFinLib.capm_from_market_equilibrium_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_from_market_equilibrium_covariance

/-- info: 'MathFinLib.capm_from_market_equilibrium_of_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_from_market_equilibrium_of_discountFactor

/-- info: 'MathFinLib.capm_of_affine_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_of_affine_discountFactor

/-- info: 'MathFinLib.capm_of_market_clearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_of_market_clearing

/-- info: 'MathFinLib.carrMadan_log_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.carrMadan_log_spanning

/-- info: 'MathFinLib.carrMadan_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.carrMadan_spanning

/-- info: 'MathFinLib.cast_chainCompleteRat?_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cast_chainCompleteRat?_some

/-- info: 'MathFinLib.cdf_expMeasure_inMDA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cdf_expMeasure_inMDA

/-- info: 'MathFinLib.cdf_le_cdf_iff_integral_monotone_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cdf_le_cdf_iff_integral_monotone_le

/-- info: 'MathFinLib.cdsFairSpreadTV_flat_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cdsFairSpreadTV_flat_eq_iff

/-- info: 'MathFinLib.certaintyEquivalent_caraUtility_eq_neg_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.certaintyEquivalent_caraUtility_eq_neg_entropicRisk

/-- info: 'MathFinLib.certaintyEquivalent_caraUtility_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.certaintyEquivalent_caraUtility_gaussianReal

/-- info: 'MathFinLib.chainComplete_eq_chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chainComplete_eq_chainPrediction

/-- info: 'MathFinLib.chainComplete_eq_of_chainCompleteRat?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chainComplete_eq_of_chainCompleteRat?_eq_some

/-- info: 'MathFinLib.chainLaw_return_eq_one_iff_tsum_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chainLaw_return_eq_one_iff_tsum_eq_top

/-- info: 'MathFinLib.chainLaw_visit_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chainLaw_visit_eq_pow

/-- info: 'MathFinLib.chainPrediction_eq_of_chainCompleteRat?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chainPrediction_eq_of_chainCompleteRat?_eq_some

/-- info: 'MathFinLib.changeOfNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.changeOfNumeraire

/-- info: 'MathFinLib.changeOfNumeraire_numeraireMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.changeOfNumeraire_numeraireMeasure

/-- info: 'MathFinLib.charFun_compoundPoissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.charFun_compoundPoissonMeasure

/-- info: 'MathFinLib.chooser_price_eq_expected_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chooser_price_eq_expected_payoff

/-- info: 'MathFinLib.choquet_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.choquet_add_le

/-- info: 'MathFinLib.cirBondA_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cirBondA_zero

/-- info: 'MathFinLib.cirBondB_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cirBondB_zero

/-- info: 'MathFinLib.cirBondFormula_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cirBondFormula_solves_pde

/-- info: 'MathFinLib.claytonCopulaFun_zero_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.claytonCopulaFun_zero_coord

/-- info: 'MathFinLib.claytonCopula_real_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.claytonCopula_real_Iic

/-- info: 'MathFinLib.clusterLikelihoodRatio_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.clusterLikelihoodRatio_eq_one_iff

/-- info: 'MathFinLib.cml_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cml_equation

/-- info: 'MathFinLib.cml_mean_at_stdev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cml_mean_at_stdev

/-- info: 'MathFinLib.cml_sharpeRatio_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cml_sharpeRatio_invariant

/-- info: 'MathFinLib.cml_weight_recovers_stdev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cml_weight_recovers_stdev

/-- info: 'MathFinLib.cml_weight_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cml_weight_unique

/-- info: 'MathFinLib.coe_vectorItoIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coe_vectorItoIsometryEquiv

/-- info: 'MathFinLib.coeff_bsSpotPoly_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coeff_bsSpotPoly_self

/-- info: 'MathFinLib.coherentRisk_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coherentRisk_isLUB

/-- info: 'MathFinLib.coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coinFlipMeasure

/-- info: 'MathFinLib.compensated_integral_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compensated_integral_isometry

/-- info: 'MathFinLib.compensated_simple_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compensated_simple_isometry

/-- info: 'MathFinLib.completedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.completedMeasure

/-- info: 'MathFinLib.completelyMixable_of_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.completelyMixable_of_symmetric

/-- info: 'MathFinLib.completelyMixable_parallelotope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.completelyMixable_parallelotope

/-- info: 'MathFinLib.completelyMixable_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.completelyMixable_simplex

/-- info: 'MathFinLib.completelyMixable_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.completelyMixable_triangle

/-- info: 'MathFinLib.compoundMass_panjer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundMass_panjer

/-- info: 'MathFinLib.compoundMass_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundMass_poisson

/-- info: 'MathFinLib.compoundPoissonMeasure_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundPoissonMeasure_conv

/-- info: 'MathFinLib.compoundPoisson_mgf_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundPoisson_mgf_of_indepFun

/-- info: 'MathFinLib.condDefault_eq_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condDefault_eq_oneFactorPD

/-- info: 'MathFinLib.condExp_comp_prodMk_of_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_comp_prodMk_of_indep

/-- info: 'MathFinLib.condExp_eq_posteriorMean1d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_eq_posteriorMean1d

/-- info: 'MathFinLib.condExp_exp_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_exp_wienerIntegralLp

/-- info: 'MathFinLib.condExp_intSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_intSum_eq_zero

/-- info: 'MathFinLib.condExp_shift_eq_integral_gaussianLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_shift_eq_integral_gaussianLimit

/-- info: 'MathFinLib.condExp_stoppedValue_le_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_stoppedValue_le_snellEnvelope

/-- info: 'MathFinLib.condMeanLE_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condMeanLE_exp

/-- info: 'MathFinLib.condMeanLE_iff_condExp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condMeanLE_iff_condExp_le

/-- info: 'MathFinLib.condMeanLE_iff_stoppingTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condMeanLE_iff_stoppingTime

/-- info: 'MathFinLib.condMeanLE_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condMeanLE_pow

/-- info: 'MathFinLib.conditionalRewards_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.conditionalRewards_singleton

/-- info: 'MathFinLib.consumptionForwardBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.consumptionForwardBound

/-- info: 'MathFinLib.consumptionForwardBound_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.consumptionForwardBound_additive

/-- info: 'MathFinLib.contDoleansExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.contDoleansExp

/-- info: 'MathFinLib.continuousOn_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.continuousOn_clamp

/-- info: 'MathFinLib.continuousOn_gaussianFactorCopula_real_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.continuousOn_gaussianFactorCopula_real_Iic

/-- info: 'MathFinLib.continuous_jumpDiffusionDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.continuous_jumpDiffusionDensity

/-- info: 'MathFinLib.convertibleBondPrice_eq_bond_add_americanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_eq_bond_add_americanCall

/-- info: 'MathFinLib.convertibleBondPrice_le_bond_add_americanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_le_bond_add_americanCall

/-- info: 'MathFinLib.convertibleBondPrice_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_saddle

/-- info: 'MathFinLib.convertibleGameValue_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleGameValue_optimal

/-- info: 'MathFinLib.convertibleGameValue_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleGameValue_straight

/-- info: 'MathFinLib.convexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_integral_call

/-- info: 'MathFinLib.convexOn_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_jumpDiffusionCallPrice_strike

/-- info: 'MathFinLib.convexOn_piecewiseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_piecewiseLinear

/-- info: 'MathFinLib.convexOrder_iff_callTransform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOrder_iff_callTransform_le

/-- info: 'MathFinLib.convexOrder_iff_exists_martingaleKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOrder_iff_exists_martingaleKernel

/-- info: 'MathFinLib.convexOrder_sum_of_completelyMixable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOrder_sum_of_completelyMixable

/-- info: 'MathFinLib.convexRisk_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexRisk_representation

/-- info: 'MathFinLib.convex_riskRepresentingDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convex_riskRepresentingDensities

/-- info: 'MathFinLib.convex_setOf_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convex_setOf_isEMM

/-- info: 'MathFinLib.copulaOf_comp_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.copulaOf_comp_strictMono

/-- info: 'MathFinLib.copulaOf_eq_gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.copulaOf_eq_gaussianFactorCopula

/-- info: 'MathFinLib.copulaOf_liDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.copulaOf_liDefaultTime

/-- info: 'MathFinLib.corr_exp_stdNormalPair_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.corr_exp_stdNormalPair_bounds

/-- info: 'MathFinLib.corr_lognormal_gaussianCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.corr_lognormal_gaussianCoupling

/-- info: 'MathFinLib.correlation_marshallOlkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.correlation_marshallOlkin

/-- info: 'MathFinLib.covTwo_mulVec_minVarWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covTwo_mulVec_minVarWeightTwo

/-- info: 'MathFinLib.covariance_eq_integral_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_eq_integral_cdf

/-- info: 'MathFinLib.covariance_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_gaussianPair

/-- info: 'MathFinLib.covariance_indicator_default_gaussianThresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_indicator_default_gaussianThresholds

/-- info: 'MathFinLib.covariance_indicator_marshallOlkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_indicator_marshallOlkin

/-- info: 'MathFinLib.covariance_indicator_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_indicator_one_le

/-- info: 'MathFinLib.covariance_latentMean_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_latentMean_sampleMean

/-- info: 'MathFinLib.covariance_latentMean_shock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_latentMean_shock

/-- info: 'MathFinLib.covariance_le_covariance_of_cdf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_le_covariance_of_cdf_le

/-- info: 'MathFinLib.covariance_le_sqrt_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_le_sqrt_mul_sqrt

/-- info: 'MathFinLib.covariance_marshallOlkin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_marshallOlkin

/-- info: 'MathFinLib.covariance_minVarWeightTwo_eq_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_minVarWeightTwo_eq_variance

/-- info: 'MathFinLib.covariance_rollPriceChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_rollPriceChange

/-- info: 'MathFinLib.covariance_shock_shock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_shock_shock

/-- info: 'MathFinLib.covered_eq_uncovered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covered_eq_uncovered_interest_parity

/-- info: 'MathFinLib.covered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covered_interest_parity

/-- info: 'MathFinLib.cramerLundberg_ruin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cramerLundberg_ruin_le

/-- info: 'MathFinLib.creditOnePeriodPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.creditOnePeriodPrice_eq

/-- info: 'MathFinLib.creditSpread_eq_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.creditSpread_eq_hazard

/-- info: 'MathFinLib.creditSpread_eq_time_avg_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.creditSpread_eq_time_avg_hazard

/-- info: 'MathFinLib.crrProb_tendsto_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crrProb_tendsto_half

/-- info: 'MathFinLib.crrRowLaw_moments_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crrRowLaw_moments_tendsto

/-- info: 'MathFinLib.crrUpProb_mul_up_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crrUpProb_mul_up_add

/-- info: 'MathFinLib.crr_americanCall_tendsto_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crr_americanCall_tendsto_bs

/-- info: 'MathFinLib.crr_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crr_calibration

/-- info: 'MathFinLib.crr_drift_limit_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crr_drift_limit_n

/-- info: 'MathFinLib.crr_tendsto_gaussian_inDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crr_tendsto_gaussian_inDistribution

/-- info: 'MathFinLib.crr_variance_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crr_variance_limit

/-- info: 'MathFinLib.crraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crraUtility

/-- info: 'MathFinLib.cumHazard_piecewise_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cumHazard_piecewise_const

/-- info: 'MathFinLib.defaultCorrelation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.defaultCorrelation_eq

/-- info: 'MathFinLib.delbaen_density_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.delbaen_density_representation

/-- info: 'MathFinLib.density_of_isZakaiSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.density_of_isZakaiSolution

/-- info: 'MathFinLib.deriv_bsDivStraddle_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.deriv_bsDivStraddle_eq_zero_iff

/-- info: 'MathFinLib.det_condition_of_covariance_eq_correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.det_condition_of_covariance_eq_correlationTriple

/-- info: 'MathFinLib.differentiableAt_integral_call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.differentiableAt_integral_call_iff

/-- info: 'MathFinLib.differentiableAt_jumpDiffusionCallPrice_strike_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.differentiableAt_jumpDiffusionCallPrice_strike_iff

/-- info: 'MathFinLib.discountedCallBrownian_heat_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedCallBrownian_heat_equation

/-- info: 'MathFinLib.discountedGBM_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedGBM_isEMM

/-- info: 'MathFinLib.discountedGBM_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedGBM_isMartingale

/-- info: 'MathFinLib.discountedGBM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedGBM_noArbitrageSimple

/-- info: 'MathFinLib.discountedSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedSpot

/-- info: 'MathFinLib.discounted_bermudanPrice_supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_bermudanPrice_supermartingale

/-- info: 'MathFinLib.discounted_intrinsic_le_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_intrinsic_le_bermudanPrice

/-- info: 'MathFinLib.discounted_isEMM_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_isEMM_of_novikov

/-- info: 'MathFinLib.discrete_cubing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discrete_cubing_identity

/-- info: 'MathFinLib.doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.doob_decomposition

/-- info: 'MathFinLib.dotProduct_mulVec_const_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_const_of_diag

/-- info: 'MathFinLib.dotProduct_mulVec_correlationTriple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_correlationTriple_iff

/-- info: 'MathFinLib.dotProduct_mulVec_covTwo_hedge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covTwo_hedge_min

/-- info: 'MathFinLib.dotProduct_mulVec_covTwo_hedge_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covTwo_hedge_min_eq

/-- info: 'MathFinLib.dotProduct_mulVec_covariance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covariance_nonneg

/-- info: 'MathFinLib.dotProduct_mulVec_equicorrelation_equal_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_equicorrelation_equal_weights

/-- info: 'MathFinLib.dotProduct_mulVec_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_le_of_lagrangian_FOC

/-- info: 'MathFinLib.dotProduct_mulVec_of_offDiag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_of_offDiag_eq_zero

/-- info: 'MathFinLib.downsideMetrics_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.downsideMetrics_bundle

/-- info: 'MathFinLib.dynamicSuperhedgingPrice_isLUB_emmPriceRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dynamicSuperhedgingPrice_isLUB_emmPriceRange

/-- info: 'MathFinLib.effNotionalIR_eq_sqrt_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.effNotionalIR_eq_sqrt_variance

/-- info: 'MathFinLib.effNotionalIR_le_abs_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.effNotionalIR_le_abs_add

/-- info: 'MathFinLib.effNotionalIR_radicand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.effNotionalIR_radicand_nonneg

/-- info: 'MathFinLib.emmPriceRange_eq_Ioo_of_not_predictablyReplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.emmPriceRange_eq_Ioo_of_not_predictablyReplicates

/-- info: 'MathFinLib.emm_le_superReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.emm_le_superReplication

/-- info: 'MathFinLib.encard_support_map_le_of_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.encard_support_map_le_of_existsUnique_isEMM

/-- info: 'MathFinLib.entropicHedgeDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropicHedgeDomain

/-- info: 'MathFinLib.entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropicRisk

/-- info: 'MathFinLib.entropicRisk_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropicRisk_gaussianReal

/-- info: 'MathFinLib.entropicRisk_neg_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropicRisk_neg_gaussianReal

/-- info: 'MathFinLib.entropicRisk_sub_dual_eq_klDiv_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropicRisk_sub_dual_eq_klDiv_tilted

/-- info: 'MathFinLib.eqOn_of_executionCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eqOn_of_executionCost_le

/-- info: 'MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp

/-- info: 'MathFinLib.eq_bivariateNormalLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_bivariateNormalLaw

/-- info: 'MathFinLib.eq_centringWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_centringWeight

/-- info: 'MathFinLib.eq_copulaOf_of_measureReal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_copulaOf_of_measureReal_le

/-- info: 'MathFinLib.eq_exponentialSellerPrice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_exponentialSellerPrice_iff

/-- info: 'MathFinLib.eq_exponentialSellerPrice_iff_semistatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_exponentialSellerPrice_iff_semistatic

/-- info: 'MathFinLib.eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog

/-- info: 'MathFinLib.eq_mul_stochasticExp_stochasticLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_mul_stochasticExp_stochasticLog

/-- info: 'MathFinLib.eq_of_isMaxOn_expectedUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_of_isMaxOn_expectedUtility

/-- info: 'MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv

/-- info: 'MathFinLib.erf_add_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.erf_add_erfc

/-- info: 'MathFinLib.erf_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.erf_eq_integral

/-- info: 'MathFinLib.erf_erfinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.erf_erfinv

/-- info: 'MathFinLib.erfinv_erf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.erfinv_erf

/-- info: 'MathFinLib.essSupLoss_isCoherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.essSupLoss_isCoherent

/-- info: 'MathFinLib.eulerGbmStep_mean_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eulerGbmStep_mean_le_exact

/-- info: 'MathFinLib.eulerGbmStep_variance_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eulerGbmStep_variance_le_exact

/-- info: 'MathFinLib.eventually_completelyMixable_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eventually_completelyMixable_of_absolutelyContinuous

/-- info: 'MathFinLib.exchangeOption_numeraire_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exchangeOption_numeraire_price

/-- info: 'MathFinLib.executionCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.executionCost

/-- info: 'MathFinLib.executionPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.executionPath

/-- info: 'MathFinLib.executionPath_mem_executionPaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.executionPath_mem_executionPaths

/-- info: 'MathFinLib.executionPaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.executionPaths

/-- info: 'MathFinLib.existsUnique_cml_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_cml_mix

/-- info: 'MathFinLib.existsUnique_discount_of_couponBonds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_discount_of_couponBonds

/-- info: 'MathFinLib.existsUnique_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_esscher

/-- info: 'MathFinLib.existsUnique_expectileGap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_expectileGap_eq_zero

/-- info: 'MathFinLib.existsUnique_fxDelta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_fxDelta_eq

/-- info: 'MathFinLib.existsUnique_isEMM_horizonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isEMM_horizonSpot

/-- info: 'MathFinLib.existsUnique_isMaxOn_logUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isMaxOn_logUtility

/-- info: 'MathFinLib.existsUnique_isMinEntropy_finiteEntropyMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isMinEntropy_finiteEntropyMartingaleLaws

/-- info: 'MathFinLib.existsUnique_isMinEntropy_of_isEntropyClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isMinEntropy_of_isEntropyClosed

/-- info: 'MathFinLib.existsUnique_isRiskParity_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isRiskParity_budget

/-- info: 'MathFinLib.existsUnique_isVarianceOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isVarianceOptimal

/-- info: 'MathFinLib.existsUnique_localMartingaleLaw_iff_exists_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_localMartingaleLaw_iff_exists_extreme

/-- info: 'MathFinLib.existsUnique_logOptimal_portfolioPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_logOptimal_portfolioPayoff

/-- info: 'MathFinLib.existsUnique_max_caraUtility_wealth_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_max_caraUtility_wealth_of_finite

/-- info: 'MathFinLib.existsUnique_minimumEntropyPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_minimumEntropyPricingMeasure_of_finite

/-- info: 'MathFinLib.existsUnique_root_Ioo_of_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_root_Ioo_of_strictMonoOn

/-- info: 'MathFinLib.existsUnique_strike_fxPremiumIncludedDelta_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_strike_fxPremiumIncludedDelta_put

/-- info: 'MathFinLib.existsUnique_sum_itoIntegral_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_sum_itoIntegral_representation

/-- info: 'MathFinLib.existsUnique_trim_martingaleLaw_iff_countable_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_martingaleLaw_iff_countable_cover

/-- info: 'MathFinLib.existsUnique_trim_martingaleLaw_iff_nonzero_volatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_martingaleLaw_iff_nonzero_volatility

/-- info: 'MathFinLib.existsUnique_trim_martingaleLaw_iff_replicating_portfolios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_martingaleLaw_iff_replicating_portfolios

/-- info: 'MathFinLib.existsUnique_trim_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_pricingLaw

/-- info: 'MathFinLib.existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral

/-- info: 'MathFinLib.exists_admissibleGain_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_admissibleGain_iff_bounded_changes

/-- info: 'MathFinLib.exists_admissible_impliedCorrelation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_admissible_impliedCorrelation_iff

/-- info: 'MathFinLib.exists_antitone_essSupLoss_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_antitone_essSupLoss_eq_one

/-- info: 'MathFinLib.exists_antitone_events_of_atomless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_antitone_events_of_atomless

/-- info: 'MathFinLib.exists_brownian_replication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_brownian_replication_iff_bounded_changes

/-- info: 'MathFinLib.exists_brownian_variance_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_brownian_variance_optimal

/-- info: 'MathFinLib.exists_call_esscher_ne_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_call_esscher_ne_merton

/-- info: 'MathFinLib.exists_cdsFlatPair_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_cdsFlatPair_distinct

/-- info: 'MathFinLib.exists_condExp_stoppedValue_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_condExp_stoppedValue_eq_snellEnvelope

/-- info: 'MathFinLib.exists_correlation_of_sq_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_correlation_of_sq_sum_eq

/-- info: 'MathFinLib.exists_dynamicSuperhedge_at_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_dynamicSuperhedge_at_price

/-- info: 'MathFinLib.exists_eq_integral_of_isLocalMartingale_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_eq_integral_of_isLocalMartingale_of_continuous

/-- info: 'MathFinLib.exists_eq_stochasticExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_eq_stochasticExp

/-- info: 'MathFinLib.exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises

/-- info: 'MathFinLib.exists_forall_isVarianceOptimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_forall_isVarianceOptimal_iff

/-- info: 'MathFinLib.exists_gaussian_uncorrelated_not_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_gaussian_uncorrelated_not_indepFun

/-- info: 'MathFinLib.exists_gradient_map_convexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_gradient_map_convexOrder

/-- info: 'MathFinLib.exists_hasEMMMultiState_of_isLocalMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_hasEMMMultiState_of_isLocalMaxOn

/-- info: 'MathFinLib.exists_impliedVol_gt_of_bsCallFormula_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_impliedVol_gt_of_bsCallFormula_lt

/-- info: 'MathFinLib.exists_impliedVol_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_impliedVol_of_lt

/-- info: 'MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne

/-- info: 'MathFinLib.exists_integral_contDoleansExp_eq_one_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_integral_contDoleansExp_eq_one_of_novikov

/-- info: 'MathFinLib.exists_isArrivalCount_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isArrivalCount_iff

/-- info: 'MathFinLib.exists_isCopula_fgm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isCopula_fgm_iff

/-- info: 'MathFinLib.exists_isCopula_measureReal_le_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isCopula_measureReal_le_eq

/-- info: 'MathFinLib.exists_isDensityProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isDensityProcess

/-- info: 'MathFinLib.exists_isEMM_of_dynamicLogOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEMM_of_dynamicLogOptimal

/-- info: 'MathFinLib.exists_isEMM_of_onePeriodDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEMM_of_onePeriodDensities

/-- info: 'MathFinLib.exists_isEntropyFit_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEntropyFit_tendsto

/-- info: 'MathFinLib.exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one

/-- info: 'MathFinLib.exists_isIncreasingProcess_covariation_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isIncreasingProcess_covariation_self

/-- info: 'MathFinLib.exists_isIntegralOperator_covariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isIntegralOperator_covariation

/-- info: 'MathFinLib.exists_isIntegralOperator_covariationContinuousPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isIntegralOperator_covariationContinuousPart

/-- info: 'MathFinLib.exists_isIntegralOperator_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isIntegralOperator_jumpDiffusion

/-- info: 'MathFinLib.exists_isIntegrator_tendstoEmery_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isIntegrator_tendstoEmery_of_cauchy

/-- info: 'MathFinLib.exists_isItoLevyProcess_poissonRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isItoLevyProcess_poissonRandomMeasure

/-- info: 'MathFinLib.exists_isKunitaWatanabeDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isKunitaWatanabeDecomposition

/-- info: 'MathFinLib.exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop

/-- info: 'MathFinLib.exists_isLocalBracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLocalBracket

/-- info: 'MathFinLib.exists_isLocalMartingale_localItoMod_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLocalMartingale_localItoMod_ae_eq

/-- info: 'MathFinLib.exists_isLundbergAdjustmentCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLundbergAdjustmentCoefficient

/-- info: 'MathFinLib.exists_isMaxOn_expectedUtility_of_inada' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_expectedUtility_of_inada

/-- info: 'MathFinLib.exists_isMaxOn_expectedUtility_of_infinite_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_expectedUtility_of_infinite_slope

/-- info: 'MathFinLib.exists_isMaxOn_expectedUtility_of_tendsto_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_expectedUtility_of_tendsto_atBot

/-- info: 'MathFinLib.exists_isMaxOn_sqrtUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_sqrtUtility

/-- info: 'MathFinLib.exists_isMinOn_entropicHedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMinOn_entropicHedge

/-- info: 'MathFinLib.exists_isMinOn_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMinOn_variance

/-- info: 'MathFinLib.exists_isPoissonRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPoissonRandomMeasure

/-- info: 'MathFinLib.exists_isPredictableBracket_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPredictableBracket_self_iff

/-- info: 'MathFinLib.exists_isPredictableLProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPredictableLProjection

/-- info: 'MathFinLib.exists_isPredictableTime_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPredictableTime_section

/-- info: 'MathFinLib.exists_isSelfFinancingPortfolio_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSelfFinancingPortfolio_of_integrable

/-- info: 'MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws

/-- info: 'MathFinLib.exists_isSemimartingaleEquationSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSemimartingaleEquationSolution

/-- info: 'MathFinLib.exists_isSigmaMartingale_not_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSigmaMartingale_not_isLocalMartingale

/-- info: 'MathFinLib.exists_isSnellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSnellEnvelope

/-- info: 'MathFinLib.exists_isSnellEnvelope_of_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSnellEnvelope_of_measure

/-- info: 'MathFinLib.exists_isTransportPlan_compProd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isTransportPlan_compProd_eq

/-- info: 'MathFinLib.exists_isVectorIntegral_martingale_min_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isVectorIntegral_martingale_min_of_tendsto

/-- info: 'MathFinLib.exists_isVectorIntegral_tendsto_of_tendstoEmery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isVectorIntegral_tendsto_of_tendstoEmery

/-- info: 'MathFinLib.exists_isometry_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isometry_measure

/-- info: 'MathFinLib.exists_jumpDiffusionDrivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_jumpDiffusionDrivers

/-- info: 'MathFinLib.exists_jumpDiffusionProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_jumpDiffusionProcess

/-- info: 'MathFinLib.exists_le_add_admissibleGain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_le_add_admissibleGain_iff

/-- info: 'MathFinLib.exists_le_add_admissibleGain_iff_sigmaMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_le_add_admissibleGain_iff_sigmaMartingaleLaws

/-- info: 'MathFinLib.exists_least_superhedgingCapital' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_least_superhedgingCapital

/-- info: 'MathFinLib.exists_lintegral_enorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_lintegral_enorm_sub_le

/-- info: 'MathFinLib.exists_market_of_isArbitrageFreeQuotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_market_of_isArbitrageFreeQuotes

/-- info: 'MathFinLib.exists_market_of_isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_market_of_isNormalizedCallPrice

/-- info: 'MathFinLib.exists_martingaleKernel_iff_callTransform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_martingaleKernel_iff_callTransform_le

/-- info: 'MathFinLib.exists_martingale_laws_of_not_replicated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_martingale_laws_of_not_replicated

/-- info: 'MathFinLib.exists_meanVariance_clearing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_meanVariance_clearing_iff

/-- info: 'MathFinLib.exists_mem_closedSuperjet_of_isLocalMaxOn_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_closedSuperjet_of_isLocalMaxOn_sum

/-- info: 'MathFinLib.exists_mem_sigmaMartingaleLaws_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_sigmaMartingaleLaws_near

/-- info: 'MathFinLib.exists_mem_valuedIn_range_integral_eq_stoppingValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_valuedIn_range_integral_eq_stoppingValue

/-- info: 'MathFinLib.exists_not_convexOrder_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_not_convexOrder_sum

/-- info: 'MathFinLib.exists_not_piterbargFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_not_piterbargFormula

/-- info: 'MathFinLib.exists_not_piterbargFormula_of_not_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_not_piterbargFormula_of_not_hasNoSharpRises

/-- info: 'MathFinLib.exists_optimal_localizedGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_optimal_localizedGain

/-- info: 'MathFinLib.exists_optionalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_optionalDecomposition

/-- info: 'MathFinLib.exists_poissonRandomMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_poissonRandomMeasure

/-- info: 'MathFinLib.exists_pos_price_le_superReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_price_le_superReplication

/-- info: 'MathFinLib.exists_pos_separating_of_cone_disjoint_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_separating_of_cone_disjoint_simplex

/-- info: 'MathFinLib.exists_premia_of_exactFactorNoArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_premia_of_exactFactorNoArbitrage

/-- info: 'MathFinLib.exists_premia_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_premia_of_isPricingMeasure

/-- info: 'MathFinLib.exists_primaryExcessCorrelation_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_primaryExcessCorrelation_not_monotone

/-- info: 'MathFinLib.exists_quotedSuperhedge_at_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_quotedSuperhedge_at_price

/-- info: 'MathFinLib.exists_replicating_holdings_ae_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicating_holdings_ae_unique

/-- info: 'MathFinLib.exists_replicating_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicating_strategy

/-- info: 'MathFinLib.exists_shadowPrice_of_qualification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_shadowPrice_of_qualification

/-- info: 'MathFinLib.exists_superhedge_iff_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_superhedge_iff_integrable

/-- info: 'MathFinLib.exists_systemicRiskSet_pair_mixture_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_systemicRiskSet_pair_mixture_ne

/-- info: 'MathFinLib.exists_tendsto_exponentialIndifferencePrices_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_tendsto_exponentialIndifferencePrices_zero

/-- info: 'MathFinLib.exists_two_strikes_fxPremiumIncludedDelta_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_two_strikes_fxPremiumIncludedDelta_call

/-- info: 'MathFinLib.exists_unhedgeable_claim_of_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_unhedgeable_claim_of_not_covered

/-- info: 'MathFinLib.exists_unique_isStochasticDifferentialUtility_jointNatFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_unique_isStochasticDifferentialUtility_jointNatFiltration

/-- info: 'MathFinLib.exists_universallyMeasurable_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_universallyMeasurable_section

/-- info: 'MathFinLib.exists_varianceOptimal_isLeast_brownian_price_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_varianceOptimal_isLeast_brownian_price_bound

/-- info: 'MathFinLib.expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall

/-- info: 'MathFinLib.expectedShortfall_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_add_le

/-- info: 'MathFinLib.expectedShortfall_add_of_covariance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_add_of_covariance_eq

/-- info: 'MathFinLib.expectedShortfall_affine_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_affine_of_hasGaussianLaw

/-- info: 'MathFinLib.expectedShortfall_compoundPoisson_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_compoundPoisson_eq

/-- info: 'MathFinLib.expectedShortfall_eq_acerbiTasche' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_eq_acerbiTasche

/-- info: 'MathFinLib.expectedShortfall_eq_setIntegral_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_eq_setIntegral_tail

/-- info: 'MathFinLib.expectedShortfall_hasFatouProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_hasFatouProperty

/-- info: 'MathFinLib.expectedShortfall_isCoherentRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_isCoherentRiskMeasure

/-- info: 'MathFinLib.expectedShortfall_isLUB_representingSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_isLUB_representingSet

/-- info: 'MathFinLib.expectedShortfall_le_of_convexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_le_of_convexOrder

/-- info: 'MathFinLib.expectedShortfall_mono_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_mono_level

/-- info: 'MathFinLib.expectedShortfall_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasGaussianLaw

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_expMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_expMeasure

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_lomaxMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_lomaxMeasure

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_stdNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_stdNormal

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_studentT

/-- info: 'MathFinLib.expectedShortfall_sub_valueAtRisk_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_sub_valueAtRisk_of_hasGaussianLaw

/-- info: 'MathFinLib.expectedShortfall_two_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_two_halves

/-- info: 'MathFinLib.expectedShortfall_two_halves_lt_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_two_halves_lt_one_bond

/-- info: 'MathFinLib.expectedSpot_eq_carryForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_eq_carryForward

/-- info: 'MathFinLib.expectedSpot_eq_futures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_eq_futures

/-- info: 'MathFinLib.expectedSpot_eq_fxForward_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_eq_fxForward_iff

/-- info: 'MathFinLib.expectedSpot_lt_fxForward_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_lt_fxForward_iff

/-- info: 'MathFinLib.expectedUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility

/-- info: 'MathFinLib.expectedUtility_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility_eq_integral

/-- info: 'MathFinLib.expectedUtility_le_of_firstOrderDominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility_le_of_firstOrderDominates

/-- info: 'MathFinLib.expectedUtility_le_of_secondOrderDominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility_le_of_secondOrderDominates

/-- info: 'MathFinLib.expectedUtility_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility_mix

/-- info: 'MathFinLib.expected_terminal_eq_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expected_terminal_eq_forward

/-- info: 'MathFinLib.expectileGap_expectile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectileGap_expectile

/-- info: 'MathFinLib.expectile_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectile_add_const

/-- info: 'MathFinLib.expectile_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectile_const_mul

/-- info: 'MathFinLib.expectile_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectile_half

/-- info: 'MathFinLib.expectile_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectile_mono

/-- info: 'MathFinLib.exponentialBuyerPrice_le_price_le_exponentialSellerPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialBuyerPrice_le_price_le_exponentialSellerPrice

/-- info: 'MathFinLib.exponentialHedge_duality_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_of_finite

/-- info: 'MathFinLib.exponentialHedge_duality_of_tilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_of_tilt

/-- info: 'MathFinLib.exponentialHedge_duality_tradedGains_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_tradedGains_of_finite

/-- info: 'MathFinLib.exponentialHedge_duality_tradedGains_of_isMinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_tradedGains_of_isMinOn

/-- info: 'MathFinLib.exponentialIndifferencePrices_of_mem_wealthsFromGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialIndifferencePrices_of_mem_wealthsFromGains

/-- info: 'MathFinLib.exponentialSellerPrice_isGreatest_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialSellerPrice_isGreatest_calibrated

/-- info: 'MathFinLib.exponentialSellerPrice_le_superhedgingPriceForGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialSellerPrice_le_superhedgingPriceForGains

/-- info: 'MathFinLib.exponentialSellerPrice_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialSellerPrice_smul

/-- info: 'MathFinLib.fatouClosure_sub_const_iff_le_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fatouClosure_sub_const_iff_le_calibrated

/-- info: 'MathFinLib.fdExplicitStep_eq_integral_trinomialLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fdExplicitStep_eq_integral_trinomialLaw

/-- info: 'MathFinLib.feynmanKacValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.feynmanKacValue

/-- info: 'MathFinLib.finiteEntropyCalibratedMartingaleMeasures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finiteEntropyCalibratedMartingaleMeasures

/-- info: 'MathFinLib.finiteEntropyPricingMeasuresForGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finiteEntropyPricingMeasuresForGains

/-- info: 'MathFinLib.finiteExpectedReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finiteExpectedReturn

/-- info: 'MathFinLib.finite_coherentRisk_hasFatouProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finite_coherentRisk_hasFatouProperty

/-- info: 'MathFinLib.finite_riskDensity_expectations_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finite_riskDensity_expectations_eq

/-- info: 'MathFinLib.firstToDefault_spread_eq_sum_hazards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.firstToDefault_spread_eq_sum_hazards

/-- info: 'MathFinLib.firstToDefault_survivalFromIntensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.firstToDefault_survivalFromIntensity

/-- info: 'MathFinLib.flipFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.flipFiltration

/-- info: 'MathFinLib.forall_integral_le_separatingLaws_iff_sigmaMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_integral_le_separatingLaws_iff_sigmaMartingaleLaws

/-- info: 'MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.forall_piterbargFormula_iff_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_piterbargFormula_iff_hasNoSharpRises

/-- info: 'MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.forall_tailExpMomentIndex_eq_expMomentIndex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_tailExpMomentIndex_eq_expMomentIndex_iff

/-- info: 'MathFinLib.forall_trim_eq_iff_forall_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_trim_eq_iff_forall_isLocalMartingale

/-- info: 'MathFinLib.forceOfMortality_eq_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forceOfMortality_eq_hazard

/-- info: 'MathFinLib.forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forwardMeasure

/-- info: 'MathFinLib.forwardMeasure_bs_expected_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forwardMeasure_bs_expected_terminal

/-- info: 'MathFinLib.forward_price_discreteDividends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forward_price_discreteDividends

/-- info: 'MathFinLib.forward_price_eq_spot_div_discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forward_price_eq_spot_div_discount

/-- info: 'MathFinLib.fraValue_zcbPrice_eq_discount_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fraValue_zcbPrice_eq_discount_difference

/-- info: 'MathFinLib.fraValue_zcbPrice_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fraValue_zcbPrice_eq_zero_iff

/-- info: 'MathFinLib.frequently_exp_le_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.frequently_exp_le_integral_call

/-- info: 'MathFinLib.ftap_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ftap_discrete

/-- info: 'MathFinLib.ftap_finite_quotedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ftap_finite_quotedGains

/-- info: 'MathFinLib.ftap_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ftap_two

/-- info: 'MathFinLib.futures_repriced_by_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.futures_repriced_by_forwardMeasure

/-- info: 'MathFinLib.fxAtmStrike_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxAtmStrike_delta

/-- info: 'MathFinLib.fxCallWingVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxCallWingVol_eq

/-- info: 'MathFinLib.fxDeltaStrike_call_add_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxDeltaStrike_call_add_put

/-- info: 'MathFinLib.fxDeltaStrike_call_gt_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxDeltaStrike_call_gt_atm

/-- info: 'MathFinLib.fxForwardPoint_delta_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForwardPoint_delta_gt_half

/-- info: 'MathFinLib.fxForward_backwardation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_backwardation_iff

/-- info: 'MathFinLib.fxForward_basis_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_basis_tendsto_zero

/-- info: 'MathFinLib.fxForward_basis_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_basis_zero

/-- info: 'MathFinLib.fxForward_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_const_iff

/-- info: 'MathFinLib.fxForward_contango_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_contango_iff

/-- info: 'MathFinLib.fxForward_eq_spot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_eq_spot_iff

/-- info: 'MathFinLib.fxForward_lt_expectedSpot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_lt_expectedSpot_iff

/-- info: 'MathFinLib.fxForward_strictAnti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_strictAnti_iff

/-- info: 'MathFinLib.fxForward_strictMono_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_strictMono_iff

/-- info: 'MathFinLib.fxPremiumIncludedDelta_bsDivCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPremiumIncludedDelta_bsDivCallPrice

/-- info: 'MathFinLib.fxPremiumIncludedDelta_bsDivPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPremiumIncludedDelta_bsDivPutPrice

/-- info: 'MathFinLib.fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff

/-- info: 'MathFinLib.fxPutWingVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPutWingVol_eq

/-- info: 'MathFinLib.fxRiskReversal_eq_zero_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxRiskReversal_eq_zero_of_even

/-- info: 'MathFinLib.fxRiskReversal_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxRiskReversal_mirror

/-- info: 'MathFinLib.fxSmileButterfly_eq_sub_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxSmileButterfly_eq_sub_of_even

/-- info: 'MathFinLib.fxSmileButterfly_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxSmileButterfly_mirror

/-- info: 'MathFinLib.fxSmileButterfly_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxSmileButterfly_nonneg_iff

/-- info: 'MathFinLib.fxWingVols_eq_of_quotes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxWingVols_eq_of_quotes_eq

/-- info: 'MathFinLib.gainToPain_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gainToPain_nonneg

/-- info: 'MathFinLib.gaussianCVaR_isLeast_ruObjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianCVaR_isLeast_ruObjective

/-- info: 'MathFinLib.gaussianCVaR_sd_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianCVaR_sd_add_le

/-- info: 'MathFinLib.gaussianCVaR_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianCVaR_subadditive

/-- info: 'MathFinLib.gaussianReal_tilted_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianReal_tilted_const_mul

/-- info: 'MathFinLib.gaussianTilt_exercise_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianTilt_exercise_probability

/-- info: 'MathFinLib.gaussianVaR_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianVaR_subadditive

/-- info: 'MathFinLib.gbmValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gbmValue

/-- info: 'MathFinLib.geomAsianN_bsCallPrice_le_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.geomAsianN_bsCallPrice_le_arith

/-- info: 'MathFinLib.geomAsianN_call_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.geomAsianN_call_price

/-- info: 'MathFinLib.geomAsianN_driver_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.geomAsianN_driver_hasLaw

/-- info: 'MathFinLib.gevCDF_max_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gevCDF_max_stable

/-- info: 'MathFinLib.girsanov_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.girsanov_of_novikov

/-- info: 'MathFinLib.gompertz_cumulative_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gompertz_cumulative_force

/-- info: 'MathFinLib.gpdCDF_inMDA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gpdCDF_inMDA

/-- info: 'MathFinLib.gsDividendSensitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsDividendSensitivity

/-- info: 'MathFinLib.gsrBondPrice_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsrBondPrice_condExp

/-- info: 'MathFinLib.gsrBondPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsrBondPrice_eq

/-- info: 'MathFinLib.gsrShortRateN_hasLaw_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsrShortRateN_hasLaw_forwardMeasure

/-- info: 'MathFinLib.hasDerivAt_S_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_S_deriv_bsCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bachelierV_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bachelierV_S

/-- info: 'MathFinLib.hasDerivAt_bachelierV_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bachelierV_T

/-- info: 'MathFinLib.hasDerivAt_bachelierV_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bachelierV_sigma

/-- info: 'MathFinLib.hasDerivAt_black76CallPrice_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallPrice_F

/-- info: 'MathFinLib.hasDerivAt_black76CallPrice_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallPrice_T

/-- info: 'MathFinLib.hasDerivAt_black76CallPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallPrice_r

/-- info: 'MathFinLib.hasDerivAt_black76CallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_black76CallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallPrice_spot

/-- info: 'MathFinLib.hasDerivAt_bondPortfolioDur_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bondPortfolioDur_r

/-- info: 'MathFinLib.hasDerivAt_bondPortfolioValue_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bondPortfolioValue_r

/-- info: 'MathFinLib.hasDerivAt_bsAssetDigitalPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsAssetDigitalPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsAssetDigitalPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsAssetDigitalPrice_r

/-- info: 'MathFinLib.hasDerivAt_bsAssetDigitalPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsAssetDigitalPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bsAssetDigitalPrice_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsAssetDigitalPrice_tau

/-- info: 'MathFinLib.hasDerivAt_bsCallFormula_sub_bsVega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallFormula_sub_bsVega

/-- info: 'MathFinLib.hasDerivAt_bsCallPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallPrice_K

/-- info: 'MathFinLib.hasDerivAt_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsCallPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallPrice_r

/-- info: 'MathFinLib.hasDerivAt_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bsCallPrice_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallPrice_t

/-- info: 'MathFinLib.hasDerivAt_bsCashDigitalPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCashDigitalPrice_K

/-- info: 'MathFinLib.hasDerivAt_bsCashDigitalPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCashDigitalPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsCashDigitalPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCashDigitalPrice_r

/-- info: 'MathFinLib.hasDerivAt_bsCashDigitalPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCashDigitalPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bsCashDigitalPrice_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCashDigitalPrice_tau

/-- info: 'MathFinLib.hasDerivAt_bsDivCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsDivCallPrice_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivCallPrice_q

/-- info: 'MathFinLib.hasDerivAt_bsDivCallPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivCallPrice_r

/-- info: 'MathFinLib.hasDerivAt_bsDivCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bsDivCallPrice_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivCallPrice_tau

/-- info: 'MathFinLib.hasDerivAt_bsDivPutPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsPutPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsPutPrice_K

/-- info: 'MathFinLib.hasDerivAt_bsPutPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsPutPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsPutPrice_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsPutPrice_r

/-- info: 'MathFinLib.hasDerivAt_bsPutPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsPutPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bsPutPrice_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsPutPrice_tau

/-- info: 'MathFinLib.hasDerivAt_bsd1_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsd1_K

/-- info: 'MathFinLib.hasDerivAt_bsd2_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsd2_K

/-- info: 'MathFinLib.hasDerivAt_cirBondA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_cirBondA

/-- info: 'MathFinLib.hasDerivAt_cirBondB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_cirBondB

/-- info: 'MathFinLib.hasDerivAt_crraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_crraUtility

/-- info: 'MathFinLib.hasDerivAt_deriv_bachelierV_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bachelierV_S

/-- info: 'MathFinLib.hasDerivAt_deriv_black76CallPrice_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_black76CallPrice_F

/-- info: 'MathFinLib.hasDerivAt_deriv_bondPortfolioValue_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bondPortfolioValue_r

/-- info: 'MathFinLib.hasDerivAt_deriv_bsAssetDigitalPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsAssetDigitalPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_bsCallPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsCallPrice_K

/-- info: 'MathFinLib.hasDerivAt_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_deriv_bsCashDigitalPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsCashDigitalPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_bsDivCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsDivCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_bsPutPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsPutPrice_K

/-- info: 'MathFinLib.hasDerivAt_deriv_bsPutPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsPutPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_deriv_black76CallPrice_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_deriv_black76CallPrice_F

/-- info: 'MathFinLib.hasDerivAt_deriv_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_deriv_bsCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_deriv_bsCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_deriv_mertonCallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_mertonCallPrice_spot

/-- info: 'MathFinLib.hasDerivAt_deriv_mertonCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_mertonCallPrice_strike

/-- info: 'MathFinLib.hasDerivAt_discountedCallBrownian_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_discountedCallBrownian_x

/-- info: 'MathFinLib.hasDerivAt_discounted_integral_bsTerminal_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_discounted_integral_bsTerminal_r

/-- info: 'MathFinLib.hasDerivAt_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_integral_call

/-- info: 'MathFinLib.hasDerivAt_integral_discounted_pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_integral_discounted_pathAssets

/-- info: 'MathFinLib.hasDerivAt_iteratedDeriv_bsCallFormula_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_iteratedDeriv_bsCallFormula_pde

/-- info: 'MathFinLib.hasDerivAt_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_jumpDiffusionCallPrice_strike

/-- info: 'MathFinLib.hasDerivAt_jumpDiffusionDigitalPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_jumpDiffusionDigitalPrice_strike

/-- info: 'MathFinLib.hasDerivAt_log_sabrBackbone_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_log_sabrBackbone_exp

/-- info: 'MathFinLib.hasDerivAt_marketPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_marketPrice_S

/-- info: 'MathFinLib.hasDerivAt_measureReal_oneFactorPD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_measureReal_oneFactorPD_le

/-- info: 'MathFinLib.hasDerivAt_mertonCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mertonCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_mertonCallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mertonCallPrice_spot

/-- info: 'MathFinLib.hasDerivAt_mertonCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mertonCallPrice_strike

/-- info: 'MathFinLib.hasDerivAt_mertonDigitalPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mertonDigitalPrice_strike

/-- info: 'MathFinLib.hasDerivAt_mmMatrixValueCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mmMatrixValueCoeff

/-- info: 'MathFinLib.hasDerivAt_neg_log_cirBondFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_neg_log_cirBondFormula

/-- info: 'MathFinLib.hasDerivAt_neg_log_survivalFromIntensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_neg_log_survivalFromIntensity

/-- info: 'MathFinLib.hasDerivAt_neg_log_zcbPrice_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_neg_log_zcbPrice_T

/-- info: 'MathFinLib.hasDerivAt_portfolioVaRN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_portfolioVaRN

/-- info: 'MathFinLib.hasDerivAt_sigma_deriv_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_sigma_deriv_deriv_bsCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_tau_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_tau_deriv_bsCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_tau_deriv_bsCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_tau_deriv_bsCallPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_tau_deriv_deriv_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_tau_deriv_deriv_bsCallPrice_S

/-- info: 'MathFinLib.hasDerivAt_thieleReserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_thieleReserve

/-- info: 'MathFinLib.hasDerivAt_vasicekSDEMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_vasicekSDEMean

/-- info: 'MathFinLib.hasDerivAt_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_wangTransform

/-- info: 'MathFinLib.hasEMMMultiState_iff_exists_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasEMMMultiState_iff_exists_isEMM

/-- info: 'MathFinLib.hasEMMMultiState_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasEMMMultiState_two_iff

/-- info: 'MathFinLib.hasEMM_multi_iff_not_hasArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasEMM_multi_iff_not_hasArbitrage

/-- info: 'MathFinLib.hasFDerivAt_portfolioVaRN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasFDerivAt_portfolioVaRN

/-- info: 'MathFinLib.hasFatouProperty_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasFatouProperty_entropicRisk

/-- info: 'MathFinLib.hasFatouProperty_essSupLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasFatouProperty_essSupLoss

/-- info: 'MathFinLib.hasFatouProperty_of_tendsto_of_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasFatouProperty_of_tendsto_of_antitone

/-- info: 'MathFinLib.hasGaussianLaw_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasGaussianLaw_gaussianPair

/-- info: 'MathFinLib.hasItoDifferential_discounted_bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasItoDifferential_discounted_bsCallPrice

/-- info: 'MathFinLib.hasLInftyDuality_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLInftyDuality_tfae

/-- info: 'MathFinLib.hasLaw_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_cdf

/-- info: 'MathFinLib.hasLaw_forwardMeasure_wienerIntegralLp_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_forwardMeasure_wienerIntegralLp_stopped

/-- info: 'MathFinLib.hasLaw_fracDiff_one_driftEstimator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_fracDiff_one_driftEstimator

/-- info: 'MathFinLib.hasLaw_quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_quantile

/-- info: 'MathFinLib.hasLaw_sum_sq_noncentralChiSquaredMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_sum_sq_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.hasLowerTailDependence_claytonCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLowerTailDependence_claytonCopula

/-- info: 'MathFinLib.hasNoSharpRises_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasNoSharpRises_id

/-- info: 'MathFinLib.hasSum_fracDiffWeight_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasSum_fracDiffWeight_mul_pow

/-- info: 'MathFinLib.hasSum_mul_measureReal_compoundSum_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasSum_mul_measureReal_compoundSum_poisson

/-- info: 'MathFinLib.hedgeBankUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeBankUnits

/-- info: 'MathFinLib.hedgeDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeDelta

/-- info: 'MathFinLib.hedgeNetPaid_eq_lockedIn_add_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeNetPaid_eq_lockedIn_add_basis

/-- info: 'MathFinLib.hedgeNetReceived_eq_lockedIn_add_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeNetReceived_eq_lockedIn_add_basis

/-- info: 'MathFinLib.hedgeWeight_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeWeight_eq_beta

/-- info: 'MathFinLib.hedgedEntropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgedEntropicRisk

/-- info: 'MathFinLib.herfindahl_card_inv_le_of_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.herfindahl_card_inv_le_of_sum_one

/-- info: 'MathFinLib.heynenKatA_call_rho_zero_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.heynenKatA_call_rho_zero_eq_bsCallFormula

/-- info: 'MathFinLib.hkMu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hkMu

/-- info: 'MathFinLib.iInf_superhedgingCapital_eq_iSup_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.iInf_superhedgingCapital_eq_iSup_lintegral

/-- info: 'MathFinLib.image_riskRepresentingDensities_eq_representingSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.image_riskRepresentingDensities_eq_representingSet

/-- info: 'MathFinLib.impliedCorrelation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedCorrelation_unique

/-- info: 'MathFinLib.impliedVol_bisection_price_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_bisection_price_converges

/-- info: 'MathFinLib.impliedVol_eq_model_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_eq_model_vol

/-- info: 'MathFinLib.impliedVol_eq_zero_iff_not_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_eq_zero_iff_not_mem_Ioo

/-- info: 'MathFinLib.impliedVol_newton_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_newton_converges

/-- info: 'MathFinLib.impliedVol_safeguardedNewton_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_safeguardedNewton_converges

/-- info: 'MathFinLib.impliedVol_safeguardedNewton_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_safeguardedNewton_market

/-- info: 'MathFinLib.implied_volatility_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.implied_volatility_unique

/-- info: 'MathFinLib.indepFun_of_purged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indepFun_of_purged

/-- info: 'MathFinLib.indep_iSup_of_purged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indep_iSup_of_purged

/-- info: 'MathFinLib.indexVar_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indexVar_equicorrelation

/-- info: 'MathFinLib.indexVar_impliedCorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indexVar_impliedCorrelation

/-- info: 'MathFinLib.informationRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.informationRatio

/-- info: 'MathFinLib.injOn_integral_posPart_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.injOn_integral_posPart_oneFactorPD

/-- info: 'MathFinLib.integrable_carrMadanIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integrable_carrMadanIntegrand

/-- info: 'MathFinLib.integrable_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integrable_compoundPoisson

/-- info: 'MathFinLib.integrable_exp_expAtomLaw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integrable_exp_expAtomLaw_iff

/-- info: 'MathFinLib.integrable_exp_mul_kouJumpLaw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integrable_exp_mul_kouJumpLaw_iff

/-- info: 'MathFinLib.integrable_log_iff_integrableOn_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integrable_log_iff_integrableOn_strip

/-- info: 'MathFinLib.integral_abs_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_abs_gaussianReal

/-- info: 'MathFinLib.integral_add_mul_variance_shortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_add_mul_variance_shortfall

/-- info: 'MathFinLib.integral_basket_eq_basketM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_basket_eq_basketM1

/-- info: 'MathFinLib.integral_basket_sq_eq_basketM2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_basket_sq_eq_basketM2

/-- info: 'MathFinLib.integral_betterOfTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_betterOfTwo

/-- info: 'MathFinLib.integral_bilinear_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_bilinear_pairing

/-- info: 'MathFinLib.integral_bivariateNormalCDF_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_bivariateNormalCDF_sub_mul

/-- info: 'MathFinLib.integral_bsCallFormula_mul_exp_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_bsCallFormula_mul_exp_gaussianReal

/-- info: 'MathFinLib.integral_call_le_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_le_mul_exp

/-- info: 'MathFinLib.integral_call_tilted_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_tilted_eq_merton

/-- info: 'MathFinLib.integral_call_tilted_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_tilted_eq_mertonCallFormula

/-- info: 'MathFinLib.integral_call_tilted_zero_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_tilted_zero_eq_bsCallFormula

/-- info: 'MathFinLib.integral_chooser_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_chooser_brownian

/-- info: 'MathFinLib.integral_chooser_brownian_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_chooser_brownian_eq_value

/-- info: 'MathFinLib.integral_comp_prodMk_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_comp_prodMk_of_indepFun

/-- info: 'MathFinLib.integral_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_compoundSum_of_poissonCount

/-- info: 'MathFinLib.integral_convex_sub_integral_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_convex_sub_integral_convex

/-- info: 'MathFinLib.integral_deriv_mul_pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_deriv_mul_pathAssets

/-- info: 'MathFinLib.integral_discounted_rpow_geometricBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_discounted_rpow_geometricBrownian

/-- info: 'MathFinLib.integral_eq_martingaleTransportCost_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_eq_martingaleTransportCost_of_tendsto

/-- info: 'MathFinLib.integral_exp_const_mul_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_const_mul_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.integral_exp_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_gaussianReal

/-- info: 'MathFinLib.integral_exp_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.integral_exp_mul_compoundPoissonMeasure_gammaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_mul_compoundPoissonMeasure_gammaMeasure

/-- info: 'MathFinLib.integral_exp_mul_kouJumpLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_mul_kouJumpLaw

/-- info: 'MathFinLib.integral_exp_neg_mul_noncentralChiSquaredMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_neg_mul_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.integral_exp_neg_twoFactorIntegratedRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_neg_twoFactorIntegratedRate

/-- info: 'MathFinLib.integral_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_gaussianPair

/-- info: 'MathFinLib.integral_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_id_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.integral_id_mpMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_id_mpMeasure

/-- info: 'MathFinLib.integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix

/-- info: 'MathFinLib.integral_itoLevyIntegralL2_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_itoLevyIntegralL2_eq_zero

/-- info: 'MathFinLib.integral_jumpQV_clipSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_jumpQV_clipSimple

/-- info: 'MathFinLib.integral_jumpQV_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_jumpQV_eq_integral_sq

/-- info: 'MathFinLib.integral_jumpQV_sub_compensator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_jumpQV_sub_compensator

/-- info: 'MathFinLib.integral_le_exponentialSellerPrice_le_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_le_exponentialSellerPrice_le_entropicRisk

/-- info: 'MathFinLib.integral_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_logContract

/-- info: 'MathFinLib.integral_logContract_of_integral_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_logContract_of_integral_exp

/-- info: 'MathFinLib.integral_log_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_log_eq_strip

/-- info: 'MathFinLib.integral_log_eq_strip_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_log_eq_strip_jumpDiffusion

/-- info: 'MathFinLib.integral_lpValue_eq_exp_mul_integral_hodlValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_lpValue_eq_exp_mul_integral_hodlValue

/-- info: 'MathFinLib.integral_max_exp_sub_exp_eq_fourierCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_max_exp_sub_exp_eq_fourierCallPrice

/-- info: 'MathFinLib.integral_max_sub_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_max_sub_compoundPoisson

/-- info: 'MathFinLib.integral_max_sub_succ_mul_of_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_max_sub_succ_mul_of_lattice

/-- info: 'MathFinLib.integral_mertonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_mertonSpot

/-- info: 'MathFinLib.integral_numeraireMeasure_wienerIntegralLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_numeraireMeasure_wienerIntegralLp

/-- info: 'MathFinLib.integral_onDamping_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_onDamping_sq

/-- info: 'MathFinLib.integral_posPart_oneFactorPD_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_posPart_oneFactorPD_sub

/-- info: 'MathFinLib.integral_posPart_sub_mono_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_posPart_sub_mono_of_martingale

/-- info: 'MathFinLib.integral_scaledHermite_vasicekShortRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_scaledHermite_vasicekShortRate

/-- info: 'MathFinLib.integral_sq_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sq_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.integral_sqrt_lognormalVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sqrt_lognormalVariance

/-- info: 'MathFinLib.integral_sqrt_mean_sq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sqrt_mean_sq_gaussianReal

/-- info: 'MathFinLib.integral_sqrt_mean_sq_sub_sq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sqrt_mean_sq_sub_sq_gaussianReal

/-- info: 'MathFinLib.integral_stoppedValue_snellLargestTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_stoppedValue_snellLargestTime

/-- info: 'MathFinLib.integral_sub_cond_gpdMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sub_cond_gpdMeasure

/-- info: 'MathFinLib.inverseMarginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.inverseMarginal

/-- info: 'MathFinLib.isArrivalCount_arrivalCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isArrivalCount_arrivalCount

/-- info: 'MathFinLib.isBrownianFamily_iff_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isBrownianFamily_iff_isLocalMartingale

/-- info: 'MathFinLib.isBrownianReal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isBrownianReal_iff

/-- info: 'MathFinLib.isClosable_smoothMalliavinGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isClosable_smoothMalliavinGraph

/-- info: 'MathFinLib.isClosed_malliavinDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isClosed_malliavinDeriv

/-- info: 'MathFinLib.isClosed_riskRepresentingDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isClosed_riskRepresentingDensities

/-- info: 'MathFinLib.isClosed_riskRepresentingDensities_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isClosed_riskRepresentingDensities_weak

/-- info: 'MathFinLib.isCoherentRiskMeasure_distortionRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_distortionRisk

/-- info: 'MathFinLib.isCoherentRiskMeasure_distortionRisk_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_distortionRisk_wangTransform

/-- info: 'MathFinLib.isCoherentRiskMeasure_expectile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_expectile

/-- info: 'MathFinLib.isCoherentRiskMeasure_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_neg_iff

/-- info: 'MathFinLib.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum

/-- info: 'MathFinLib.isCoherentRiskMeasure_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_superhedgingPrice

/-- info: 'MathFinLib.isCompleteMarket_horizonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCompleteMarket_horizonSpot

/-- info: 'MathFinLib.isConcaveDistortion_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isConcaveDistortion_wangTransform

/-- info: 'MathFinLib.isConvexOnBoundedLosses_and_hasFatouProperty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isConvexOnBoundedLosses_and_hasFatouProperty_iff

/-- info: 'MathFinLib.isConvexOnBoundedLosses_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isConvexOnBoundedLosses_entropicRisk

/-- info: 'MathFinLib.isConvexRiskMeasure_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isConvexRiskMeasure_entropicRisk

/-- info: 'MathFinLib.isCopula_claytonCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCopula_claytonCopula

/-- info: 'MathFinLib.isCopula_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCopula_copulaOf

/-- info: 'MathFinLib.isCopula_studentTCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCopula_studentTCopula

/-- info: 'MathFinLib.isCostMonotone_of_lintegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCostMonotone_of_lintegral_eq

/-- info: 'MathFinLib.isDynkinValue_dynkinValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isDynkinValue_dynkinValue

/-- info: 'MathFinLib.isDynkinValue_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isDynkinValue_snellEnvelope

/-- info: 'MathFinLib.isEMM_horizonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isEMM_horizonSpot

/-- info: 'MathFinLib.isEMM_one_iff_onePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isEMM_one_iff_onePeriod

/-- info: 'MathFinLib.isFatouClosed_admissibleGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isFatouClosed_admissibleGains

/-- info: 'MathFinLib.isFilteredPreBrownian_of_novikov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isFilteredPreBrownian_of_novikov

/-- info: 'MathFinLib.isFilteredPreBrownian_withDensity_contDoleansExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isFilteredPreBrownian_withDensity_contDoleansExp

/-- info: 'MathFinLib.isFunctionalLipschitz_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isFunctionalLipschitz_of_lipschitz

/-- info: 'MathFinLib.isGreatest_choquet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_choquet

/-- info: 'MathFinLib.isGreatest_entropicRisk_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_entropicRisk_dual

/-- info: 'MathFinLib.isGreatest_expectedShortfall_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_expectedShortfall_add

/-- info: 'MathFinLib.isGreatest_expectedShortfall_riskRepresentingDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_expectedShortfall_riskRepresentingDensities

/-- info: 'MathFinLib.isGreatest_exponentialSellerPrice_klDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_exponentialSellerPrice_klDiv

/-- info: 'MathFinLib.isGreatest_hedgedRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_hedgedRisk

/-- info: 'MathFinLib.isGreatest_hedgedRisk_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_hedgedRisk_expectedShortfall

/-- info: 'MathFinLib.isGreatest_integral_mul_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_integral_mul_expectedShortfall

/-- info: 'MathFinLib.isGreatest_valueAtRisk_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_valueAtRisk_sum

/-- info: 'MathFinLib.isGreatest_valueAtRisk_sum_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_valueAtRisk_sum_uniform

/-- info: 'MathFinLib.isIntegralOperator_stochInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isIntegralOperator_stochInt

/-- info: 'MathFinLib.isIntegrator_of_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isIntegrator_of_isLocalMartingale

/-- info: 'MathFinLib.isItoProcess_mul_sub_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isItoProcess_mul_sub_integral

/-- info: 'MathFinLib.isLeast_erealIntegral_isTransportPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_erealIntegral_isTransportPlan

/-- info: 'MathFinLib.isLeast_expectedUtility_affine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_expectedUtility_affine_bounds

/-- info: 'MathFinLib.isLeast_integral_sup_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_integral_sup_sub

/-- info: 'MathFinLib.isLeast_lintegral_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_lintegral_coupling

/-- info: 'MathFinLib.isLeast_polarL0_polarL0_tendstoInMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_polarL0_polarL0_tendstoInMeasure

/-- info: 'MathFinLib.isLeast_rockafellarUryasev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_rockafellarUryasev

/-- info: 'MathFinLib.isLeast_rockafellarUryasev_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_rockafellarUryasev_compoundPoisson

/-- info: 'MathFinLib.isLeast_rockafellarUryasev_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_rockafellarUryasev_lattice

/-- info: 'MathFinLib.isLeast_superhedge_sSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_superhedge_sSup

/-- info: 'MathFinLib.isLeast_superhedge_sSup_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_superhedge_sSup_of_bddBelow

/-- info: 'MathFinLib.isLeast_superhedgingCapital_iSup_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_superhedgingCapital_iSup_lintegral

/-- info: 'MathFinLib.isLipschitzDriver_aggregator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLipschitzDriver_aggregator

/-- info: 'MathFinLib.isLocalMartingale_of_eq_mul_stochasticExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocalMartingale_of_eq_mul_stochasticExp

/-- info: 'MathFinLib.isLocalizingSequence_exitTime_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocalizingSequence_exitTime_of_measurable

/-- info: 'MathFinLib.isLocallyBounded_inv_leftProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocallyBounded_inv_leftProcess

/-- info: 'MathFinLib.isLocallyBounded_leftProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocallyBounded_leftProcess

/-- info: 'MathFinLib.isLocallyBounded_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocallyBounded_of_continuous

/-- info: 'MathFinLib.isLocallyDominated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocallyDominated_iff

/-- info: 'MathFinLib.isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.isMaxOn_logUtility_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_logUtility_of_complete

/-- info: 'MathFinLib.isMinOn_executionPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_executionPath

/-- info: 'MathFinLib.isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_expectedShortfall_iff_isMinOn_dotProduct_mulVec

/-- info: 'MathFinLib.isMinOn_expectedShortfall_iff_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_expectedShortfall_iff_lagrangian_FOC

/-- info: 'MathFinLib.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec

/-- info: 'MathFinLib.isMinOn_variance_iff_eq_two_fund' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_variance_iff_eq_two_fund

/-- info: 'MathFinLib.isMin_iff_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMin_iff_lagrangian_FOC

/-- info: 'MathFinLib.isPredictableBracket_iff_covariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPredictableBracket_iff_covariation

/-- info: 'MathFinLib.isPredictable_isLocallyBounded_comp_leftVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPredictable_isLocallyBounded_comp_leftVector

/-- info: 'MathFinLib.isPricingMeasure_creditPathLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_creditPathLaw

/-- info: 'MathFinLib.isPricingMeasure_insuredMarket_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_insuredMarket_tilted

/-- info: 'MathFinLib.isPricingMeasure_insuredMarket_tilted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_insuredMarket_tilted_iff

/-- info: 'MathFinLib.isPricingMeasure_pairFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_pairFlipMeasure

/-- info: 'MathFinLib.isPricingMeasure_trinomialLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_trinomialLaw

/-- info: 'MathFinLib.isPriorSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPriorSet_iff

/-- info: 'MathFinLib.isProbabilityMeasure_mixtureLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isProbabilityMeasure_mixtureLaw

/-- info: 'MathFinLib.isProbabilityMeasure_mpMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isProbabilityMeasure_mpMeasure

/-- info: 'MathFinLib.isProbabilityMeasure_noncentralChiSquaredMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isProbabilityMeasure_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.isProbabilityMeasure_withDensity_contDoleansExp_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isProbabilityMeasure_withDensity_contDoleansExp_of_one_le

/-- info: 'MathFinLib.isRepresentedByPenalty_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isRepresentedByPenalty_entropicRisk

/-- info: 'MathFinLib.isRiskParity_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isRiskParity_two_iff

/-- info: 'MathFinLib.isSellerPriceProcess_sigmaMartingaleLaws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSellerPriceProcess_sigmaMartingaleLaws_iff

/-- info: 'MathFinLib.isSemimartingale_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSemimartingale_comp

/-- info: 'MathFinLib.isSemimartingale_iff_bounded_in_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSemimartingale_iff_bounded_in_probability

/-- info: 'MathFinLib.isSemimartingale_of_isRealQuasimartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSemimartingale_of_isRealQuasimartingale

/-- info: 'MathFinLib.isSnellEnvelope_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSnellEnvelope_snellEnvelope

/-- info: 'MathFinLib.isSpecialSemimartingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSpecialSemimartingale_iff

/-- info: 'MathFinLib.isStoppingTime_blackCoxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isStoppingTime_blackCoxDefaultTime

/-- info: 'MathFinLib.isStoppingTime_callTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isStoppingTime_callTime

/-- info: 'MathFinLib.isStoppingTime_conversionTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isStoppingTime_conversionTime

/-- info: 'MathFinLib.isStoppingTime_hittingAfter_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isStoppingTime_hittingAfter_of_open

/-- info: 'MathFinLib.isSuperhedgingPair_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSuperhedgingPair_isEMM

/-- info: 'MathFinLib.isTangentPortfolioN_covariance_and_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isTangentPortfolioN_covariance_and_variance_le

/-- info: 'MathFinLib.isVarianceOptimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isVarianceOptimal_iff

/-- info: 'MathFinLib.isVectorIntegral_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isVectorIntegral_iff_forall

/-- info: 'MathFinLib.iteratedDeriv_add_two_bsCallFormula_eq_spotPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.iteratedDeriv_add_two_bsCallFormula_eq_spotPoly

/-- info: 'MathFinLib.iteratedDeriv_add_two_price_eq_spotPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.iteratedDeriv_add_two_price_eq_spotPoly

/-- info: 'MathFinLib.iteratedDeriv_bsCallPrice_S_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.iteratedDeriv_bsCallPrice_S_eq_formula

/-- info: 'MathFinLib.itoIntegralCLM_surjective_onto_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.itoIntegralCLM_surjective_onto_centered

/-- info: 'MathFinLib.itoLevyGenerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.itoLevyGenerator

/-- info: 'MathFinLib.itoLevyIntegralL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.itoLevyIntegralL2_norm

/-- info: 'MathFinLib.ito_formula_cadlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag

/-- info: 'MathFinLib.ito_formula_cadlag_continuousPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag_continuousPart

/-- info: 'MathFinLib.ito_formula_cadlag_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag_real

/-- info: 'MathFinLib.ito_formula_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_continuous

/-- info: 'MathFinLib.ito_formula_continuous_of_ae_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_continuous_of_ae_mem

/-- info: 'MathFinLib.ito_formula_isSemimartingaleDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_isSemimartingaleDecomposition

/-- info: 'MathFinLib.jensenProxy_le_bossuProxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jensenProxy_le_bossuProxy

/-- info: 'MathFinLib.jointMigration_eq_of_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jointMigration_eq_of_mem_Ioo

/-- info: 'MathFinLib.joint_stdev_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.joint_stdev_le

/-- info: 'MathFinLib.juValueRaw_eq_juValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.juValueRaw_eq_juValue

/-- info: 'MathFinLib.jumpDiffusionCallPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionCallPrice_eq

/-- info: 'MathFinLib.jumpDiffusionCallPrice_eq_of_compensated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionCallPrice_eq_of_compensated

/-- info: 'MathFinLib.jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula

/-- info: 'MathFinLib.jumpDiffusionCallPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionCallPrice_zero

/-- info: 'MathFinLib.jumpDiffusionDensity_div_eq_lognormalTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDensity_div_eq_lognormalTerminalPDF

/-- info: 'MathFinLib.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF

/-- info: 'MathFinLib.jumpDiffusionDensity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDensity_pos

/-- info: 'MathFinLib.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalFormula

/-- info: 'MathFinLib.jumpDiffusionDigitalPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDigitalPrice_zero

/-- info: 'MathFinLib.jumpDiffusionExponent_zero_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionExponent_zero_esscher

/-- info: 'MathFinLib.jumpDiffusionHyp_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionHyp_canonical

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_conv

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_eq_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_eq_conv

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_eq_iff

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_eq_withDensity

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_gaussian_map_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_gaussian_map_mul_exp

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_map_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_map_const_mul

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_map_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_map_mul_exp

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_tilted

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_zero

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_zero_map_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_zero_map_mul_exp

/-- info: 'MathFinLib.jumpDiffusionProcess_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionProcess_brownian

/-- info: 'MathFinLib.jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula

/-- info: 'MathFinLib.jumpDiffusionPutPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionPutPrice_zero

/-- info: 'MathFinLib.jumpDiffusion_call_eq_integral_bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_call_eq_integral_bsCallPrice

/-- info: 'MathFinLib.jumpDiffusion_call_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_call_le

/-- info: 'MathFinLib.jumpDiffusion_call_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_call_lt

/-- info: 'MathFinLib.jumpDiffusion_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_impliedVol_gt

/-- info: 'MathFinLib.jumpDiffusion_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract

/-- info: 'MathFinLib.jumpDiffusion_logContract_le_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract_le_variance

/-- info: 'MathFinLib.jumpDiffusion_logContract_lt_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract_lt_variance

/-- info: 'MathFinLib.jumpDiffusion_logContract_sub_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract_sub_variance

/-- info: 'MathFinLib.jump_covariation_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jump_covariation_ae_eq

/-- info: 'MathFinLib.kellyFraction_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyFraction_eq_zero_iff

/-- info: 'MathFinLib.kellyFraction_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyFraction_lt_one

/-- info: 'MathFinLib.kellyFraction_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyFraction_pos_iff

/-- info: 'MathFinLib.kellyGrowth_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyGrowth_deriv_at_kelly

/-- info: 'MathFinLib.kellyGrowth_n_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyGrowth_n_periods

/-- info: 'MathFinLib.kellyMarket_numeraire_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyMarket_numeraire_portfolio

/-- info: 'MathFinLib.kellyNumeraire_isRiskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyNumeraire_isRiskNeutral

/-- info: 'MathFinLib.kelly_n_periods_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kelly_n_periods_deriv_at_kelly

/-- info: 'MathFinLib.kelly_statePrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kelly_statePrices

/-- info: 'MathFinLib.kendallTau_fgmCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kendallTau_fgmCopula

/-- info: 'MathFinLib.kirkSpreadPrice_zero_eq_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kirkSpreadPrice_zero_eq_expected

/-- info: 'MathFinLib.kmvPD_eq_one_sub_survival_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kmvPD_eq_one_sub_survival_probability

/-- info: 'MathFinLib.kmvPD_eq_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kmvPD_eq_shift

/-- info: 'MathFinLib.kmvPD_eq_shift_of_physicalDefault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kmvPD_eq_shift_of_physicalDefault

/-- info: 'MathFinLib.knockIn_add_knockOut_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.knockIn_add_knockOut_eq_bsCallFormula

/-- info: 'MathFinLib.knockIn_add_knockOut_eq_vanilla' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.knockIn_add_knockOut_eq_vanilla

/-- info: 'MathFinLib.kyleEquilibriumCoefficients_of_profit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibriumCoefficients_of_profit

/-- info: 'MathFinLib.kyleEquilibrium_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_exists

/-- info: 'MathFinLib.kyleEquilibrium_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_iff

/-- info: 'MathFinLib.kyleEquilibrium_noPriceManipulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_noPriceManipulation

/-- info: 'MathFinLib.kyleEquilibrium_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_unique

/-- info: 'MathFinLib.kyleModel_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleModel_prod

/-- info: 'MathFinLib.lagrangian_FOC_of_variance_isMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lagrangian_FOC_of_variance_isMin

/-- info: 'MathFinLib.largePoolLossDensity_lt_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.largePoolLossDensity_lt_mode

/-- info: 'MathFinLib.lastSurvivor_annuity_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lastSurvivor_annuity_eq_value

/-- info: 'MathFinLib.lattice_variance_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lattice_variance_lower_bound

/-- info: 'MathFinLib.le_chainComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.le_chainComplete

/-- info: 'MathFinLib.le_mpUpperEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.le_mpUpperEdge

/-- info: 'MathFinLib.le_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.le_superhedgingPrice

/-- info: 'MathFinLib.leastPenalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.leastPenalty

/-- info: 'MathFinLib.leastPenalty_entropicRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.leastPenalty_entropicRisk

/-- info: 'MathFinLib.leastPenalty_eq_iSup_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.leastPenalty_eq_iSup_acceptance

/-- info: 'MathFinLib.leftProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.leftProcess

/-- info: 'MathFinLib.levelPaymentBalance_eq_annuityValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.levelPaymentBalance_eq_annuityValue

/-- info: 'MathFinLib.levyIntegralProcess_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.levyIntegralProcess_ae_eq

/-- info: 'MathFinLib.liDefaultTime_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.liDefaultTime_le_iff

/-- info: 'MathFinLib.lifeAnnuityDue_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lifeAnnuityDue_const

/-- info: 'MathFinLib.lifeAnnuityDue_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lifeAnnuityDue_eq_value

/-- info: 'MathFinLib.likelihoodRatioDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.likelihoodRatioDeltaPayoff_mean

/-- info: 'MathFinLib.limsup_impliedVol_eq_piterbargValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.limsup_impliedVol_eq_piterbargValue

/-- info: 'MathFinLib.lintegral_eq_of_isCostMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_eq_of_isCostMonotone

/-- info: 'MathFinLib.lintegral_lognormalTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_lognormalTerminalPDF_eq_one

/-- info: 'MathFinLib.lintegral_mertonTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_mertonTerminalPDF_eq_one

/-- info: 'MathFinLib.localMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleLaws

/-- info: 'MathFinLib.localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk

/-- info: 'MathFinLib.localMartingaleValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleValues

/-- info: 'MathFinLib.localMartingaleValues_eq_Ioo_of_not_replicable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleValues_eq_Ioo_of_not_replicable

/-- info: 'MathFinLib.localMartingaleValues_eq_Ioo_or_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleValues_eq_Ioo_or_Ioc

/-- info: 'MathFinLib.log_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.log_eq_strip

/-- info: 'MathFinLib.lognormalTerminalPDF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lognormalTerminalPDF_nonneg

/-- info: 'MathFinLib.lookbackFloatingCall_ge_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lookbackFloatingCall_ge_bsCallFormula

/-- info: 'MathFinLib.lookbackFloatingCall_ge_marketPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lookbackFloatingCall_ge_marketPrice

/-- info: 'MathFinLib.lowerSemicontinuous_uncurry_weakTransportCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lowerSemicontinuous_uncurry_weakTransportCost

/-- info: 'MathFinLib.lp_continuous_martingale_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lp_continuous_martingale_full

/-- info: 'MathFinLib.lundberg_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lundberg_inequality

/-- info: 'MathFinLib.lundberg_inequality_of_entropicRisk_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lundberg_inequality_of_entropicRisk_nonpos

/-- info: 'MathFinLib.map_mul_exp_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_mul_exp_withDensity

/-- info: 'MathFinLib.map_oneFactorPD_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_oneFactorPD_eq_withDensity

/-- info: 'MathFinLib.map_pair_gaussianFactorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_pair_gaussianFactorVec

/-- info: 'MathFinLib.margrabe_exchange_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_exchange_price

/-- info: 'MathFinLib.margrabe_exchange_price_numeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_exchange_price_numeraire

/-- info: 'MathFinLib.margrabe_price_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_price_of_gaussian

/-- info: 'MathFinLib.marketCallPrice_bisect_threshold_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marketCallPrice_bisect_threshold_root

/-- info: 'MathFinLib.marketPrice_spot_tangent_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marketPrice_spot_tangent_lt

/-- info: 'MathFinLib.market_currencySwapForwards_price_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_currencySwapForwards_price_zero

/-- info: 'MathFinLib.market_equitySwap_zero_at_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_equitySwap_zero_at_reset

/-- info: 'MathFinLib.market_fx_drift_eq_rate_differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_fx_drift_eq_rate_differential

/-- info: 'MathFinLib.market_fx_expected_terminal_eq_fxForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_fx_expected_terminal_eq_fxForward

/-- info: 'MathFinLib.markovPathMeasure_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.markovPathMeasure_cylinder

/-- info: 'MathFinLib.markovPathMeasure_inter_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.markovPathMeasure_inter_shift

/-- info: 'MathFinLib.markovPathMeasure_strong_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.markovPathMeasure_strong_markov

/-- info: 'MathFinLib.marshallOlkin_firstToDefault_spread_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marshallOlkin_firstToDefault_spread_lt

/-- info: 'MathFinLib.marshallOlkin_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marshallOlkin_survival

/-- info: 'MathFinLib.martingalePrice_eq_of_replicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingalePrice_eq_of_replicates

/-- info: 'MathFinLib.martingaleTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingaleTransform

/-- info: 'MathFinLib.martingaleTransform_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingaleTransform_isMartingale

/-- info: 'MathFinLib.martingaleTransform_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingaleTransform_real

/-- info: 'MathFinLib.martingale_ae_tendsto_and_eLpNorm_two_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_ae_tendsto_and_eLpNorm_two_tendsto

/-- info: 'MathFinLib.martingale_compensated_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_compensated_claims

/-- info: 'MathFinLib.martingale_div_dynamicLogOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_div_dynamicLogOptimal

/-- info: 'MathFinLib.martingale_exp_sub_of_indep_increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_exp_sub_of_indep_increments

/-- info: 'MathFinLib.martingale_iff_pricesGainsAtZero_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_iff_pricesGainsAtZero_of_pricePath

/-- info: 'MathFinLib.martingale_levyIntegralProcess_eLpNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_levyIntegralProcess_eLpNorm_le

/-- info: 'MathFinLib.martingale_min_withDensity_of_ae_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_min_withDensity_of_ae_martingale

/-- info: 'MathFinLib.martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_representation

/-- info: 'MathFinLib.maxRelativeDrawdown_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.maxRelativeDrawdown_const_mul

/-- info: 'MathFinLib.maximumDrawdown_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.maximumDrawdown_scale

/-- info: 'MathFinLib.meanReversionHalfLife' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.meanReversionHalfLife

/-- info: 'MathFinLib.mean_add_mul_variance_shortfall_executionPath_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mean_add_mul_variance_shortfall_executionPath_le

/-- info: 'MathFinLib.measurableSet_familyCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measurableSet_familyCompletion

/-- info: 'MathFinLib.measureReal_compoundSum_panjer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_compoundSum_panjer

/-- info: 'MathFinLib.measureReal_compoundSum_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_compoundSum_poisson

/-- info: 'MathFinLib.measureReal_iInter_default_eq_integral_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_iInter_default_eq_integral_pow

/-- info: 'MathFinLib.measureReal_le_eq_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_le_eq_copulaOf

/-- info: 'MathFinLib.measureReal_liDefaultTime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_liDefaultTime_le

/-- info: 'MathFinLib.measureReal_migrationLoss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_migrationLoss_le

/-- info: 'MathFinLib.measureReal_oneFactorPD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_oneFactorPD_le

/-- info: 'MathFinLib.measureReal_poisson_max_gpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_poisson_max_gpd

/-- info: 'MathFinLib.measureReal_valueAtRisk_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_valueAtRisk_lt

/-- info: 'MathFinLib.measure_eq_of_integral_call_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_integral_call_eq

/-- info: 'MathFinLib.measure_eq_of_pricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_pricesGainsAtZero

/-- info: 'MathFinLib.measure_eq_of_replicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_replicates

/-- info: 'MathFinLib.measure_exists_neg_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_exists_neg_le_exp

/-- info: 'MathFinLib.measure_inter_hittingAfter_Ici_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_inter_hittingAfter_Ici_add_le

/-- info: 'MathFinLib.measure_lt_liDefaultTime_gaussianFactorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_lt_liDefaultTime_gaussianFactorVec

/-- info: 'MathFinLib.medianShortfall_eq_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.medianShortfall_eq_valueAtRisk

/-- info: 'MathFinLib.mem_extremePoints_localMartingaleLaws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_extremePoints_localMartingaleLaws_iff

/-- info: 'MathFinLib.mem_terminalMarginalGains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_terminalMarginalGains_iff

/-- info: 'MathFinLib.mem_wealthsFromGains_excessPayoffs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_wealthsFromGains_excessPayoffs_iff

/-- info: 'MathFinLib.mertonCallFormula_eq_classic_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_eq_classic_tsum

/-- info: 'MathFinLib.mertonCallFormula_eq_fourierCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_eq_fourierCallPrice

/-- info: 'MathFinLib.mertonCallPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallPrice_eq_formula

/-- info: 'MathFinLib.mertonCallPrice_strictConvexOn_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallPrice_strictConvexOn_spot

/-- info: 'MathFinLib.mertonCallPrice_strictConvexOn_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallPrice_strictConvexOn_strike

/-- info: 'MathFinLib.mertonCallPrice_strictMonoOn_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallPrice_strictMonoOn_sigma

/-- info: 'MathFinLib.mertonCallPrice_strictMonoOn_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallPrice_strictMonoOn_spot

/-- info: 'MathFinLib.mertonCallPrice_sub_putPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallPrice_sub_putPrice

/-- info: 'MathFinLib.mertonDelta_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonDelta_lt_one

/-- info: 'MathFinLib.mertonDelta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonDelta_pos

/-- info: 'MathFinLib.mertonGamma_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonGamma_pos

/-- info: 'MathFinLib.mertonJump_logContract_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonJump_logContract_variance

/-- info: 'MathFinLib.mertonPutPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonPutPrice_eq_formula

/-- info: 'MathFinLib.mertonTerminalPDF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonTerminalPDF_nonneg

/-- info: 'MathFinLib.mertonVega_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonVega_pos

/-- info: 'MathFinLib.minPortfolioVarTwo_perfect_anticorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.minPortfolioVarTwo_perfect_anticorr

/-- info: 'MathFinLib.minVarWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.minVarWeightTwo

/-- info: 'MathFinLib.min_le_tailExpMomentIndex_expSpreadLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.min_le_tailExpMomentIndex_expSpreadLaw

/-- info: 'MathFinLib.minimum_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.minimum_survival

/-- info: 'MathFinLib.mmHalfSpread_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mmHalfSpread_const

/-- info: 'MathFinLib.mmSkew_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mmSkew_linear

/-- info: 'MathFinLib.monotone_fdExplicitStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.monotone_fdExplicitStep_iff

/-- info: 'MathFinLib.monotone_pow_apply_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.monotone_pow_apply_absorbing

/-- info: 'MathFinLib.mpLowerEdge_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpLowerEdge_inv

/-- info: 'MathFinLib.mpLowerEdge_le_variance_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpLowerEdge_le_variance_of_le_one

/-- info: 'MathFinLib.mpMeasure_Iio_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpMeasure_Iio_zero

/-- info: 'MathFinLib.mpMeasure_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpMeasure_singleton_zero

/-- info: 'MathFinLib.mpUpperEdge_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpUpperEdge_const_mul

/-- info: 'MathFinLib.mpUpperEdge_eq_variance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpUpperEdge_eq_variance_iff

/-- info: 'MathFinLib.mpUpperEdge_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpUpperEdge_inv

/-- info: 'MathFinLib.mpUpperEdge_sub_mpLowerEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpUpperEdge_sub_mpLowerEdge

/-- info: 'MathFinLib.mul_le_dotProduct_mulVec_equicorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mul_le_dotProduct_mulVec_equicorrelated

/-- info: 'MathFinLib.mul_measure_le_martingaleTransform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mul_measure_le_martingaleTransform_le

/-- info: 'MathFinLib.natDegree_bsSpotPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.natDegree_bsSpotPoly_eq

/-- info: 'MathFinLib.neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice

/-- info: 'MathFinLib.newtonSeq_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.newtonSeq_tendsto_root

/-- info: 'MathFinLib.newtonStep_quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.newtonStep_quadratic_error

/-- info: 'MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM

/-- info: 'MathFinLib.noArbitrage_horizonSpot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_horizonSpot_iff

/-- info: 'MathFinLib.noArbitrage_iff_existsUnique_dynamicLogOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_iff_existsUnique_dynamicLogOptimal

/-- info: 'MathFinLib.noArbitrage_iff_exists_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_iff_exists_isEMM

/-- info: 'MathFinLib.noArbitrage_iff_noArbitrageLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_iff_noArbitrageLocal

/-- info: 'MathFinLib.noArbitrage_of_emm_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_of_emm_multi

/-- info: 'MathFinLib.noSemistaticArbitrage_iff_calibrated_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noSemistaticArbitrage_iff_calibrated_of_finite

/-- info: 'MathFinLib.noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite

/-- info: 'MathFinLib.noSemistaticArbitrage_of_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noSemistaticArbitrage_of_calibrated

/-- info: 'MathFinLib.normalizedSpread_hasLaw_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.normalizedSpread_hasLaw_std

/-- info: 'MathFinLib.not_differentiableAt_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_differentiableAt_jumpDiffusionCallPrice_strike

/-- info: 'MathFinLib.not_exists_isCoherentRiskMeasure_log_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_exists_isCoherentRiskMeasure_log_acceptance

/-- info: 'MathFinLib.not_exists_isCopula_frechetLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_exists_isCopula_frechetLower

/-- info: 'MathFinLib.not_exists_nonneg_lattice_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_exists_nonneg_lattice_scheme

/-- info: 'MathFinLib.not_hasArbitrageMultiState_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_hasArbitrageMultiState_two_iff

/-- info: 'MathFinLib.not_isElicitable_expectedShortfall_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_isElicitable_expectedShortfall_integrable

/-- info: 'MathFinLib.not_tendsto_qdfpK12_endpoint_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_tendsto_qdfpK12_endpoint_holder

/-- info: 'MathFinLib.nthMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.nthMoment_terminal

/-- info: 'MathFinLib.nullSingletonClass_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.nullSingletonClass_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.numeraireMeasure_wiener_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure_wiener_isBrownianOn

/-- info: 'MathFinLib.objective_lt_at_expIntensityQuote_cara' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.objective_lt_at_expIntensityQuote_cara

/-- info: 'MathFinLib.objective_lt_at_expIntensityQuote_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.objective_lt_at_expIntensityQuote_riskNeutral

/-- info: 'MathFinLib.ofReal_exp_le_jumpDiffusionIncrementLaw_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ofReal_exp_le_jumpDiffusionIncrementLaw_singleton

/-- info: 'MathFinLib.omegaRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.omegaRatio

/-- info: 'MathFinLib.omegaRatio_eq_value_call_div_value_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.omegaRatio_eq_value_call_div_value_put

/-- info: 'MathFinLib.oneFactorPD_tendsto_pi_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactorPD_tendsto_pi_one

/-- info: 'MathFinLib.oneFactorPD_tendsto_pi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactorPD_tendsto_pi_zero

/-- info: 'MathFinLib.oneFactorPD_tendsto_rho_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactorPD_tendsto_rho_one_eq

/-- info: 'MathFinLib.oneFactorPD_tendsto_rho_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactorPD_tendsto_rho_one_gt

/-- info: 'MathFinLib.oneFactorPD_tendsto_rho_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactorPD_tendsto_rho_one_lt

/-- info: 'MathFinLib.oneFactorPD_tendsto_rho_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactorPD_tendsto_rho_zero

/-- info: 'MathFinLib.oneFactor_measureReal_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_default

/-- info: 'MathFinLib.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula

/-- info: 'MathFinLib.oneFactor_measureReal_iInter_default_of_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_iInter_default_of_thresholds

/-- info: 'MathFinLib.oneFactor_measureReal_inter_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_inter_default

/-- info: 'MathFinLib.oneFactor_measureReal_inter_default_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_inter_default_sub_mul

/-- info: 'MathFinLib.oneFactor_measureReal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_le

/-- info: 'MathFinLib.oneFactor_measureReal_lossFraction_eq_choose_integral_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_lossFraction_eq_choose_integral_pow

/-- info: 'MathFinLib.one_add_jump_stochasticLog_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.one_add_jump_stochasticLog_ae_eq

/-- info: 'MathFinLib.one_le_gainToPain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.one_le_gainToPain_iff

/-- info: 'MathFinLib.one_sub_div_le_prob_healthFactorV2_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.one_sub_div_le_prob_healthFactorV2_lt_one

/-- info: 'MathFinLib.ouSigmaSqFromVar_variance_ouStepResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ouSigmaSqFromVar_variance_ouStepResidual

/-- info: 'MathFinLib.ouStepResidual_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ouStepResidual_hasLaw

/-- info: 'MathFinLib.parSwapRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.parSwapRate

/-- info: 'MathFinLib.pathwiseDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseDeltaPayoff_mean

/-- info: 'MathFinLib.pathwiseDelta_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseDelta_deriv

/-- info: 'MathFinLib.pathwiseRho_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseRho_call

/-- info: 'MathFinLib.payerSwapValue_zcbPrice_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.payerSwapValue_zcbPrice_eq_zero_iff

/-- info: 'MathFinLib.performanceRatios_leverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.performanceRatios_leverage

/-- info: 'MathFinLib.perturbedRuinRate_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.perturbedRuinRate_pos_iff

/-- info: 'MathFinLib.perturbed_ruin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.perturbed_ruin_le

/-- info: 'MathFinLib.piecewiseLinear_eq_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.piecewiseLinear_eq_knot

/-- info: 'MathFinLib.piecewiseLinear_eq_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.piecewiseLinear_eq_segment

/-- info: 'MathFinLib.portfolioVarTwo_at_minVarWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolioVarTwo_at_minVarWeight

/-- info: 'MathFinLib.portfolioVarTwo_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolioVarTwo_eq_dotProduct

/-- info: 'MathFinLib.portfolioVarTwo_eq_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolioVarTwo_eq_quad

/-- info: 'MathFinLib.portfolioVarTwo_eq_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolioVarTwo_eq_variance

/-- info: 'MathFinLib.portfolioVarTwo_ge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolioVarTwo_ge_min

/-- info: 'MathFinLib.posSemidef_equicorrelationMatrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.posSemidef_equicorrelationMatrix_iff

/-- info: 'MathFinLib.powerForward_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.powerForward_price

/-- info: 'MathFinLib.predictablePart_eq_zero_through_snellContactOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablePart_eq_zero_through_snellContactOn

/-- info: 'MathFinLib.predictablePart_scheduledSnell_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablePart_scheduledSnell_antitone

/-- info: 'MathFinLib.predictablyReplicates_iff_forall_isEMM_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablyReplicates_iff_forall_isEMM_integral_eq

/-- info: 'MathFinLib.predictablySuperhedges_iff_forall_condExp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablySuperhedges_iff_forall_condExp_le

/-- info: 'MathFinLib.prefersEU_affine_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prefersEU_affine_invariant

/-- info: 'MathFinLib.prefersEU_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prefersEU_continuity

/-- info: 'MathFinLib.prefersEU_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prefersEU_independence

/-- info: 'MathFinLib.price_bond_forward_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_bond_forward_eq_zero_iff

/-- info: 'MathFinLib.price_cumDividendParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_cumDividendParity

/-- info: 'MathFinLib.price_exDividend_barrierOption_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_exDividend_barrierOption_of_isPricingMeasure

/-- info: 'MathFinLib.price_exDividend_binaryBarrier_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_exDividend_binaryBarrier_of_isPricingMeasure

/-- info: 'MathFinLib.price_fixedFlows_expNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_fixedFlows_expNumeraire

/-- info: 'MathFinLib.price_insuredMarket_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_insuredMarket_tilted

/-- info: 'MathFinLib.price_twoAssetMarket_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_twoAssetMarket_pay

/-- info: 'MathFinLib.pricedReturn_le_of_kkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pricedReturn_le_of_kkt

/-- info: 'MathFinLib.prob_blackCoxDefaultTime_le_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_blackCoxDefaultTime_le_eq_blackCoxPD

/-- info: 'MathFinLib.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD

/-- info: 'MathFinLib.prob_exists_pathAssets_le_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_exists_pathAssets_le_eq_blackCoxPD

/-- info: 'MathFinLib.prob_healthFactorV1_lt_one_eq_kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_healthFactorV1_lt_one_eq_kmvPD

/-- info: 'MathFinLib.prob_healthFactorV2_lt_one_le_kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_healthFactorV2_lt_one_le_kmvPD

/-- info: 'MathFinLib.prob_lt_blackCoxDefaultTime_eq_one_sub_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_lt_blackCoxDefaultTime_eq_one_sub_blackCoxPD

/-- info: 'MathFinLib.ptCA_down_add_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ptCA_down_add_up

/-- info: 'MathFinLib.ptCA_down_monitored_full_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ptCA_down_monitored_full_life

/-- info: 'MathFinLib.ptDownOutCall_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ptDownOutCall_eq_image

/-- info: 'MathFinLib.ptDownOutCall_eq_image_printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ptDownOutCall_eq_image_printed

/-- info: 'MathFinLib.ptDownOutCall_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ptDownOutCall_scale

/-- info: 'MathFinLib.ptDownOutCall_zero_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ptDownOutCall_zero_barrier

/-- info: 'MathFinLib.putCall_parity_from_no_arbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.putCall_parity_from_no_arbitrage

/-- info: 'MathFinLib.quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile

/-- info: 'MathFinLib.quantile_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile_gaussianReal

/-- info: 'MathFinLib.quantile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile_le_iff

/-- info: 'MathFinLib.quantile_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile_map

/-- info: 'MathFinLib.quantoForward_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantoForward_of_gaussian

/-- info: 'MathFinLib.quantoOption_eq_blackOnQuantoForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantoOption_eq_blackOnQuantoForward

/-- info: 'MathFinLib.real_singleton_tilted_mem_pricingProbVectorsForGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.real_singleton_tilted_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.realisedCorrelation_eq_pairAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.realisedCorrelation_eq_pairAverage

/-- info: 'MathFinLib.realisedCorrelation_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.realisedCorrelation_equicorrelation

/-- info: 'MathFinLib.reflectionPrincipleEquivBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.reflectionPrincipleEquivBelow

/-- info: 'MathFinLib.reflection_principle_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.reflection_principle_card

/-- info: 'MathFinLib.relativeDrawdown_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.relativeDrawdown_const_mul

/-- info: 'MathFinLib.relativeRiskAversion_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.relativeRiskAversion_affine

/-- info: 'MathFinLib.relativeRiskAversion_crraUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.relativeRiskAversion_crraUtility

/-- info: 'MathFinLib.relativeRiskAversion_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.relativeRiskAversion_log

/-- info: 'MathFinLib.replicating_payoff_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.replicating_payoff_down

/-- info: 'MathFinLib.replicating_payoff_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.replicating_payoff_up

/-- info: 'MathFinLib.replicating_portfolio_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.replicating_portfolio_cost

/-- info: 'MathFinLib.representingSet_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.representingSet_expectedShortfall

/-- info: 'MathFinLib.reversionary_annuity_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.reversionary_annuity_eq_value

/-- info: 'MathFinLib.rho_lt_one_of_pairMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.rho_lt_one_of_pairMass_nonneg

/-- info: 'MathFinLib.riskParityWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.riskParityWeightTwo

/-- info: 'MathFinLib.riskRepresentingDensities_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.riskRepresentingDensities_expectedShortfall

/-- info: 'MathFinLib.risk_parity_equal_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.risk_parity_equal_contribution

/-- info: 'MathFinLib.robustGainUtilityValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.robustGainUtilityValue

/-- info: 'MathFinLib.robust_duality_localizedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.robust_duality_localizedGains

/-- info: 'MathFinLib.rockafellarUryasev_add_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.rockafellarUryasev_add_of_gap

/-- info: 'MathFinLib.rollSpread_eq_two_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.rollSpread_eq_two_mul_sqrt

/-- info: 'MathFinLib.sSup_mem_localMartingaleValues_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sSup_mem_localMartingaleValues_iff

/-- info: 'MathFinLib.sabrATMVol_black_futures_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_black_futures_price

/-- info: 'MathFinLib.sabrATMVol_bsCallFormula_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_bsCallFormula_delta_chainRule

/-- info: 'MathFinLib.sabrATMVol_bsCallFormula_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_bsCallFormula_vega_chainRule

/-- info: 'MathFinLib.sabrATMVol_marketPrice_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_marketPrice_delta_chainRule

/-- info: 'MathFinLib.sabrATMVol_marketPrice_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_marketPrice_vega_chainRule

/-- info: 'MathFinLib.sabrImpliedVol_bsCallFormula_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrImpliedVol_bsCallFormula_delta_chainRule

/-- info: 'MathFinLib.sabrImpliedVol_bsCallFormula_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrImpliedVol_bsCallFormula_vega_chainRule

/-- info: 'MathFinLib.sabrImpliedVol_marketPrice_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrImpliedVol_marketPrice_delta_chainRule

/-- info: 'MathFinLib.sabrImpliedVol_marketPrice_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrImpliedVol_marketPrice_vega_chainRule

/-- info: 'MathFinLib.saccrEAD_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.saccrEAD_mono

/-- info: 'MathFinLib.saccrEAD_netted_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.saccrEAD_netted_le_sum

/-- info: 'MathFinLib.sampleSharpe_eq_sharpeRatio_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sampleSharpe_eq_sharpeRatio_sample

/-- info: 'MathFinLib.schwartzFuturesPrice_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzFuturesPrice_eq_formula

/-- info: 'MathFinLib.schwartzFuturesPrice_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzFuturesPrice_eq_integral

/-- info: 'MathFinLib.schwartzSmithChiXi_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithChiXi_covariance

/-- info: 'MathFinLib.schwartzSmithChi_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithChi_hasLaw

/-- info: 'MathFinLib.schwartzSmithExpectedSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithExpectedSpot

/-- info: 'MathFinLib.schwartzSmithFuturesPrice_eq_spotMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithFuturesPrice_eq_spotMean

/-- info: 'MathFinLib.schwartzSmithLogSpot_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithLogSpot_hasLaw

/-- info: 'MathFinLib.schwartzSmithMarket_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithMarket_isPricingMeasure

/-- info: 'MathFinLib.secondMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.secondMoment_terminal

/-- info: 'MathFinLib.second_FTAP_single_period_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.second_FTAP_single_period_complete

/-- info: 'MathFinLib.semimartingaleDist_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_comm

/-- info: 'MathFinLib.semimartingaleDist_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_eq_zero_iff

/-- info: 'MathFinLib.semimartingaleDist_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_ne_top

/-- info: 'MathFinLib.semimartingaleDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_triangle

/-- info: 'MathFinLib.semistaticExponentialHedge_duality_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semistaticExponentialHedge_duality_of_finite

/-- info: 'MathFinLib.semistaticSuperhedging_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semistaticSuperhedging_isLeast

/-- info: 'MathFinLib.sharpeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpeRatio

/-- info: 'MathFinLib.sharpeRatio_scaleT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpeRatio_scaleT

/-- info: 'MathFinLib.sharpeRatio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpeRatio_scale_invariant

/-- info: 'MathFinLib.sharpeSqTwo_critical_iff_crossProduct_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpeSqTwo_critical_iff_crossProduct_FOC

/-- info: 'MathFinLib.sharpe_le_of_covariance_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpe_le_of_covariance_proportional

/-- info: 'MathFinLib.shoutFloorAtmPut_eq_marketPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.shoutFloorAtmPut_eq_marketPut

/-- info: 'MathFinLib.shoutFloor_g_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.shoutFloor_g_strictMonoOn

/-- info: 'MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk

/-- info: 'MathFinLib.sigmaMartingaleLaws_subset_separatingLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sigmaMartingaleLaws_subset_separatingLaws

/-- info: 'MathFinLib.snellContactOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellContactOn

/-- info: 'MathFinLib.snellContactOn_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellContactOn_optimal

/-- info: 'MathFinLib.snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope

/-- info: 'MathFinLib.snellEnvelope_discounted_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope_discounted_bermudanPrice

/-- info: 'MathFinLib.snellEnvelope_doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope_doob_decomposition

/-- info: 'MathFinLib.snellEnvelope_optimalStopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope_optimalStopping

/-- info: 'MathFinLib.snellLargestTime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellLargestTime_le

/-- info: 'MathFinLib.snellLargestTime_stopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellLargestTime_stopping

/-- info: 'MathFinLib.snell_ae_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snell_ae_eq_snellEnvelope

/-- info: 'MathFinLib.sortinoRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sortinoRatio

/-- info: 'MathFinLib.spearmanRho_fgmCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.spearmanRho_fgmCopula

/-- info: 'MathFinLib.spectralRiskMeasure_sum_esSpectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.spectralRiskMeasure_sum_esSpectrum

/-- info: 'MathFinLib.spectralRisk_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.spectralRisk_translation

/-- info: 'MathFinLib.spotStrikeProxy_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.spotStrikeProxy_firstOrder

/-- info: 'MathFinLib.sraffaOwnRate_eq_of_price_forward_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sraffaOwnRate_eq_of_price_forward_eq_zero

/-- info: 'MathFinLib.stateprice_call_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stateprice_call_butterfly_nonneg

/-- info: 'MathFinLib.stdDevPrinciple_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stdDevPrinciple_add_le

/-- info: 'MathFinLib.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.stdDevPrinciple_eq_valueAtRisk_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stdDevPrinciple_eq_valueAtRisk_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.stdDevPrinciple_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stdDevPrinciple_not_monotone

/-- info: 'MathFinLib.stochInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stochInt

/-- info: 'MathFinLib.stochasticExp_jumpDiffusion_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stochasticExp_jumpDiffusion_ae_eq

/-- info: 'MathFinLib.stochasticExp_mul_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stochasticExp_mul_ae_eq

/-- info: 'MathFinLib.stoppedKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stoppedKernel

/-- info: 'MathFinLib.stoppingValue_valuedIn_range_eq_integral_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stoppingValue_valuedIn_range_eq_integral_snellEnvelope

/-- info: 'MathFinLib.storageForward_from_no_arbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.storageForward_from_no_arbitrage

/-- info: 'MathFinLib.strictAntiOn_integral_tranchePayoff_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_integral_tranchePayoff_base

/-- info: 'MathFinLib.strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le

/-- info: 'MathFinLib.strictAntiOn_largePoolLossDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_largePoolLossDensity

/-- info: 'MathFinLib.strictAntiOn_largePoolLossDensity_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_largePoolLossDensity_half

/-- info: 'MathFinLib.strictAntiOn_largePoolLossDensity_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_largePoolLossDensity_of_half_lt

/-- info: 'MathFinLib.strictAnti_bondPortfolioValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAnti_bondPortfolioValue

/-- info: 'MathFinLib.strictConvexOn_bsCallPrice_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_bsCallPrice_K

/-- info: 'MathFinLib.strictConvexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_integral_call

/-- info: 'MathFinLib.strictConvexOn_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_jumpDiffusionCallPrice_strike

/-- info: 'MathFinLib.strictConvexOn_marketPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_marketPrice_S

/-- info: 'MathFinLib.strictMonoOn_bsCallFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_bsCallFormula_sigma

/-- info: 'MathFinLib.strictMonoOn_integral_posPart_oneFactorPD_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_integral_posPart_oneFactorPD_sub

/-- info: 'MathFinLib.strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge

/-- info: 'MathFinLib.strictMonoOn_largePoolLossDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_largePoolLossDensity

/-- info: 'MathFinLib.strictMonoOn_largePoolLossDensity_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_largePoolLossDensity_half

/-- info: 'MathFinLib.strictMonoOn_largePoolLossDensity_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_largePoolLossDensity_of_half_lt

/-- info: 'MathFinLib.strictlyElicits_expectileLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictlyElicits_expectileLoss

/-- info: 'MathFinLib.strictlyElicits_fisslerZiegelExpScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictlyElicits_fisslerZiegelExpScore

/-- info: 'MathFinLib.strictlyElicits_pinballLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictlyElicits_pinballLoss

/-- info: 'MathFinLib.stronglyMeasurable_leftProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stronglyMeasurable_leftProcess

/-- info: 'MathFinLib.studentTCopula_real_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTCopula_real_Iic

/-- info: 'MathFinLib.studentTPair_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTPair_eq_map

/-- info: 'MathFinLib.studentTTailDependence_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTTailDependence_pos

/-- info: 'MathFinLib.stulzCallMaxPrice_zero_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stulzCallMaxPrice_zero_strike

/-- info: 'MathFinLib.stulz_call_max_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stulz_call_max_price

/-- info: 'MathFinLib.stulz_call_min_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stulz_call_min_price

/-- info: 'MathFinLib.sub_certaintyEquivalent_caraUtility_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sub_certaintyEquivalent_caraUtility_gaussianReal

/-- info: 'MathFinLib.sumInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sumInt

/-- info: 'MathFinLib.sum_componentVaR_eq_valueAtRisk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_componentVaR_eq_valueAtRisk_sub

/-- info: 'MathFinLib.sum_deriv_keyRate_eq_deriv_bondPriceDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_deriv_keyRate_eq_deriv_bondPriceDisc

/-- info: 'MathFinLib.sum_div_logOptimal_eq_capital_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_div_logOptimal_eq_capital_div

/-- info: 'MathFinLib.sum_jointMigration_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_jointMigration_left

/-- info: 'MathFinLib.sum_jointMigration_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_jointMigration_right

/-- info: 'MathFinLib.sum_mul_beta_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_mul_beta_eq_one

/-- info: 'MathFinLib.sum_mul_eq_capital_of_mem_wealthsFromGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_mul_eq_capital_of_mem_wealthsFromGains

/-- info: 'MathFinLib.superhedgingPriceForGains_isLUB_quoteCalibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.superhedgingPriceForGains_isLUB_quoteCalibrated

/-- info: 'MathFinLib.superhedgingPrice_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.superhedgingPrice_isLUB

/-- info: 'MathFinLib.supermartingale_snell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.supermartingale_snell

/-- info: 'MathFinLib.support_mpMeasure_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.support_mpMeasure_of_le_one

/-- info: 'MathFinLib.support_mpMeasure_of_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.support_mpMeasure_of_one_lt

/-- info: 'MathFinLib.survivalFromIntensity_const_eq_survivalProbability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survivalFromIntensity_const_eq_survivalProbability

/-- info: 'MathFinLib.survivalFromIntensity_lossHazard_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survivalFromIntensity_lossHazard_split

/-- info: 'MathFinLib.survivalFunction_lifeTable_rating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survivalFunction_lifeTable_rating

/-- info: 'MathFinLib.survival_probability_eq_Phi_distanceToDefault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survival_probability_eq_Phi_distanceToDefault

/-- info: 'MathFinLib.survival_strictAnti_of_pos_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survival_strictAnti_of_pos_hazard

/-- info: 'MathFinLib.survive_eq_exp_neg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survive_eq_exp_neg_integral

/-- info: 'MathFinLib.survive_eq_exp_neg_integral_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survive_eq_exp_neg_integral_force

/-- info: 'MathFinLib.survive_gompertz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survive_gompertz

/-- info: 'MathFinLib.swaption_payer_receiver_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.swaption_payer_receiver_parity

/-- info: 'MathFinLib.tailExpMomentIndex_expSpreadLaw_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tailExpMomentIndex_expSpreadLaw_eq_min

/-- info: 'MathFinLib.tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tailExpMomentIndex_expSpreadLaw_eq_of_forall_eventually_le_exp

/-- info: 'MathFinLib.tailExpMomentIndex_expSpreadLaw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tailExpMomentIndex_expSpreadLaw_le

/-- info: 'MathFinLib.tailExpMomentIndex_expSpreadLaw_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tailExpMomentIndex_expSpreadLaw_le_ofReal

/-- info: 'MathFinLib.tendstoInDistribution_crr_logSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_crr_logSpot

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval

/-- info: 'MathFinLib.tendstoInDistribution_twoAsset_logSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_twoAsset_logSpot

/-- info: 'MathFinLib.tendstoUcp_productSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUcp_productSum

/-- info: 'MathFinLib.tendstoUniformly_empiricalCDF_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUniformly_empiricalCDF_ae

/-- info: 'MathFinLib.tendstoUniformly_walkStoppingValue_stoppingValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUniformly_walkStoppingValue_stoppingValue

/-- info: 'MathFinLib.tendsto_bgkDownOutCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bgkDownOutCall

/-- info: 'MathFinLib.tendsto_bisectMid_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bisectMid_valueAtRisk

/-- info: 'MathFinLib.tendsto_bsCallPrice_S_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallPrice_S_atTop

/-- info: 'MathFinLib.tendsto_bsCallPrice_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallPrice_payoff

/-- info: 'MathFinLib.tendsto_bsCallPrice_sigma_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallPrice_sigma_atTop

/-- info: 'MathFinLib.tendsto_bsPutFormula_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsPutFormula_payoff

/-- info: 'MathFinLib.tendsto_call_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_call_spread

/-- info: 'MathFinLib.tendsto_call_spread_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_call_spread_left

/-- info: 'MathFinLib.tendsto_claytonCopulaFun_diag_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_claytonCopulaFun_diag_div

/-- info: 'MathFinLib.tendsto_cleanPrice_coupon_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_cleanPrice_coupon_date

/-- info: 'MathFinLib.tendsto_crr_drift_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_crr_drift_quotient

/-- info: 'MathFinLib.tendsto_dirtyPrice_coupon_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_dirtyPrice_coupon_date

/-- info: 'MathFinLib.tendsto_expectedShortfall_div_valueAtRisk_expMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_expectedShortfall_div_valueAtRisk_expMeasure

/-- info: 'MathFinLib.tendsto_expectedShortfall_div_valueAtRisk_lomaxMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_expectedShortfall_div_valueAtRisk_lomaxMeasure

/-- info: 'MathFinLib.tendsto_exponentialBuyerPrice_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_exponentialBuyerPrice_atTop

/-- info: 'MathFinLib.tendsto_exponentialSellerPrice_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_exponentialSellerPrice_atTop

/-- info: 'MathFinLib.tendsto_fdExplicitStep_bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_fdExplicitStep_bsCallPrice

/-- info: 'MathFinLib.tendsto_fraForwardRate_spotCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_fraForwardRate_spotCurve

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_lowerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_lowerTail

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_real_Iic_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_real_Iic_neg_one

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_real_Iic_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_real_Iic_one

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_real_Iic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_real_Iic_zero

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_upperTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_upperTail

/-- info: 'MathFinLib.tendsto_integral_tranchePayoff_oneFactorLossFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_integral_tranchePayoff_oneFactorLossFraction

/-- info: 'MathFinLib.tendsto_integral_tranchePayoff_oneFactorLossFraction_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_integral_tranchePayoff_oneFactorLossFraction_recovery

/-- info: 'MathFinLib.tendsto_juValueRaw_zero_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_juValueRaw_zero_rate

/-- info: 'MathFinLib.tendsto_lintegral_edist_of_tendsto_adaptedDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_lintegral_edist_of_tendsto_adaptedDist

/-- info: 'MathFinLib.tendsto_marketCallPrice_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_marketCallPrice_sigma_zero

/-- info: 'MathFinLib.tendsto_martingaleTransportCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_martingaleTransportCost

/-- info: 'MathFinLib.tendsto_measure_exists_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_measure_exists_le_sum

/-- info: 'MathFinLib.tendsto_measure_leftSum_localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_measure_leftSum_localItoMod

/-- info: 'MathFinLib.tendsto_mpLowerEdge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_mpLowerEdge_one

/-- info: 'MathFinLib.tendsto_mpLowerEdge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_mpLowerEdge_zero

/-- info: 'MathFinLib.tendsto_mpUpperEdge_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_mpUpperEdge_atTop

/-- info: 'MathFinLib.tendsto_mpUpperEdge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_mpUpperEdge_zero

/-- info: 'MathFinLib.tendsto_of_renewal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_of_renewal

/-- info: 'MathFinLib.tendsto_of_tendsto_adaptedDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_of_tendsto_adaptedDist

/-- info: 'MathFinLib.tendsto_oneFactorLossFraction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_oneFactorLossFraction_ae

/-- info: 'MathFinLib.tendsto_pow_iff_tendsto_nat_mul_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_pow_iff_tendsto_nat_mul_tail

/-- info: 'MathFinLib.tendsto_qdfpK12_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_qdfpK12_endpoint

/-- info: 'MathFinLib.tendsto_qdfpK12_endpoint_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_qdfpK12_endpoint_holder

/-- info: 'MathFinLib.tendsto_quantile_of_tendstoInDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_quantile_of_tendstoInDistribution

/-- info: 'MathFinLib.tendsto_quantile_of_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_quantile_of_tendsto_ae

/-- info: 'MathFinLib.tendsto_realizedVariance_gbm_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_realizedVariance_gbm_L2

/-- info: 'MathFinLib.tendsto_sabrFKOmega0_beta_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_sabrFKOmega0_beta_one

/-- info: 'MathFinLib.tendsto_sabrFKOmega0_nu_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_sabrFKOmega0_nu_zero

/-- info: 'MathFinLib.tendsto_sabrFKOmega0_nu_zero_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_sabrFKOmega0_nu_zero_atm

/-- info: 'MathFinLib.tendsto_sabrFKY_beta_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_sabrFKY_beta_one

/-- info: 'MathFinLib.tendsto_sabrImpliedVol_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_sabrImpliedVol_atm

/-- info: 'MathFinLib.tendsto_studentTCopula_lowerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_studentTCopula_lowerTail

/-- info: 'MathFinLib.tendsto_studentTCopula_upperTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_studentTCopula_upperTail

/-- info: 'MathFinLib.tendsto_stulzCallMaxPrice_zero_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_stulzCallMaxPrice_zero_strike

/-- info: 'MathFinLib.tendsto_stulzCallMax_zero_strike_betterOfTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_stulzCallMax_zero_strike_betterOfTwo

/-- info: 'MathFinLib.tendsto_valueAtRisk_oneFactorLossFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_valueAtRisk_oneFactorLossFraction

/-- info: 'MathFinLib.tendsto_value_lifeAnnuityFlows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_value_lifeAnnuityFlows

/-- info: 'MathFinLib.tendsto_value_termInsurance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_value_termInsurance

/-- info: 'MathFinLib.tendsto_vasicekBondFormula_zero_meanReversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_vasicekBondFormula_zero_meanReversion

/-- info: 'MathFinLib.tendsto_vasicekYield_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_vasicekYield_atTop

/-- info: 'MathFinLib.tendsto_vasicekYield_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_vasicekYield_nhdsGT_zero

/-- info: 'MathFinLib.termInsurance_add_pureEndowment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.termInsurance_add_pureEndowment_eq

/-- info: 'MathFinLib.terminalMarginalGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.terminalMarginalGains

/-- info: 'MathFinLib.tfae_hasFatouProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tfae_hasFatouProperty

/-- info: 'MathFinLib.tfae_sigmaMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tfae_sigmaMartingaleLaws

/-- info: 'MathFinLib.thresholdMatrix_gaussianThresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.thresholdMatrix_gaussianThresholds

/-- info: 'MathFinLib.thresholdMatrix_mem_rowStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.thresholdMatrix_mem_rowStochastic

/-- info: 'MathFinLib.topologicalClosure_domain_malliavinDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.topologicalClosure_domain_malliavinDeriv

/-- info: 'MathFinLib.trackingVariance_mem_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trackingVariance_mem_bounds

/-- info: 'MathFinLib.tradedGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tradedGains

/-- info: 'MathFinLib.tradedGainsSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tradedGainsSubmodule

/-- info: 'MathFinLib.transportCost_le_adaptedDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.transportCost_le_adaptedDist

/-- info: 'MathFinLib.transportCost_le_semimartingaleDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.transportCost_le_semimartingaleDist

/-- info: 'MathFinLib.treynorRatio_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.treynorRatio_scale_invariant

/-- info: 'MathFinLib.triangleNoArb_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.triangleNoArb_iff

/-- info: 'MathFinLib.triangleNoArb_solve_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.triangleNoArb_solve_third

/-- info: 'MathFinLib.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_isPricingMeasure

/-- info: 'MathFinLib.trim_eq_of_martingale_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_martingale_of_pricePath

/-- info: 'MathFinLib.trim_eq_of_vectorMartingales_of_orthogonal_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_vectorMartingales_of_orthogonal_eq_zero

/-- info: 'MathFinLib.trinomialProbDownUp_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProbDownUp_nonneg_iff

/-- info: 'MathFinLib.trinomialProbMid_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProbMid_nonneg_iff

/-- info: 'MathFinLib.trinomialProb_bsStep_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_bsStep_mean

/-- info: 'MathFinLib.trinomialProb_bsStep_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_bsStep_variance

/-- info: 'MathFinLib.trinomialProb_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_classical

/-- info: 'MathFinLib.trinomialProb_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_mean

/-- info: 'MathFinLib.trinomialProb_mem_Icc_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_mem_Icc_classical

/-- info: 'MathFinLib.trinomialProb_mem_Icc_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_mem_Icc_of_window

/-- info: 'MathFinLib.trinomialProb_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_secondMoment

/-- info: 'MathFinLib.trinomialProb_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_sum

/-- info: 'MathFinLib.trinomialProb_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_unique

/-- info: 'MathFinLib.trinomial_exp_moment_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomial_exp_moment_of_isPricingMeasure

/-- info: 'MathFinLib.upCapture_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.upCapture_smul

/-- info: 'MathFinLib.valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk

/-- info: 'MathFinLib.valueAtRisk_add_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_affine

/-- info: 'MathFinLib.valueAtRisk_add_gt_of_paretoHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_gt_of_paretoHalf

/-- info: 'MathFinLib.valueAtRisk_add_le_iff_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_le_iff_of_hasGaussianLaw

/-- info: 'MathFinLib.valueAtRisk_add_le_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_le_of_hasGaussianLaw

/-- info: 'MathFinLib.valueAtRisk_add_of_comonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_of_comonotone

/-- info: 'MathFinLib.valueAtRisk_add_of_covariance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_of_covariance_eq

/-- info: 'MathFinLib.valueAtRisk_affine_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_affine_of_hasGaussianLaw

/-- info: 'MathFinLib.valueAtRisk_exceptionCount_binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_exceptionCount_binomial

/-- info: 'MathFinLib.valueAtRisk_gbm_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_gbm_loss

/-- info: 'MathFinLib.valueAtRisk_le_expectedShortfall_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_le_expectedShortfall_of_hasLaw_studentT

/-- info: 'MathFinLib.valueAtRisk_migrationLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_migrationLoss

/-- info: 'MathFinLib.valueAtRisk_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_mono

/-- info: 'MathFinLib.valueAtRisk_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_of_hasGaussianLaw

/-- info: 'MathFinLib.valueAtRisk_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.valueAtRisk_of_hasLaw_stdNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_of_hasLaw_stdNormal

/-- info: 'MathFinLib.valueAtRisk_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_of_hasLaw_studentT

/-- info: 'MathFinLib.valueAtRisk_portfolio_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_portfolio_add_le

/-- info: 'MathFinLib.valueAtRisk_portfolio_gaussian_eq_portfolioVaRN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_portfolio_gaussian_eq_portfolioVaRN

/-- info: 'MathFinLib.valueAtRisk_portfolio_gaussian_uncorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_portfolio_gaussian_uncorrelated

/-- info: 'MathFinLib.valueAtRisk_sum_bernoulli_superadditive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_sum_bernoulli_superadditive_iff

/-- info: 'MathFinLib.valueAtRisk_sum_le_of_capCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_sum_le_of_capCall

/-- info: 'MathFinLib.valueAtRisk_sum_le_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_sum_le_of_dual

/-- info: 'MathFinLib.valueAtRisk_sum_range_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_sum_range_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.valueFunction_satisfies_approxHJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueFunction_satisfies_approxHJ

/-- info: 'MathFinLib.value_binaryBarrier_asset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_binaryBarrier_asset

/-- info: 'MathFinLib.value_binaryBarrier_cash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_binaryBarrier_cash

/-- info: 'MathFinLib.value_digitalCall_eq_bboB1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_digitalCall_eq_bboB1

/-- info: 'MathFinLib.value_fixedFlows_strip_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_fixedFlows_strip_iff

/-- info: 'MathFinLib.value_fixedFlows_succ_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_fixedFlows_succ_eq_iff

/-- info: 'MathFinLib.value_lpPayoff_bs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_lpPayoff_bs_le

/-- info: 'MathFinLib.value_zeroCouponBond_vasicek_girsanov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_zeroCouponBond_vasicek_girsanov

/-- info: 'MathFinLib.varianceSwap_log_eq_QV_limit_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.varianceSwap_log_eq_QV_limit_value

/-- info: 'MathFinLib.variance_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_compoundSum_of_poissonCount

/-- info: 'MathFinLib.variance_gaussianPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_gaussianPair

/-- info: 'MathFinLib.variance_hedged_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_hedged_min_eq

/-- info: 'MathFinLib.variance_hedged_min_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_hedged_min_eq_beta

/-- info: 'MathFinLib.variance_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_id_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.variance_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_le_of_lagrangian_FOC

/-- info: 'MathFinLib.variance_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_sampleMean

/-- info: 'MathFinLib.variance_shock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_shock

/-- info: 'MathFinLib.variance_singleIndex_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_singleIndex_portfolio

/-- info: 'MathFinLib.variance_sub_eq_beta_sub_one_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_sub_eq_beta_sub_one_sq_add

/-- info: 'MathFinLib.variance_sub_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_sub_eq_zero_iff

/-- info: 'MathFinLib.variance_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_terminal

/-- info: 'MathFinLib.variance_two_asset_min_eq_zero_of_perfect_anticorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_two_asset_min_eq_zero_of_perfect_anticorr

/-- info: 'MathFinLib.vasicekBondFormula_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekBondFormula_solves_pde

/-- info: 'MathFinLib.vasicekBondPrice_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekBondPrice_condExp

/-- info: 'MathFinLib.vasicekBondPrice_girsanov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekBondPrice_girsanov

/-- info: 'MathFinLib.vasicekBondPrice_girsanov_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekBondPrice_girsanov_affine

/-- info: 'MathFinLib.vasicekSDEMean_at_halfLife' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekSDEMean_at_halfLife

/-- info: 'MathFinLib.vasicekShortRate_hasLaw_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekShortRate_hasLaw_gaussian

/-- info: 'MathFinLib.vasicekShortRate_hasLaw_girsanov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekShortRate_hasLaw_girsanov

/-- info: 'MathFinLib.vasicekYield_eq_nssSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekYield_eq_nssSlope

/-- info: 'MathFinLib.vectorItoIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vectorItoIsometryEquiv

/-- info: 'MathFinLib.vector_martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vector_martingale_representation

/-- info: 'MathFinLib.vnm_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vnm_representation

/-- info: 'MathFinLib.volSwapFairStrike_lt_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.volSwapFairStrike_lt_sqrt

/-- info: 'MathFinLib.volSwapValue_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.volSwapValue_forwardMeasure

/-- info: 'MathFinLib.wangTransform_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.wangTransform_one

/-- info: 'MathFinLib.wangTransform_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.wangTransform_zero

/-- info: 'MathFinLib.weakForwardUniqueConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.weakForwardUniqueConst

/-- info: 'MathFinLib.weakTransportCost_barycentreCost_eq_iInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.weakTransportCost_barycentreCost_eq_iInf

/-- info: 'MathFinLib.wealthsFromGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.wealthsFromGains

/-- info: 'MathFinLib.willowBeta_eq_sqrt_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowBeta_eq_sqrt_div

/-- info: 'MathFinLib.willowBeta_eq_sqrt_div'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowBeta_eq_sqrt_div'

/-- info: 'MathFinLib.willowMarginal_crossMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowMarginal_crossMoment

/-- info: 'MathFinLib.willowMarginal_crossMoment_eq_willowBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowMarginal_crossMoment_eq_willowBeta

/-- info: 'MathFinLib.willowMarginal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowMarginal_eq

/-- info: 'MathFinLib.willowMarginal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowMarginal_mass

/-- info: 'MathFinLib.willowMarginal_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowMarginal_mean

/-- info: 'MathFinLib.willowMarginal_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowMarginal_secondMoment

/-- info: 'MathFinLib.willowScaled_crossMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowScaled_crossMoment

/-- info: 'MathFinLib.willowScaled_crossMoment_eq_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowScaled_crossMoment_eq_integral_mul

/-- info: 'MathFinLib.willowScaled_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowScaled_secondMoment

/-- info: 'MathFinLib.willowScaled_secondMoment_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowScaled_secondMoment_eq_integral_sq

/-- info: 'MathFinLib.worstCase_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.worstCase_isLUB

/-- info: 'MathFinLib.zcbPrice_convexity_eq_time_to_maturity_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.zcbPrice_convexity_eq_time_to_maturity_sq

/-- info: 'MathFinLib.zcbPrice_duration_eq_time_to_maturity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.zcbPrice_duration_eq_time_to_maturity

/-- info: 'MeasureTheory.Filtration.tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Filtration.tradingSpan

/-- info: 'MeasureTheory.IsMeasurableAnalytic.exists_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.IsMeasurableAnalytic.exists_selection

/-- info: 'MeasureTheory.IsMeasurableAnalytic.of_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.IsMeasurableAnalytic.of_exists

/-- info: 'MeasureTheory.IsUpperSemianalytic.upperExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.IsUpperSemianalytic.upperExpectation

/-- info: 'MeasureTheory.Martingale.lintegral_iSup_le_posLog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Martingale.lintegral_iSup_le_posLog_le

/-- info: 'MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le

/-- info: 'MeasureTheory.Submartingale.lintegral_iSup_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.lintegral_iSup_rpow_le

/-- info: 'MeasureTheory.exists_selection_upperExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_selection_upperExpectation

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

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_hittingAfter_compl_Ioo_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_hittingAfter_compl_Ioo_ne_top

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log_nhdsGT_zero

/-- info: 'ProbabilityTheory.IsBrownianReal.integral_exitTime_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.integral_exitTime_Ioo

/-- info: 'ProbabilityTheory.IsBrownianReal.measureReal_exists_le_before_hittingAfter_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.measureReal_exists_le_before_hittingAfter_Ici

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

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.isMarkovMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.isMarkovMartingale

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

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_bsPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_bsPut

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.measurable_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.measurable_eval

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.toIsMeasurablePathPreBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.toIsMeasurablePathPreBrownian

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.waldExponential_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.waldExponential_isMartingale

/-- info: 'ProbabilityTheory.IsLocalMartingale.isPredictableProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsLocalMartingale.isPredictableProjection

/-- info: 'ProbabilityTheory.IsPreBrownianReal.ae_not_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.ae_not_differentiableAt

/-- info: 'ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici

/-- info: 'ProbabilityTheory.NoFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.NoFreeLunchVanishingRisk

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

/-- info: 'ProbabilityTheory.isProbabilityMeasure_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.isProbabilityMeasure_studentT

/-- info: 'ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths

/-- info: 'ProbabilityTheory.studentTPDFReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentTPDFReal_eq

/-- info: 'ProbabilityTheory.studentT_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentT_eq_withDensity

/-- info: 'ProbabilityTheory.studentT_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentT_one

/-- info: 'ProbabilityTheory.terminalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.terminalSpace

/-- info: 'StrictConcaveOn.strictMono_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StrictConcaveOn.strictMono_of_monotone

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

end MathFinLib.AxiomAuditGen
