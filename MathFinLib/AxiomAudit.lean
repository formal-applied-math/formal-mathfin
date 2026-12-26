/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib

/-!
# Axiom audit — the "axioms-clean" claim, build-enforced

The library's headline claim is that every `full` derivation is
`#print axioms`-clean: it depends only on the three standard Mathlib
axioms `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no extra
axioms.

This file turns that claim from a docstring assertion (in `docs/coverage.md`)
into a **build-enforced invariant**. Each `#guard_msgs in #print axioms`
block below pins the axiom dependencies of a headline / load-bearing
theorem. If any audited theorem ever picks up `sorryAx` (a `sorry` slipped
in) or a new axiom (a dependency changed), the `#guard_msgs` check fails and
**the build breaks**.

The audited set spans every area of the library — it is representative, not
exhaustive; extend it when a new load-bearing theorem lands. A theorem that
appears here is certified axioms-clean by `lake build`, not by assertion.

Note: pure-algebra theorems (closed by `ring`/`field_simp`) may legitimately
depend on a *subset* of the three (or none); those are pinned to their
actual set below. The invariant we enforce is "no `sorryAx`, no axiom
outside the standard three", which the pinned messages capture exactly.
-/

@[expose] public section

open MathFinLib.FilteredIto (simpleAssemblyT)
-- The `#guard_msgs` docstrings below are Lean's own output, matched as printed.
set_option linter.style.longLine false

namespace MathFinLib.AxiomAudit

/-! ## Black-Scholes core -/

/-- info: 'MathFinLib.bs_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_call_formula

/-- info: 'MathFinLib.bsPutFormula_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsPutFormula_eq_bsCallFormula

/-- info: 'MathFinLib.hasDerivAt_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallFormula_S

/-- info: 'MathFinLib.hasDerivAt_tau_deriv_deriv_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_tau_deriv_deriv_bsCallFormula_S

/-- info: 'MathFinLib.hasDerivAt_sigma_deriv_deriv_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_sigma_deriv_deriv_bsCallFormula_S

/-- info: 'MathFinLib.hasDerivAt_tau_deriv_bsCallFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_tau_deriv_bsCallFormula_sigma

/-- info: 'MathFinLib.hasDerivAt_deriv_deriv_bsCallFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_deriv_bsCallFormula_sigma

/-- info: 'MathFinLib.bs_pde_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_pde_holds

/-- info: 'MathFinLib.expected_terminal_eq_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expected_terminal_eq_forward

/-- info: 'MathFinLib.gsDividendSensitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsDividendSensitivity

/-- info: 'MathFinLib.spotStrikeProxy_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.spotStrikeProxy_firstOrder

/-! ## Monte Carlo Greeks and the Euler step -/

/-- info: 'MathFinLib.pathwiseDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseDeltaPayoff_mean

/-- info: 'MathFinLib.likelihoodRatioDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.likelihoodRatioDeltaPayoff_mean

/-- info: 'MathFinLib.pathwiseDelta_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseDelta_deriv

/-- info: 'MathFinLib.hasDerivAt_integral_discounted_pathAssets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_integral_discounted_pathAssets

/-- info: 'MathFinLib.hasDerivAt_marketPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_marketPrice_S

/-- info: 'MathFinLib.eulerGbmStep_mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eulerGbmStep_mean_eq

/-- info: 'MathFinLib.eulerGbmStep_variance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eulerGbmStep_variance_eq

/-- info: 'MathFinLib.eulerGbmStep_mean_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eulerGbmStep_mean_le_exact

/-- info: 'MathFinLib.eulerGbmStep_variance_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eulerGbmStep_variance_le_exact

/-! ## Gap and compound options -/

/-- info: 'MathFinLib.Contracts.BlackScholes.value_gapOption' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_gapOption

/-- info: 'MathFinLib.Contracts.BlackScholes.value_compoundOption' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_compoundOption

/-- info: 'MathFinLib.Contracts.BlackScholes.condExp_max_eq_bsDivOptionFormula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.condExp_max_eq_bsDivOptionFormula

/-- info: 'MathFinLib.Contracts.BlackScholes.price_gapOption_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_gapOption_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_gapCall_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_gapCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_gapPut_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_gapPut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_compoundOption_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_compoundOption_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.existsUnique_criticalPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.existsUnique_criticalPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.price_callOnCall_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_callOnCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.compoundOption_payoff_ae_eq_priceAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.compoundOption_payoff_ae_eq_priceAt

/-! ## Prices and rho read off the payoff -/

/-- info: 'MathFinLib.sum_mul_price_nonneg_of_payoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_mul_price_nonneg_of_payoff

/-- info: 'MathFinLib.hasDerivAt_discounted_integral_bsTerminal_r' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_discounted_integral_bsTerminal_r

/-- info: 'MathFinLib.pathwiseRho_call' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseRho_call

/-! ## Feynman–Kac → Black–Scholes-PDE keystone -/

/-- info: 'MathFinLib.FeynmanKacHeatEquation.feynmanU_heat_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.feynmanU_heat_equation

/-- info: 'MathFinLib.bsCallFormula_satisfies_bs_pde_via_feynmanKac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_satisfies_bs_pde_via_feynmanKac

/-! ## Garman normal form + consumer-side corollaries -/

/-- info: 'MathFinLib.bsCallFormula_eq_bsGarmanCallFormula_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_eq_bsGarmanCallFormula_standard

/-- info: 'MathFinLib.black_futures_price_eq_bsGarmanCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.black_futures_price_eq_bsGarmanCallFormula

/-- info: 'MathFinLib.bs_dividends_price_eq_bsGarmanCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_dividends_price_eq_bsGarmanCallFormula

/-! ## Gaussian MGF + lognormal moments -/

/-- info: 'MathFinLib.integral_exp_affine_gaussianPDFReal_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_affine_gaussianPDFReal_univ

/-- info: 'MathFinLib.nthMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.nthMoment_terminal

/-- info: 'MathFinLib.secondMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.secondMoment_terminal

/-- info: 'MathFinLib.variance_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_terminal

/-- info: 'MathFinLib.bsLogReturn_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsLogReturn_mean

/-! ## Exponential-discount principle + the rate-recovery retrofits -/

/-- info: 'MathFinLib.rate_eq_neg_log_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.rate_eq_neg_log_deriv

/-- info: 'MathFinLib.forwardRate_eq_neg_log_discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forwardRate_eq_neg_log_discount

/-! ## Static Girsanov: the risk-neutral measure derived -/

-- The Gaussian Esscher transform (Probability/Laws/Esscher, 2026-10-08): the static Girsanov change of
-- measure is its case N(0,1), and the jump layer uses it without jumps and for Merton's lognormal
-- jumps. A law whose moment-generating function is finite near 0 is fixed by that function near 0;
-- the case of every exponential moment also serves the exponential-martingale characterization of
-- Brownian motion.

/-- info: 'MathFinLib.measure_eq_of_mgf_id_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_mgf_id_eventuallyEq

/-- info: 'MathFinLib.measure_eq_of_mgf_id_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_mgf_id_eq

/-- info: 'MathFinLib.gaussianReal_tilted_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianReal_tilted_const_mul

/-- info: 'MathFinLib.gaussianReal_withDensity_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianReal_withDensity_exp

/-- info: 'MathFinLib.BSCallHyp.exists_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BSCallHyp.exists_of_physical

/-- info: 'MathFinLib.bsTerminal_physical_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsTerminal_physical_eq_riskNeutral

/-- info: 'MathFinLib.discounted_terminal_eq_S0_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_terminal_eq_S0_of_physical

/-- info: 'MathFinLib.bs_call_formula_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_call_formula_of_physical

/-- info: 'MathFinLib.discounted_physical_terminal_eq_S0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_physical_terminal_eq_S0

/-! ## Margrabe exchange option (first multivariate result) -/

/-- info: 'MathFinLib.margrabe_effective_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_effective_variance

/-- info: 'MathFinLib.exchange_payoff_eq_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exchange_payoff_eq_ratio

/-- info: 'MathFinLib.margrabeFormula_eq_bsGarmanCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabeFormula_eq_bsGarmanCallFormula

/-- info: 'MathFinLib.margrabe_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_parity

/-- info: 'MathFinLib.margrabe_price_via_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_price_via_call

/-! ## Convex pricing functional + FTAP / state-price wiring -/

/-- info: 'MathFinLib.statePricePricing_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.statePricePricing_convexOn

/-- info: 'MathFinLib.callPrice_finiteState_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.callPrice_finiteState_butterfly_nonneg

/-- info: 'MathFinLib.stateprice_call_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stateprice_call_butterfly_nonneg

/-! ## Binomial trees -/

/-- info: 'MathFinLib.bermudanCallPrice_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanCallPrice_eq_binomialPrice

/-! ## Two-asset binomial tree with correlated moves -/

/-- info: 'MathFinLib.pairMass_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pairMass_nonneg_iff

/-- info: 'MathFinLib.pairMass_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pairMass_covariance

/-- info: 'MathFinLib.pairFlipMeasure_map_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pairFlipMeasure_map_fst

/-- info: 'MathFinLib.pairFlipMeasure_eq_markovPathMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pairFlipMeasure_eq_markovPathMeasure

/-- info: 'MathFinLib.isPricingMeasure_pairFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_pairFlipMeasure

/-- info: 'MathFinLib.twoAssetPrice_oneStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.twoAssetPrice_oneStep

/-- info: 'MathFinLib.price_twoAssetMarket_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_twoAssetMarket_pay

/-! ## Variance swap (QV limit) -/

/-- info: 'MathFinLib.tendsto_expected_bsLogPrice_equipartition_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_expected_bsLogPrice_equipartition_sum

/-! ## L² quadratic variation of Brownian motion (Summit 1) + its in-probability corollary -/

/-- info: 'MathFinLib.QuadraticVariationL2.tendsto_qv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.QuadraticVariationL2.tendsto_qv

/-- info: 'MathFinLib.QuadraticVariationL2.tendstoInMeasure_qv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.QuadraticVariationL2.tendstoInMeasure_qv

/-! ## Expectation-form Itô / Feynman–Kac (the QV → ½f″ correction, from first principles) -/

/-- info: 'MathFinLib.FeynmanKacHeatEquation.heatConvolution_eq_add_integral_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.heatConvolution_eq_add_integral_deriv

/-- info: 'MathFinLib.FeynmanKacHeatEquation.expectation_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.expectation_ito

/-- info: 'MathFinLib.FeynmanKacHeatEquation.expectation_ito_isPreBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.expectation_ito_isPreBrownian

/-! ## Adapted Itô isometry (increment-independence cornerstone) -/

/-- info: 'MathFinLib.ItoIsometryAdapted.integral_adapted_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.integral_adapted_mul_increment

/-- info: 'MathFinLib.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq

/-- info: 'MathFinLib.ItoIsometryAdapted.ito_isometry_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.ito_isometry_discrete

/-- info: 'MathFinLib.ItoIsometryAdapted.ito_isometry_brownian_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.ito_isometry_brownian_self

/-- info: 'MathFinLib.ItoIsometryAdapted.integral_adapted_mul_increment_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.integral_adapted_mul_increment_sq

/-- info: 'MathFinLib.ItoIsometryAdapted.ito_isometry_discrete_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.ito_isometry_discrete_bilinear

/-! ## Predictable-rectangle pairing (inner-product core of the continuous Itô integral) -/

/-- info: 'MathFinLib.ItoIsometryAdapted.integral_adapted_mul_increment_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.integral_adapted_mul_increment_mul_increment

/-- info: 'MathFinLib.ItoIsometryAdapted.rect_increment_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.rect_increment_pairing

/-! ## The isometry core against a filtration (`IsFilteredPreBrownian`) -/

/-- info: 'MathFinLib.ItoIsometryAdapted.adapted_indepFun_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIsometryAdapted.adapted_indepFun_increment

/-! ## Continuous Itô integral as a CLM on `[0,T]` — the headline -/

/-- info: 'MathFinLib.FilteredIto.generateFrom_predictableRectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.generateFrom_predictableRectangles

/-- info: 'MathFinLib.FilteredIto.norm_itoAssemblyT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.norm_itoAssemblyT

/-- info: 'MathFinLib.FilteredIto.simpleAssemblyT_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.simpleAssemblyT_denseRange

/-- info: 'MathFinLib.FilteredIto.itoIntegralCLM_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralCLM_norm

/-! ## Unbounded-horizon `[0,∞)` Itô integral CLM (Summit B / B2) -/

/-- info: 'MathFinLib.FilteredIto.itoIntegralL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralL2_norm

/-! ## Process-level elementary Itô integral `t ↦ (V●B)_t` — genuine `L²` content -/

/-- info: 'MathFinLib.FilteredIto.memLp_itoSimpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.memLp_itoSimpleProcess

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_eq_itoSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_eq_itoSimple

/-! ## Keystone `∫₀ᵀ B dB = ½(B_T² − B₀² − T)` through the CLM (its first genuine consumer) -/

/-- info: 'MathFinLib.ItoIntegralBrownian.itoIntegralCLM_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralBrownian.itoIntegralCLM_brownian

/-! ## Discrete squaring identity (the pathwise Itô keystone) -/

/-- info: 'MathFinLib.discrete_squaring_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discrete_squaring_identity

/-! ## Itô's lemma for f(x) = x² — the L² continuous form (the QF-keystone) -/

/-- info: 'MathFinLib.itoSquared_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.itoSquared_L2_tendsto

/-- info: 'MathFinLib.itoSquared_L2_tendsto_div2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.itoSquared_L2_tendsto_div2

/-! ## Itô chain items 3-6: polynomial remainders, 2D Itô, GBM-SDE, BS-PDE -/

/-- info: 'MathFinLib.discrete_cubing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discrete_cubing_identity

/-- info: 'MathFinLib.discrete_ito_formula_2d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discrete_ito_formula_2d

/-- info: 'MathFinLib.hasDerivAt_gbmValue_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_gbmValue_space

/-- info: 'MathFinLib.discountedCallBrownian_heat_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedCallBrownian_heat_equation

/-! ## Margrabe BSCallHyp grounding (leap-3 closure via gaussian vector) -/

/-- info: 'MathFinLib.normalizedSpread_hasLaw_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.normalizedSpread_hasLaw_std

/-- info: 'MathFinLib.margrabe_bsCallHyp_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_bsCallHyp_of_gaussian

/-- info: 'MathFinLib.margrabe_price_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_price_of_gaussian

/-! ## Portfolio / risk / performance -/

/-- info: 'MathFinLib.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.isCoherentRiskMeasure_spectralRiskMeasure_sum_esSpectrum

/-- info: 'MathFinLib.integral_le_expectile_le_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.integral_le_expectile_le_expectedShortfall

/-- info: 'MathFinLib.isMinOn_expectedShortfall_iff_of_perfect_anticorr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.isMinOn_expectedShortfall_iff_of_perfect_anticorr

/-- info: 'MathFinLib.expectedShortfall_eq_integral_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.expectedShortfall_eq_integral_iff

/-- info: 'MathFinLib.sub_certaintyEquivalent_caraUtility_eq_riskAversion_mul_variance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.sub_certaintyEquivalent_caraUtility_eq_riskAversion_mul_variance

/-- info: 'MathFinLib.kellyEvenMoney_pricesBet_iff_betSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.kellyEvenMoney_pricesBet_iff_betSize

/-- info: 'MathFinLib.kellyMarket_position_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.kellyMarket_position_of_isPricingMeasure

/-- info: 'MathFinLib.kellyGrowth_prod_n_periods_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.kellyGrowth_prod_n_periods_le

/-- info: 'MathFinLib.variance_singleIndex_portfolio_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.variance_singleIndex_portfolio_eq_beta

/-- info: 'MathFinLib.capm_covariance_of_sharpeSqTwo_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.capm_covariance_of_sharpeSqTwo_critical

/-- info: 'MathFinLib.isMinOn_blLoss_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.isMinOn_blLoss_condExp

/-- info: 'MathFinLib.existsUnique_cml_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.existsUnique_cml_mix

/-- info: 'MathFinLib.portfolioVarTwo_ge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolioVarTwo_ge_min

/-- info: 'MathFinLib.sharpeRatio_affine_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpeRatio_affine_invariant

/-- info: 'MathFinLib.sampleSharpe_eq_sharpeRatio_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sampleSharpe_eq_sharpeRatio_sample

/-- info: 'MathFinLib.cagr_eq_log_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cagr_eq_log_form

/-- info: 'MathFinLib.annualizedVol_freq_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.annualizedVol_freq_rescale

/-- info: 'ProbabilityTheory.studentT_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentT_one

/-- info: 'ProbabilityTheory.studentTPDFReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentTPDFReal_eq

/-- info: 'ProbabilityTheory.cdf_studentT_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.cdf_studentT_neg

/-- info: 'ProbabilityTheory.cdf_studentT_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.cdf_studentT_pos

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_studentT

/-! ## Implied correlation and dispersion -/

/-- info: 'MathFinLib.indexVar_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indexVar_equicorrelation

/-- info: 'MathFinLib.indexVar_impliedCorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indexVar_impliedCorrelation

/-- info: 'MathFinLib.bossuProxy_eq_add_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bossuProxy_eq_add_gap

/-- info: 'MathFinLib.realisedCorrelation_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.realisedCorrelation_equicorrelation

/-! ## Certified cross-domain bridges -/

/-- info: 'MathFinLib.dotProduct_mulVec_diag_eq_herfindahl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_diag_eq_herfindahl

/-- info: 'MathFinLib.gompertz_cumHazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gompertz_cumHazard

/-! ## CRR → Black–Scholes characteristic-function convergence (the distributional CLT heart) -/

/-- info: 'MathFinLib.crr_tendsto_gaussian_inDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crr_tendsto_gaussian_inDistribution

/-! ## Continuous-time first FTAP (discounted GBM price is a Q-martingale) -/

/-- info: 'MathFinLib.discountedGBM_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedGBM_isMartingale

/-! ## Binomial pricing as discounted risk-neutral expectation (CRR→BS price bridge) -/

/-- info: 'MathFinLib.binomialPrice_eq_integral_convPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_eq_integral_convPow

/-! ## CRR → Black–Scholes call-price convergence (the named theorem) -/

/-- info: 'MathFinLib.binomialPrice_call_tendsto_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_call_tendsto_bs

/-! ## CRR → Black–Scholes call price in literal closed form `S₀Φ(d₁) − Ke^{−rT}Φ(d₂)` -/

/-- info: 'MathFinLib.binomialPrice_call_tendsto_bs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_call_tendsto_bs_closed

/-- info: 'MathFinLib.abs_binomialPrice_call_sub_bs_le_inverse_steps' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_binomialPrice_call_sub_bs_le_inverse_steps

/-- info: 'MathFinLib.Contracts.Binomial.tendsto_crr_price_europeanCall' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.tendsto_crr_price_europeanCall

/-- info: 'MathFinLib.trinomialProb_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialProb_unique

/-- info: 'MathFinLib.willowBeta_eq_sqrt_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowBeta_eq_sqrt_div

/-- info: 'MathFinLib.CubicSpline.exists_unique_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CubicSpline.exists_unique_moments

/-- info: 'MathFinLib.convexOn_piecewiseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_piecewiseLinear

/-! ## Itô's formula on the general theory -/

/-- info: 'MathFinLib.HasItoDifferential.comp_time₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.comp_time₂

/-- info: 'MathFinLib.tendsto_Lp_clampM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_Lp_clampM

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_scalar

/-- info: 'MathFinLib.FilteredIto.ito_formula_brownian_localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_brownian_localItoMod

/-- info: 'MathFinLib.FilteredIto.memLp_trimMeasureT_of_abs_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.memLp_trimMeasureT_of_abs_le_exp

/-- info: 'MathFinLib.HasItoDifferential.comp_time_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.comp_time_of_isOpen

/-- info: 'MathFinLib.HasItoDifferential.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.mul

/-- info: 'MathFinLib.HasItoDifferential.integral_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.integral_comp_eq

/-- info: 'MathFinLib.FilteredIto.tendstoInMeasure_pathLeftSum_localItoMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.tendstoInMeasure_pathLeftSum_localItoMod

/-- info: 'MathFinLib.IsFilteredPreBrownian.isLocalMartingale_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsFilteredPreBrownian.isLocalMartingale_ito

/-- info: 'MathFinLib.isLocalizingSequence_exitTime_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocalizingSequence_exitTime_of_measurable

/-! ## Weighted quadratic variation -/

/-- info: 'MathFinLib.tendsto_weighted_qv_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_weighted_qv_process

/-! ## Carr–Madan static replication / spanning formula -/

/-- info: 'MathFinLib.carrMadan_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.carrMadan_spanning

/-- info: 'MathFinLib.carrMadan_log_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.carrMadan_log_spanning

/-! ## Strike-strip tail bounds -/

/-- info: 'MathFinLib.IsNormalizedCallPrice.stripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.stripTail_le

/-- info: 'MathFinLib.Market.IsPricingMeasure.expectedLogStripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.expectedLogStripTail_le

/-- info: 'MathFinLib.IsNormalizedCallPrice.putRatio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.putRatio_tendsto

/-- info: 'MathFinLib.IsNormalizedCallPrice.putRatioSq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.putRatioSq_tendsto

/-- info: 'MathFinLib.IsNormalizedCallPrice.smallStrikeIntegral_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsNormalizedCallPrice.smallStrikeIntegral_diverge

/-! ## Gamma swap replication and fair strike -/

/-- info: 'MathFinLib.gammaSwapPayoff_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gammaSwapPayoff_eq_strip

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_eq_gammaSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_eq_gammaSwap

/-- info: 'MathFinLib.Market.IsPricingMeasure.gammaSwapFairStrike_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.gammaSwapFairStrike_eq_integral

/-! ## Binomial martingale representation (market completeness) -/

/-- info: 'MathFinLib.binomial_martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_martingale_representation

/-! ## Path-1 upgrades (2026-06-04): reduced cores earned to full derivations -/

/-- info: 'MathFinLib.dotProduct_mulVec_covariance_eq_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covariance_eq_variance

/-- info: 'MathFinLib.gaussianCVaR_isLeast_ruObjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianCVaR_isLeast_ruObjective

/-- info: 'MathFinLib.survival_probability_eq_Phi_distanceToDefault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survival_probability_eq_Phi_distanceToDefault

/-- info: 'MathFinLib.newtonStep_quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.newtonStep_quadratic_error

/-- info: 'MathFinLib.newtonSeq_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.newtonSeq_tendsto_root

/-- info: 'MathFinLib.snellAux_le_of_supermartingale_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellAux_le_of_supermartingale_of_ge

/-- info: 'MathFinLib.snellAux_eq_discounted_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellAux_eq_discounted_bermudanPrice

/-- info: 'MathFinLib.discounted_bermudanPrice_supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_bermudanPrice_supermartingale

/-- info: 'MathFinLib.discounted_intrinsic_le_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_intrinsic_le_bermudanPrice

-- Poisson-process theory + Itô-process QV (2026-06-05 full-push round)

/-- info: 'MathFinLib.PoissonThinning.markedPoissonMeasure_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonThinning.markedPoissonMeasure_eq_prod

/-- info: 'MathFinLib.PoissonThinning.thinned_streams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonThinning.thinned_streams

/-- info: 'MathFinLib.PoissonCounting.map_count_eq_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonCounting.map_count_eq_poissonMeasure

/-- info: 'MathFinLib.ItoProcessQV.tendsto_qv_ito_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoProcessQV.tendsto_qv_ito_process

-- Finance layer over the Poisson/QV track (2026-06-06): variance-swap drift
-- immunity, first-to-default additivity, Poisson pgf, Merton jump-diffusion

/-- info: 'MathFinLib.tendsto_realizedVariance_gbm_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_realizedVariance_gbm_L2

/-- info: 'MathFinLib.firstToDefault_spread_eq_sum_hazards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.firstToDefault_spread_eq_sum_hazards

/-- info: 'MathFinLib.PoissonPgf.integral_pow_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonPgf.integral_pow_poissonMeasure

/-- info: 'MathFinLib.mertonCallTerm_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallTerm_eq_integral

/-- info: 'MathFinLib.integral_mertonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_mertonSpot

/-- info: 'MathFinLib.merton_put_call_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.merton_put_call_parity

-- Merton dominance + classic display; Markov path law (2026-06-06): jump
-- risk is never free (spot convexity + compensation identity), the
-- Λ′ = Λ(1+k) textbook display (rate-shift identity), and Saporito 1.1.2
-- derived from the pin's Ionescu–Tulcea trajectory kernels

/-- info: 'MathFinLib.convexOn_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_bsCallFormula_S

/-- info: 'MathFinLib.bsCallFormula_le_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_le_mertonCallFormula

/-- info: 'MathFinLib.mertonCallFormula_eq_classic_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_eq_classic_tsum

-- Merton's model derived (2026-10-07): the jump-diffusion terminal price
-- (Gaussian diffusion, Poisson jump count, i.i.d. lognormal jumps) prices to
-- the Poisson mixture that MertonJumpDiffusion defined, through the freezing
-- lemma; and the compound-Poisson MGF with a random claim count

/-- info: 'MathFinLib.integral_comp_prodMk_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_comp_prodMk_of_indepFun

/-- info: 'MathFinLib.JumpDiffusionHyp.put_eq_mertonPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.put_eq_mertonPutFormula

/-- info: 'MathFinLib.JumpDiffusionHyp.discounted_terminal_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.discounted_terminal_merton

/-- info: 'MathFinLib.compoundPoisson_mgf_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundPoisson_mgf_of_indepFun

-- The Merton Greeks (2026-10-07, issue #129): the Poisson series of
-- Black–Scholes prices differentiated term by term (delta, gamma for the price
-- through deriv, vega), the compensation identity bounding the delta below
-- one, and the shape of the price the signs imply

/-- info: 'MathFinLib.hasDerivAt_mertonCallFormula_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mertonCallFormula_spot

/-- info: 'MathFinLib.mertonDelta_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonDelta_lt_one

/-- info: 'MathFinLib.hasDerivAt_deriv_mertonCallFormula_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_mertonCallFormula_spot

/-- info: 'MathFinLib.hasDerivAt_mertonCallFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_mertonCallFormula_sigma

/-- info: 'MathFinLib.mertonCallFormula_strictConvexOn_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_strictConvexOn_spot

-- Jump-diffusions with an arbitrary jump law (2026-10-07): the mixing formula
-- (the call is the Black–Scholes price averaged over an independent jump
-- part), the compound-Poisson compensator as the unique drift correction,
-- Merton's general formula, and jump risk is never free (Jensen through a
-- supporting line); integrating out a countable variable and re-associating
-- mutual independence as one lemma each

/-- info: 'MathFinLib.integral_comp_of_hasLaw_of_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_comp_of_hasLaw_of_countable

/-- info: 'MathFinLib.jumpDiffusion_call_eq_integral_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_call_eq_integral_bsCallFormula

/-- info: 'MathFinLib.JumpDiffusionHyp.discounted_terminal_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.discounted_terminal_eq_iff

/-- info: 'MathFinLib.JumpDiffusionHyp.call_poisson_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_poisson_mixture

/-- info: 'MathFinLib.bsCallFormula_le_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_le_jumpDiffusion_call

/-- info: 'MathFinLib.indepFun_prodMk_of_indepFun_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indepFun_prodMk_of_indepFun_prodMk

/-- info: 'MathFinLib.le_integral_of_affine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.le_integral_of_affine_le

-- Jumps lift the implied volatility (2026-10-08): strict Jensen through a
-- supporting line and strict spot convexity make jump risk strictly priced;
-- the call tends to the spot as σ → ∞, so the jump-diffusion call has a
-- unique Black–Scholes implied volatility, above σ, for any non-degenerate
-- compensated jump law

/-- info: 'MathFinLib.lt_integral_of_affine_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lt_integral_of_affine_lt

/-- info: 'MathFinLib.strictConvexOn_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_bsCallFormula_S

/-- info: 'MathFinLib.tendsto_bsCallFormula_sigma_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallFormula_sigma_atTop

/-- info: 'MathFinLib.exists_impliedVol_gt_of_bsCallFormula_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_impliedVol_gt_of_bsCallFormula_lt

/-! ## 2026-11-26: implied volatility for every arbitrage-free price (issue #317) -/

/-- info: 'MathFinLib.tendsto_bsCallFormula_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallFormula_sigma_zero

/-- info: 'MathFinLib.exists_impliedVol_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_impliedVol_of_lt

/-- info: 'MathFinLib.impliedVol_safeguardedNewton_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_safeguardedNewton_converges

/-- info: 'MathFinLib.bsCallFormula_safeguarded_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_safeguarded_tendsto_root

/-- info: 'MathFinLib.impliedVol_defining_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_defining_eq

/-- info: 'MathFinLib.bisect_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bisect_tendsto_root

/-- info: 'MathFinLib.bsCallFormula_bisect_threshold_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_bisect_threshold_root

/-- info: 'MathFinLib.impliedVol_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_eq_zero_iff

/-- info: 'MathFinLib.bsCallFormula_lt_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_lt_S

/-- info: 'MathFinLib.bsCallFormula_gt_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_gt_intrinsic

/-- info: 'MathFinLib.impliedVol_eq_zero_iff_not_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_eq_zero_iff_not_mem_Ioo

/-- info: 'MathFinLib.impliedVol_eq_of_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_eq_of_existsUnique

/-- info: 'MathFinLib.tendsto_marketCallPrice_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_marketCallPrice_sigma_zero

/-- info: 'MathFinLib.impliedVol_eq_model_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_eq_model_vol

/-- info: 'MathFinLib.marketCallPrice_bisect_threshold_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marketCallPrice_bisect_threshold_root

/-- info: 'MathFinLib.bsCallFormula_lt_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallFormula_lt_jumpDiffusion_call

/-- info: 'MathFinLib.jumpDiffusion_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_impliedVol_gt

/-- info: 'MathFinLib.JumpDiffusionHyp.impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.impliedVol_gt

-- The jump-diffusion model exists for every expected jump count and jump law, its call
-- depends only on them, and the discounted price process is a martingale exactly
-- at the compensated drift (2026-10-08)

/-- info: 'MathFinLib.jumpDiffusionHyp_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionHyp_canonical

/-- info: 'MathFinLib.JumpDiffusionHyp.call_eq_integral_infinitePi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_eq_integral_infinitePi

/-- info: 'MathFinLib.martingale_exp_sub_of_indep_increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_exp_sub_of_indep_increments

/-- info: 'MathFinLib.integral_exp_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.JumpDiffusionProcess.martingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.martingale_iff

-- Prices at every date (2026-10-08): given 𝓕_t a payoff at T is the payoff averaged
-- over the increment with X_t frozen (the conditional freezing lemma, also behind the
-- American put's Brownian transitions); the put and the call are their price
-- functions at S_t and T − t; at the compensated drift the call price function is
-- Merton's formula, with implied volatility above σ at every date before maturity

/-- info: 'MathFinLib.condExp_exp_eq_of_indep_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_exp_eq_of_indep_increment

/-- info: 'MathFinLib.condExp_comp_prodMk_of_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_comp_prodMk_of_indep

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_comp_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_comp_prodMk

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_comp

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_put

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call

/-- info: 'MathFinLib.jumpDiffusionCallPrice_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionCallPrice_eq_merton

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call_eq_merton

/-- info: 'MathFinLib.jumpDiffusionCallPrice_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionCallPrice_impliedVol_gt

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call_impliedVol_gt

-- Gaussian smoothing of the Black–Scholes price; Merton's 1976 series from the
-- general jump-diffusion, and at every date before maturity of the price process (2026-10-08)

/-- info: 'MathFinLib.integral_bsCallFormula_mul_exp_gaussianReal_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_bsCallFormula_mul_exp_gaussianReal_of_sq

/-- info: 'MathFinLib.JumpDiffusionHyp.call_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_eq_mertonCallFormula

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_call_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_call_eq_mertonCallFormula

/-- info: 'MathFinLib.JumpDiffusionProcess.condExp_put_eq_mertonPutFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.condExp_put_eq_mertonPutFormula

-- Coherence bridges (2026-10-08): Brownian motion with drift is a jump-diffusion
-- without jumps (witnessed on the constructed Brownian motion), so the process
-- results contain Black–Scholes at every date before maturity; Merton's model exists

/-- info: 'MathFinLib.jumpDiffusionProcess_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionProcess_brownian

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.condExp_call_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.condExp_call_eq_bsCallFormula

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.condExp_put_eq_bsPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.condExp_put_eq_bsPut

/-- info: 'MathFinLib.markovPathMeasure_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.markovPathMeasure_cylinder

/-- info: 'MathFinLib.markovPathMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.markovPathMeasure

/-- info: 'MathFinLib.infinitePi_eq_markovPathMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.infinitePi_eq_markovPathMeasure

-- The Laplace exponent (2026-10-08): the log-return's moment-generating function is the
-- Gaussian one times the compound-Poisson one (the actuarial MGF at every order), κ(θ)τ is
-- its cgf; scaling a jump-diffusion scales its characteristics; e^{θX_t − κ(θ)t} is the
-- discounted-price martingale of θX at the rate κ(θ); power claims at each date

/-- info: 'MathFinLib.JumpDiffusionHyp.mgf_logReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.mgf_logReturn

/-- info: 'MathFinLib.cgf_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cgf_id_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.jumpDiffusionMeasure_map_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionMeasure_map_jumps

/-- info: 'MathFinLib.JumpDiffusionProcess.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.const_mul

/-- info: 'MathFinLib.JumpDiffusionProcess.martingale_iff_exponent_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.martingale_iff_exponent_one

-- The Esscher transform of a jump-diffusion (2026-10-08): the tilted log-return law is the
-- log-return law of the tilted characteristics; at the Esscher condition the call is Merton's
-- formula for the tilted jumps (Merton's 1976 series for lognormal jumps), and without jumps
-- the Black–Scholes price at an explicit Esscher parameter

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_tilted

/-- info: 'MathFinLib.existsUnique_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_esscher

/-- info: 'MathFinLib.integral_call_tilted_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_tilted_eq_merton

/-- info: 'MathFinLib.integral_call_tilted_eq_mertonCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_tilted_eq_mertonCallFormula

/-- info: 'MathFinLib.integral_call_tilted_zero_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_call_tilted_zero_eq_bsCallFormula

-- Incompleteness at one date (2026-10-08): call spreads tend to the digital, so call prices at
-- every strike determine the law; the law at one date determines the drift, σ² and the Lévy
-- measure off 0 (for jump laws whose moment-generating function is finite near 0); a change of
-- drift is static Girsanov on the Gaussian factor; so with σ ≠ 0, nontrivial jumps and a physical
-- drift off the compensated one, the Esscher law and the Merton measure's law, both equivalent to
-- the physical law and compensated, price some call differently

/-- info: 'MathFinLib.tendsto_call_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_call_spread

/-- info: 'MathFinLib.measure_eq_of_integral_call_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_integral_call_eq

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_eq_iff

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_absolutelyContinuous

/-- info: 'MathFinLib.exists_call_esscher_ne_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_call_esscher_ne_merton

-- Digital options and Breeden–Litzenberger with jumps (2026-10-08): where a law has no atom at
-- the strike, the strike derivative of the call price is minus the digital; with σ ≠ 0 and τ > 0
-- the jump-diffusion log-return law is a Gaussian mixture with a continuous density, so the second
-- strike derivative of the call is the discounted density of the price; without jumps that density
-- is lognormalTerminalPDF, read off the uniqueness of derivatives

/-- info: 'MathFinLib.hasDerivAt_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_integral_call

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_eq_withDensity

/-- info: 'MathFinLib.breedenLitzenberger_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.breedenLitzenberger_jumpDiffusion

/-- info: 'MathFinLib.jumpDiffusionDensity_div_eq_lognormalTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDensity_div_eq_lognormalTerminalPDF

-- Merton's digital and density (2026-10-08): Merton's call series differentiated term by term in
-- the strike gives the Poisson mixtures of Black–Scholes digitals and of lognormal densities; with
-- Gaussian log-jumps they are the digital price (at the compensated drift) and the density of the
-- price (at every drift), read off the uniqueness of derivatives

/-- info: 'MathFinLib.hasDerivAt_deriv_mertonCallFormula_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_mertonCallFormula_strike

/-- info: 'MathFinLib.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalFormula

/-- info: 'MathFinLib.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF

-- Kinks (2026-10-08): the call price is differentiable in the strike exactly where the law has no
-- atom (the spread below the strike tends to the digital at or above it); without a Gaussian part
-- the jump-diffusion law has an atom at bτ, so the call price has a kink at the strike Se^{bτ}

/-- info: 'MathFinLib.differentiableAt_integral_call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.differentiableAt_integral_call_iff

/-- info: 'MathFinLib.not_differentiableAt_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_differentiableAt_jumpDiffusionCallPrice_strike

-- The law of the price (2026-10-08): a law f(y) dy maps under y ↦ Seʸ to f(log(K/S))/K dK on
-- (0, ∞); so lognormalTerminalPDF and mertonTerminalPDF are densities of the price as measures and
-- integrate to one

/-- info: 'MathFinLib.map_mul_exp_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_mul_exp_withDensity

/-- info: 'MathFinLib.lintegral_lognormalTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_lognormalTerminalPDF_eq_one

/-- info: 'MathFinLib.lintegral_mertonTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_mertonTerminalPDF_eq_one

-- Convexity in the strike (2026-10-08): the call price is convex under any law with a finite mean,
-- and strictly convex where the law charges every interval; with σ ≠ 0 and τ > 0 the jump-diffusion
-- density is positive, so with S > 0 and a finite forward the call price is strictly convex on
-- (0, ∞) for any jump law, and so are the Black–Scholes price and Merton's series. The
-- Black–Scholes convexity is the standard normal case, and gives back the sign of the lognormal
-- density through Breeden–Litzenberger

/-- info: 'MathFinLib.convexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_integral_call

/-- info: 'MathFinLib.convexOn_bsCallFormula_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOn_bsCallFormula_K

/-- info: 'MathFinLib.lognormalTerminalPDF_nonneg_via_strike_convexity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lognormalTerminalPDF_nonneg_via_strike_convexity

/-- info: 'MathFinLib.strictConvexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_integral_call

/-- info: 'MathFinLib.jumpDiffusionDensity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionDensity_pos

/-- info: 'MathFinLib.strictConvexOn_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_jumpDiffusionCallPrice_strike

/-- info: 'MathFinLib.strictConvexOn_bsCallFormula_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConvexOn_bsCallFormula_K

/-- info: 'MathFinLib.mertonCallFormula_strictConvexOn_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_strictConvexOn_strike

-- Variance swaps with jumps (2026-10-08): under any law of Y with E|Y| < ∞, and S > 0, the log
-- contract's expected payoff is rτ − E[Y] when the forward is the mean; the first two cumulants per unit time of the jump-diffusion log-return,
-- κ'(0) = b + ΛE[J] and κ''(0) = σ² + ΛE[J²], give its mean, variance and second moment; at the
-- compensated drift the log contract is σ² + 2ΛE[eᴶ − 1 − J], which differs from the variance per
-- unit time by the jump bias 2ΛE[eᴶ − 1 − J − J²/2], ≤ 0 for jumps ≤ 0 and < 0 if moreover Λ > 0
-- and the jumps are negative with positive probability; along equipartitions the expected sum of
-- any function of increments whose laws depend only on their length is n + 1 times its mean over
-- one step, so the expected realized variance of the process tends to the variance. On the process
-- under a measure that makes the discounted price a martingale, X_T has the log-return law, the log
-- contract on Se^{X_T} is σ² + 2ΛE[eᴶ − 1 − J], and at every sampling frequency it differs from the
-- expected realized variance per unit time by the jump bias less (b + ΛE[J])²T/(n + 1), so for
-- downward jumps it is at most the discretely sampled swap at every n, strictly if moreover Λ > 0
-- and ν{J < 0} ≠ 0; Black–Scholes (Λ = 0, Brownian motion) is a corollary on the process, and
-- Merton's Gaussian jumps a corollary at the level of the law (log contract against Var[Y]/τ)

/-- info: 'MathFinLib.integral_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_logContract

/-- info: 'MathFinLib.integral_logContract_of_integral_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_logContract_of_integral_exp

/-- info: 'MathFinLib.deriv_jumpDiffusionExponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.deriv_jumpDiffusionExponent_zero

/-- info: 'MathFinLib.iteratedDeriv_two_jumpDiffusionExponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.iteratedDeriv_two_jumpDiffusionExponent_zero

/-- info: 'MathFinLib.integral_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_id_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.variance_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_id_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.integral_sq_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sq_jumpDiffusionIncrementLaw

/-- info: 'MathFinLib.jumpDiffusion_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract

/-- info: 'MathFinLib.jumpDiffusion_logContract_sub_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract_sub_variance

/-- info: 'MathFinLib.exp_lt_quadratic_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exp_lt_quadratic_of_neg

/-- info: 'MathFinLib.exp_le_quadratic_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exp_le_quadratic_of_nonpos

/-- info: 'MathFinLib.integral_jumpBias_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_jumpBias_nonpos

/-- info: 'MathFinLib.integral_jumpBias_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_jumpBias_neg

/-- info: 'MathFinLib.jumpDiffusion_logContract_le_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract_le_variance

/-- info: 'MathFinLib.jumpDiffusion_logContract_lt_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusion_logContract_lt_variance

/-- info: 'MathFinLib.integral_sum_comp_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sum_comp_increment_equipartition

/-- info: 'MathFinLib.JumpDiffusionProcess.integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.integral_sum_sq_increment_equipartition

/-- info: 'MathFinLib.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition

/-- info: 'MathFinLib.JumpDiffusionProcess.hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.hasLaw

/-- info: 'MathFinLib.JumpDiffusionProcess.integral_logContract_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.integral_logContract_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale

/-- info: 'MathFinLib.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.logContract_realizedVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.logContract_realizedVariance

/-- info: 'MathFinLib.mertonJump_logContract_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonJump_logContract_variance

-- Blueprint-spine closure (2026-06-06): every spine node is axiom-pinned.
-- Gap found by tests/test_values.py::test_blueprint_spine_is_audited on its
-- first run — seven tagged headliners (including bs_identity, the magic
-- identity itself) had no guard.

/-- info: 'MathFinLib.WienerIntegralL2.wiener_assembly_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.wiener_assembly_isometry

/-- info: 'MathFinLib.FilteredIto.itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralCLM

/-- info: 'MathFinLib.discrete_ito_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discrete_ito_formula

/-- info: 'MathFinLib.hasLaw_esscher_tilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_esscher_tilt

/-- info: 'MathFinLib.BSCallHyp.of_isPreBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BSCallHyp.of_isPreBrownian

/-- info: 'MathFinLib.bs_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_identity

/-- info: 'MathFinLib.margrabe_exchange_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_exchange_price

/-- info: 'MathFinLib.margrabe_exchange_price_numeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.margrabe_exchange_price_numeraire

-- Values round 6 (2026-06-09): Andre's reflection-principle counting
-- bijection (Models/Binomial/PathReflection.lean), wired to the corpus as
-- `mf-reflection-principle-counting`.

/-- info: 'MathFinLib.reflectionPrincipleEquivBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.reflectionPrincipleEquivBelow

-- Summit B / B1a (2026-06-10): the elementary Itô integral, viewed as a process
-- `t ↦ (V●B)_t`, is an adapted L² martingale
-- (Probability/Brownian/Ito/Filtered/SimpleProcessMartingale.lean). Infrastructure for the
-- gated Girsanov/Lévy/martingale-representation/SDE cluster; no corpus entry
-- yet (the `full` entry lands with B1b, the general integrand).

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_adaptedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_adaptedAt

/-- info: 'MathFinLib.FilteredIto.condExp_adapted_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.condExp_adapted_mul_increment

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_isMartingale

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_isometry_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_isometry_time

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcessLp_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcessLp_l2_continuous

-- Summit B / B3 (2026-06-13): the elementary Itô integral as a continuous LOCAL
-- MARTINGALE — pathwise continuity (given continuous Brownian paths) + Degenne's
-- `Martingale.IsLocalMartingale` (`Probability/Brownian/Ito/Filtered/SimpleProcessLocalMartingale.lean`).
-- The localization entry point; consumes the upstream local-martingale class.

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_pathContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_pathContinuous

/-- info: 'MathFinLib.FilteredIto.itoSimpleProcess_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoSimpleProcess_isLocalMartingale

/-- info: 'MathFinLib.FilteredIto.itoProcess_martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcess_martingale

-- Summit B / B1b (2026-06-12): the GENERAL-integrand Itô integral
-- `(φ●B)_t = ∫₀ᵗ φ dB` for `φ ∈ L2Predictable[0,T]`, built by extending B1a's
-- t-process along the dense `simpleAssemblyT` (`Probability/Brownian/Ito/Filtered/ItoIntegralProcess.lean`).
-- The key identity `(φ●B)_t = E[∫₀ᵀ φ dB | 𝓕_t]` gives the L² martingale property,
-- a.e.-adaptedness, the contraction and terminal Itô isometry, and L²-continuity.

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_eq_condExpL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_eq_condExpL2

/-- info: 'MathFinLib.FilteredIto.itoIntegralProcessGen_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralProcessGen_isMartingale

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_aeStronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_aeStronglyMeasurable

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_norm_le

/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_norm_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_norm_terminal

/-- info: 'MathFinLib.FilteredIto.itoIntegralProcessGen_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralProcessGen_l2_continuous

-- The Itô isometry at each `t`, `E[(φ●B)_t²] = ∫_{(0,t]×Ω} φ²`
-- (`Probability/Brownian/Ito/Filtered/ProcessIsometry.lean`), proved by density-transferring the
-- band-restricted simple-process isometry against the band-truncation CLM.
/-- info: 'MathFinLib.FilteredIto.itoProcessCLM_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcessCLM_norm_sq

-- Covariation of Itô integrals (2026-06-23): the BILINEAR Itô isometry. The Itô
-- integral, bundled as a `LinearIsometry` (`itoIsometry`), preserves the
-- L²-inner product (`LinearIsometry.inner_map_map`, polarization of the norm
-- isometry), giving `𝔼[(∫φ dB)(∫ψ dB)] = ⟪φ, ψ⟫` and, on the diagonal, the Itô
-- isometry itself (`Probability/Brownian/Ito/ItoIntegralCovariation.lean`). The bilinear
-- completion of B1 and the covariance backbone for covariance-swap pricing.

/-- info: 'MathFinLib.ItoIntegralCovariation.itoIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralCovariation.itoIsometry

/-- info: 'MathFinLib.ItoIntegralCovariation.inner_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralCovariation.inner_itoIntegralCLM

/-- info: 'MathFinLib.ItoIntegralCovariation.covariation_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralCovariation.covariation_itoIntegralCLM

/-- info: 'MathFinLib.ItoIntegralCovariation.variance_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralCovariation.variance_itoIntegralCLM

-- Continuous modification of the general-integrand Itô process (2026-06-26): the
-- first PATHWISE-regularity result for the general integrand and the tower→pricing
-- gate. Simple approximants `Vₙ ● B` (B3-continuous) are a.s.-uniformly Cauchy on
-- `[0,T]` (Doob's continuous-time maximal inequality + Borel–Cantelli on a fast
-- subsequence), so their uniform limit `itoContinuousMod` is pathwise continuous,
-- equals the L² process `itoProcessCLM T t φ` a.e. at every `t ≤ T` (a modification,
-- via `tendstoInMeasure_ae_unique`), and is bundled by `exists_continuous_modification_itoProcess`
-- (`Probability/Brownian/Ito/Filtered/ContinuousModification.lean`). Non-redundant: Degenne's
-- general càdlàg modification is `sorry`-backed, and this L²+Doob route yields a
-- genuinely continuous (not merely càdlàg) version.

/-- info: 'MathFinLib.FilteredIto.itoContinuousMod_modification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoContinuousMod_modification

/-- info: 'MathFinLib.FilteredIto.itoContinuousMod_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoContinuousMod_continuousOn

/-- info: 'MathFinLib.FilteredIto.exists_continuous_modification_itoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_continuous_modification_itoProcess

-- The Itô integral on the half-line (`Probability/Brownian/Ito/Filtered/ItoHalfLine.lean`): up to
-- `T` it only reads the integrand on `(0, T]` (`itoProcessL2Inf_eq_itoProcessCLM`), so the
-- continuous versions on the intervals `[0, n]` glue to one continuous version, a martingale of the
-- filtration completed by the null sets.
/-- info: 'MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessL2Inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessL2Inf

/-- info: 'MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessCLM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_continuous_martingale_itoProcessCLM

-- Conditioning on the completed σ-algebra agrees almost everywhere with conditioning on `ℱ t`.
/-- info: 'MathFinLib.ItoLocalMartingale.condExp_sup_nulls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoLocalMartingale.condExp_sup_nulls

/-! ## Finite-Ω Fundamental Theorem of Asset Pricing (Harrison–Pliska, 2026-06-25) -/

-- The separating-dual kernel (`Pricing/Duality/ConvexSeparation.lean`): a finite-dim
-- subspace disjoint from the standard simplex admits a strictly-positive
-- annihilating dual (finite-dimensional geometric Hahn–Banach). The geometric
-- core shared by the single- and multi-period FTAP backward directions.
/-- info: 'MathFinLib.exists_pos_dual_of_disjoint_stdSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_dual_of_disjoint_stdSimplex

-- The cone-separation root (`Pricing/Duality/ConvexDuality.lean`): a closed convex
-- CONE disjoint from the standard simplex admits a strictly-positive functional
-- that is `≤ 0` on the cone (finite-dimensional geometric Hahn–Banach). Generalizes
-- the separating-dual kernel from a subspace (two-sided `= 0`) to a cone (one-sided
-- `≤ 0`); the geometric heart shared by the FTAP gains cone, the coherent-risk
-- acceptance cone, and the superhedging super-replication cone.
/-- info: 'MathFinLib.exists_pos_separating_of_cone_disjoint_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_separating_of_cone_disjoint_simplex

/-- info: 'MathFinLib.exists_separating_of_not_mem_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_separating_of_not_mem_cone

/-- info: 'ConvexOn.ae_exists_hasFDerivAt_subgradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConvexOn.ae_exists_hasFDerivAt_subgradient

/-- info: 'MathFinLib.exists_mem_closedSuperjet_of_isLocalMaxOn_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_closedSuperjet_of_isLocalMaxOn_sum

/-- info: 'MathFinLib.exists_mem_closedSuperjet_closedSubjet_of_isLocalMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_closedSuperjet_closedSubjet_of_isLocalMaxOn

/-- info: 'MathFinLib.IsViscositySubsolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsViscositySubsolution

/-- info: 'MathFinLib.IsViscositySolution.of_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsViscositySolution.of_tendstoLocallyUniformlyOn

/-- info: 'MathFinLib.IsViscositySubsolution.le_of_discounted_hjb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsViscositySubsolution.le_of_discounted_hjb

/-- info: 'MathFinLib.IsViscositySolution.eq_of_hjbOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsViscositySolution.eq_of_hjbOperator

/-- info: 'MathFinLib.diffusionOperator_eq_zakaiGenerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.diffusionOperator_eq_zakaiGenerator

/-- info: 'MathFinLib.coherentRisk_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coherentRisk_isLUB

/-- info: 'MathFinLib.IsCoherentRiskMeasure.hasGradientAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentRiskMeasure.hasGradientAt_iff

/-- info: 'MathFinLib.IsCoherentRiskMeasure.ae_exists_contribution_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentRiskMeasure.ae_exists_contribution_eq

/-- info: 'MathFinLib.IsCoherentRiskMeasure.ae_exists_worstScenarios_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentRiskMeasure.ae_exists_worstScenarios_eq

/-- info: 'MathFinLib.delbaen_representation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.delbaen_representation

/-- info: 'MathFinLib.fatou_iff_exists_probability_representation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fatou_iff_exists_probability_representation

/-- info: 'MathFinLib.fatou_iff_weakStarClosure_riskAcceptance_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fatou_iff_weakStarClosure_riskAcceptance_eq

/-- info: 'MathFinLib.delbaen_density_representation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.delbaen_density_representation

/-- info: 'MathFinLib.isClosed_riskRepresentingDensities_weak' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isClosed_riskRepresentingDensities_weak

/-- info: 'MathFinLib.riskRepresentingDensities' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.riskRepresentingDensities

/-- info: 'MathFinLib.riskRepresentingDensities_expectedShortfall' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.riskRepresentingDensities_expectedShortfall

/-- info: 'MathFinLib.hedgedRisk_isLUB' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgedRisk_isLUB

/-- info: 'MathFinLib.isGreatest_hedgedRisk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_hedgedRisk

/-- info: 'MathFinLib.representingSet_hedgedRisk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.representingSet_hedgedRisk

/-- info: 'MathFinLib.isCoherentRiskMeasure_hedgedRisk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_hedgedRisk

/-- info: 'MathFinLib.nonempty_representingSet_inter_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.nonempty_representingSet_inter_iff

/-- info: 'MathFinLib.exists_gain_lt_of_not_nonempty' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_gain_lt_of_not_nonempty

/-- info: 'MathFinLib.isGreatest_hedgedRisk_expectedShortfall' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_hedgedRisk_expectedShortfall

/-- info: 'MathFinLib.superhedgingPrice_eq_hedgedRisk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.superhedgingPrice_eq_hedgedRisk

/-- info: 'MathFinLib.Market.exists_coherentRisk_eq_superPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_coherentRisk_eq_superPrice

/-- info: 'MathFinLib.lundberg_inequality_of_entropicRisk_nonpos' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lundberg_inequality_of_entropicRisk_nonpos

/-- info: 'MathFinLib.mgf_neg_eq_one_iff_entropicRisk_neg_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mgf_neg_eq_one_iff_entropicRisk_neg_eq_zero

/-- info: 'MathFinLib.cramerLundberg_embedded_ruin_le_of_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cramerLundberg_embedded_ruin_le_of_le

/-- info: 'MathFinLib.IsLawInvariant.eq_of_map_eq_affine' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLawInvariant.eq_of_map_eq_affine

/-- info: 'MathFinLib.IsLawInvariant.eq_of_hasGaussianLaw' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLawInvariant.eq_of_hasGaussianLaw

/-- info: 'MathFinLib.le_of_kkt_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.le_of_kkt_of_meanStdDev

/-- info: 'MathFinLib.IsLawInvariant.isMinOn_hedged_beta' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLawInvariant.isMinOn_hedged_beta

/-- info: 'MathFinLib.wealthsFromGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.wealthsFromGains

/-- info: 'MathFinLib.FilteredIto.itoIntegralL2' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoIntegralL2

/-- info: 'MathFinLib.IsLawInvariant.portfolio_gaussian' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLawInvariant.portfolio_gaussian

/-- info: 'MathFinLib.portfolio_le_iff_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.portfolio_le_iff_of_meanStdDev

/-- info: 'MathFinLib.isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_iff_isMinOn_dotProduct_mulVec_of_meanStdDev

/-- info: 'MathFinLib.isMinOn_iff_lagrangian_FOC_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_iff_lagrangian_FOC_of_meanStdDev

/-- info: 'MathFinLib.eq_neg_pricedReturn_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_neg_pricedReturn_of_meanStdDev

/-- info: 'MathFinLib.isMinOn_equal_weight_equicorrelated_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_equal_weight_equicorrelated_of_meanStdDev

/-- info: 'MathFinLib.isMinOn_hedged_beta_of_meanStdDev' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_hedged_beta_of_meanStdDev

/-- info: 'MathFinLib.valueAtRisk_quantile_add_quantile' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_quantile_add_quantile

/-- info: 'MathFinLib.map_comonotoneCopula_quantile' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_comonotoneCopula_quantile

/-- info: 'MathFinLib.isGreatest_expectedShortfall_add' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_expectedShortfall_add

/-- info: 'MathFinLib.isMaxOn_meanVariance_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_meanVariance_iff

/-- info: 'MathFinLib.exists_meanVariance_clearing_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_meanVariance_clearing_iff

/-- info: 'MathFinLib.meanVariance_equilibrium_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.meanVariance_equilibrium_iff

/-- info: 'MathFinLib.marketPremium_of_market_clearing' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marketPremium_of_market_clearing

/-- info: 'MathFinLib.capm_of_market_clearing' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_of_market_clearing

/-- info: 'MathFinLib.Contracts.max_sub_sum_eq_sum_max_sub' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.max_sub_sum_eq_sum_max_sub

/-- info: 'MathFinLib.Contracts.existsUnique_sum_mul_exp_neg_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.existsUnique_sum_mul_exp_neg_eq

/-- info: 'MathFinLib.Contracts.value_payerSwaption_eq_sum_bondPut' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_eq_sum_bondPut

/-- info: 'MathFinLib.Contracts.value_caplet_eq_payerSwaption_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_eq_payerSwaption_one

/-- info: 'MathFinLib.Contracts.existsUnique_swaption_root_hullWhite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.existsUnique_swaption_root_hullWhite

/-- info: 'MathFinLib.Contracts.value_payerSwaption_hullWhite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_hullWhite

/-- info: 'MathFinLib.Contracts.value_payerSwaption_hullWhite_closedForm' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_hullWhite_closedForm

/-- info: 'MathFinLib.JumpDiffusion.price_europeanCall_merton' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.price_europeanCall_merton

/-- info: 'MathFinLib.JumpDiffusionHyp.integral_call_eq_price_market' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.integral_call_eq_price_market

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip_of_numeraire_exp' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip_of_numeraire_exp

/-- info: 'MathFinLib.Market.IsPricingMeasure.integrableOn_strip_of_integrable_log' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integrableOn_strip_of_integrable_log

/-- info: 'MathFinLib.JumpDiffusion.varianceSwap_strip' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.varianceSwap_strip

/-- info: 'MathFinLib.JumpDiffusion.varianceSwap_strip_sub_variance' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.varianceSwap_strip_sub_variance

/-- info: 'MathFinLib.JumpDiffusionProcess.tendsto_strip_sub_realizedVariance' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.tendsto_strip_sub_realizedVariance

/-- info: 'MathFinLib.trim_withDensity_ofReal_of_martingale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_withDensity_ofReal_of_martingale

/-- info: 'MathFinLib.martingale_mul_sub_min' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_mul_sub_min

/-- info: 'MathFinLib.Market.IsPricingMeasure.withNumeraire' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.withNumeraire

/-- info: 'MathFinLib.Market.price_pay_withNumeraire_of_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_pay_withNumeraire_of_le

/-- info: 'MathFinLib.Market.price_payFlows_withNumeraire' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_payFlows_withNumeraire

/-- info: 'MathFinLib.Market.IsPricingMeasure.forwardMeasure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.forwardMeasure

/-- info: 'MathFinLib.isFilteredPreBrownian_of_novikov' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isFilteredPreBrownian_of_novikov

/-- info: 'MathFinLib.isBrownianReal_of_novikov' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isBrownianReal_of_novikov

/-- info: 'MathFinLib.bracketProcess_ae_eq_of_sq_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bracketProcess_ae_eq_of_sq_eq_one

/-- info: 'MathFinLib.exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one

/-- info: 'MathFinLib.GyongyMimicry.gyongy_mimicry_of_flowUnique' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GyongyMimicry.gyongy_mimicry_of_flowUnique

/-- info: 'MathFinLib.HJM.hoLee_drift_condition' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.hoLee_drift_condition

/-- info: 'MathFinLib.Contracts.value_bondPut_hullWhite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_bondPut_hullWhite

/-- info: 'MathFinLib.Contracts.value_payerSwaption_black' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwaption_black

/-- info: 'MathFinLib.Contracts.discYield_convexOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.discYield_convexOn

/-- info: 'MathFinLib.Contracts.zcbPriceDisc_discYield' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.zcbPriceDisc_discYield

/-- info: 'MathFinLib.Contracts.HasBondPrice.discYield_forward_le_integral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasBondPrice.discYield_forward_le_integral

/-- info: 'MathFinLib.Contracts.HasBondPrice.discYield_forward_le_value' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasBondPrice.discYield_forward_le_value

/-- info: 'MathFinLib.Contracts.SwapModel.value_cashSettledPayerSwaption' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.value_cashSettledPayerSwaption

/-- info: 'MathFinLib.Contracts.SwapModel.value_cashSettledPayerSwaption_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.value_cashSettledPayerSwaption_le

/-- info: 'MathFinLib.Contracts.SwapModel.le_value_cashSettledPayerSwaption' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.le_value_cashSettledPayerSwaption

/-- info: 'MathFinLib.Contracts.value_cdsBuyer_eq_zero_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyer_eq_zero_iff

/-- info: 'MathFinLib.Market.price_pay_eq_price_staticHedge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_pay_eq_price_staticHedge

/-- info: 'MathFinLib.valueAtRisk_add_le_iff_of_hasGaussianLaw' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_le_iff_of_hasGaussianLaw

/-- info: 'MathFinLib.valueAtRisk_sum_le_of_dual' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_sum_le_of_dual

/-- info: 'MathFinLib.isGreatest_valueAtRisk_sum' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_valueAtRisk_sum

/-- info: 'MathFinLib.finite_riskDensity_expectations_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finite_riskDensity_expectations_eq

/-- info: 'MathFinLib.worstCase_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.worstCase_isLUB

/-- info: 'MathFinLib.emm_le_superReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.emm_le_superReplication

-- The Bayes change-of-measure engine (`Probability/Martingales/ChangeOfMeasure.lean`): `Z` and
-- `Z·D` both `P`-martingales ⇒ `D` is a `Q`-martingale on `[0,T]` for `Q = withDensity Z_T`.
-- The abstract kernel of Girsanov, no stochastic calculus — only conditional expectations.
-- Black–Scholes EMM via Girsanov (`Pricing/Girsanov.lean`): the discounted stock is a
-- martingale under the tilted measure `Q = withDensity(exp(−θX_T − ½θ²T))` — the risk-neutral
-- measure as an explicit change of measure, retiring the Wald shortcut. Consumes the engine.
/-- info: 'MathFinLib.bs_discounted_isQMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_discounted_isQMartingale

-- The same measure as an equivalent martingale measure of the continuous-market frame, at the
-- horizon `T` (`IsEMM`).
/-- info: 'MathFinLib.bs_discounted_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bs_discounted_isEMM

-- Multi-state single-period FTAP, now a biconditional (`FTAPMultiState.lean`):
-- the backward direction (no arbitrage ⟹ EMM) via the separating-dual kernel.
/-- info: 'MathFinLib.hasEMM_multi_iff_not_hasArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasEMM_multi_iff_not_hasArbitrage

-- Finite-Ω multi-period FTAP (`FTAPDiscrete.lean`): NoArbitrage ⟺ ∃ EMM, the
-- finite case of Dalang–Morton–Willinger. Backward via global separation of the
-- attainable-gains subspace from the simplex; forward via transform telescoping.
/-- info: 'MathFinLib.ftap_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ftap_discrete

-- Variance-optimal hedging (`VarianceOptimalHedge.lean`): in a finite-state market with an EMM
-- the hedge is the unique L²(Q) projection of the claim on the gains.
/-- info: 'MathFinLib.existsUnique_isVarianceOptimal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isVarianceOptimal

/-- info: 'MathFinLib.attainableClaim_characterization' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.attainableClaim_characterization

/-- info: 'MathFinLib.isAttainableClaim_iff_exists_predictablyReplicates' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isAttainableClaim_iff_exists_predictablyReplicates

/-- info: 'MathFinLib.exists_measurable_sum_mul_of_condExp_annihilators' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_measurable_sum_mul_of_condExp_annihilators

/-- info: 'MathFinLib.IsEMM.integral_le_of_predictable_superhedge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.integral_le_of_predictable_superhedge

/-- info: 'MathFinLib.exists_isEMM_integrable_claim' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEMM_integrable_claim

/-- info: 'MathFinLib.predictablyReplicates_iff_forall_isEMM_integral_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablyReplicates_iff_forall_isEMM_integral_eq

/-- info: 'MathFinLib.IsEMM.exists_price_split_of_not_predictablyReplicates' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.exists_price_split_of_not_predictablyReplicates

/-- info: 'MathFinLib.isOpen_emmPriceRange_of_not_predictablyReplicates' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isOpen_emmPriceRange_of_not_predictablyReplicates

/-- info: 'MathFinLib.emmPriceRange_eq_Ioo_of_not_predictablyReplicates' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.emmPriceRange_eq_Ioo_of_not_predictablyReplicates

/-- info: 'MathFinLib.PredictablyReplicates.isGreatest_subhedge_and_isLeast_superhedge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PredictablyReplicates.isGreatest_subhedge_and_isLeast_superhedge

/-- info: 'MathFinLib.Market.predictablyReplicates_onGrid_iff_lowerPrice_eq_superPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.predictablyReplicates_onGrid_iff_lowerPrice_eq_superPrice

-- Bermudan swaptions and callable bonds (`Models/Rates/BermudanClaims.lean`): an exercise claim is
-- worth the expected Snell envelope of its discounted reward.
/-- info: 'MathFinLib.Contracts.bermudanValue_eq_integral_snellEnvelope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bermudanValue_eq_integral_snellEnvelope

-- General-Ω one-period FTAP (`FTAPOnePeriod.lean`): NoArbitrage ⟺ ∃ EMM for a
-- scalar L⁰ return on an arbitrary probability space (Föllmer–Schied §1.2 /
-- one-period DMW). A corollary of the vector theorem at `F = ℝ` (the logistic tilt
-- below) — no Hahn–Banach, no Kreps–Yan.
/-- info: 'MathFinLib.OnePeriod.ftap_one_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriod.ftap_one_period

-- General-Ω one-period FTAP, d assets (`FTAPOnePeriodVector.lean`): NoArbitrage ⟺ ∃ EMM
-- for an ℝᵈ-valued L⁰ return on an arbitrary probability space, redundant assets included.
-- Backward via the explicit density z = σ⟪θ₀,Y⟫ at a minimiser of the softplus potential, the
-- marginal utility at an optimal wealth (`OnePeriodUtility.lean`) — no Hahn–Banach, no L⁰-cone
-- closedness, no measurable selection.
/-- info: 'MathFinLib.OnePeriodVector.ftap_one_period_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.ftap_one_period_vector

/-! ## Itô → pricing bridge: the deterministic-integrand Wiener integral is Gaussian

`WienerIntegralGaussian.lean`: a deterministic-integrand Itô integral
`∫ f dB` is `gaussianReal 0 ‖f‖²` (charFun route: simple-process Gaussianity +
density + Lévy / `Measure.ext_of_charFun`). Its first pricing consumer is the
Vasicek terminal law (`VasicekSDEGaussian.lean`): the SDE solution
`r_T = mean + σ ∫₀ᵀ e^{−κ(T−s)} dB_s` has the posited law `N(mean, σ²(1−e^{−2κT})/(2κ))`,
**derived** rather than assumed — the first Itô-tower consumer in FixedIncome. -/

/-- info: 'MathFinLib.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal

/-- info: 'MathFinLib.isClosable_smoothMalliavinGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isClosable_smoothMalliavinGraph

/-- info: 'MathFinLib.malliavinDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.malliavinDeriv

/-- info: 'MathFinLib.HasMalliavinDeriv.comp_lipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDeriv.comp_lipschitz

/-- info: 'MathFinLib.HasMalliavinDeriv.map_absolutelyContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDeriv.map_absolutelyContinuous

/-- info: 'MathFinLib.HasMalliavinDerivProcess.integral_mul_vectorItoIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasMalliavinDerivProcess.integral_mul_vectorItoIsometry

/-- info: 'MathFinLib.vasicekShortRate_hasLaw_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekShortRate_hasLaw_gaussian

/-! ## The pathwise drift process

The mean energy on `(0, T]` of the difference between the paths of a simple process and those of a
class is their squared `L²` distance (Tonelli through the transfer from the trimmed to the product
measure). The drifts of the simple approximations in Girsanov's theorem converge by it. -/

/-- info: 'MathFinLib.FilteredIto.integral_setIntegral_sq_simple_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.integral_setIntegral_sq_simple_sub

/-! ## The change of numéraire — price invariance (IV↔I seam)

The numéraire measure `Q^N = Q.withDensity((N_T·B₀)/(N₀·B_T))` reprices every terminal claim
consistently: `changeOfNumeraire` is the invariance `N₀·𝔼^{Q^N}[X/N_T] = B₀·𝔼^Q[X/B_T]`, a pure
measure-transport identity plus cancellation of `N_T` — no integrability hypothesis.
`numeraireMeasure_isProbabilityMeasure` is the companion normalization (`N/B` a `Q`-martingale ⟹
`Q^N` a probability measure). The measure-theoretic interface is pinned too:
`numeraireMeasure_rnDeriv` makes the density the Radon–Nikodym derivative of `Q^N` against `Q`
(for σ-finite `Q` and measurable numéraire terminals), and
`numeraireMeasure_absolutelyContinuous` / `numeraireMeasure_absolutelyContinuous'` give the
two one-sided absolute continuities (measurable positive numéraires for the converse). The
abstract backbone is genuinely CONSUMED:
`numeraireMeasure` at `B_T = e^{rT}`, `B₀ = 1`, `N = S` is the Black–Scholes stock numéraire
`dQ^(S)/dQ = e^{−rT}·S_T/S₀` (`stockNumeraire_exercise_probability`). -/

/-- info: 'MathFinLib.changeOfNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.changeOfNumeraire

/-- info: 'MathFinLib.numeraireMeasure_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure_isProbabilityMeasure

/-- info: 'MathFinLib.stockNumeraire_exercise_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stockNumeraire_exercise_probability

/-- info: 'MathFinLib.numeraireMeasure_rnDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure_rnDeriv

/-- info: 'MathFinLib.numeraireMeasure_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure_absolutelyContinuous

/-- info: 'MathFinLib.numeraireMeasure_absolutelyContinuous'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure_absolutelyContinuous'

/-! ## Two further numéraire seams: the Kelly portfolio ⟹ EMM, and the exchange option

`kellyNumeraire_isRiskNeutral` is the discrete numéraire-*portfolio* ⟹ EMM identity: the
growth-optimal (Kelly) wealth, used as deflator, turns the physical measure into the
risk-neutral one (`q₊·b + q₋·(−1) = 0`), the `p`-independence being the Kelly first-order
condition. `exchangeOption_numeraire_price` exhibits Margrabe's `S²`-numéraire valuation
as a genuine `changeOfNumeraire` instance (`X` = the exchange payoff, `N = S²`). -/

/-- info: 'MathFinLib.kellyNumeraire_isRiskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyNumeraire_isRiskNeutral

/-- info: 'MathFinLib.exchangeOption_numeraire_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exchangeOption_numeraire_price

/-! ## Gaussian exercise tilt and two-factor rates

The exercise probability under the normalized Gaussian weight is `Φ(bsd2 + σ₂ρ√T)`.
The two-factor bond price is an exponential moment of integrated Gaussian rates. The coupon
bond prices follow through `value_fixedFlows_twoFactor`. -/

/-- info: 'MathFinLib.gaussianTilt_exercise_probability' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianTilt_exercise_probability

/-- info: 'MathFinLib.integral_exp_neg_twoFactorIntegratedRate' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_neg_twoFactorIntegratedRate

/-- info: 'MathFinLib.twoFactorBondFormula_affine' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.twoFactorBondFormula_affine

/-- info: 'MathFinLib.twoFactorBondFormula_independent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.twoFactorBondFormula_independent

/-- info: 'MathFinLib.Contracts.twoFactorZeroCurve_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.twoFactorZeroCurve_eq

/-- info: 'MathFinLib.Contracts.value_fixedFlows_twoFactor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_fixedFlows_twoFactor

/-! ## Distributional Girsanov (Track-α): the increment laws of `B^θ` under `Q` — constant → simple → continuous adapted (2026-07-09)

Three of the four defining Brownian properties of the drift-corrected process (all but path
continuity) — zero start, Gaussian `𝒩(0,t−s)` increments, and independent increments — are read
off, under the Girsanov measure `Q = P.withDensity(Z_T)`, from a *single* structural hypothesis:
that every `exp(a·B^θ − ½a²·)` is a `Q`-martingale on `[0,T]`. That reduction is
`isBrownianOn_of_expMartingale`, which runs the argument (marginal MGF → increment MGF →
independence of each increment from the past → `HasIndepIncrements`) exactly ONCE,
process-agnostically. Each θ regime then supplies only its own exponential-martingale identity
and lands as a one-line application:

* `Btheta_isBrownianOn` — CONSTANT θ, `Z·D = Wald(a−θ)` a genuine martingale everywhere (the
  instance that first validated the abstraction against a known-good result).
* `Btheta_simple_isBrownianOn` — SIMPLE (piecewise-constant adapted) θ, via the spine
  `E^{−c}·exp(a·B^θ − ½a²·) =ᵐ E^{a−c}` fed to the Bayes change-of-measure engine with an `L²`-Hölder
  mixed-time integrability. Strictly beyond constant θ, on the existing tower.
* `Btheta_isBrownianOn_adapted` — the culmination, bounded adapted CONTINUOUS θ under
  `Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)`. **Spine-free**: instead of proving a continuous Doléans
  stochastic exponential to be a martingale (the Novikov crux), the simple-θ identity is passed to
  the limit — the mixed-time set-integral `∫_A exp(a·Yⁿ−½)·Zⁿ_T dμ` converges through the
  a.e.-subsequence engine `tendsto_setIntegral_of_subseq_ae_of_sq_bound` with a route-A L⁴/AM-GM
  uniform `L²` bound, and no adapted-integrand Itô formula is used anywhere.

*2026-09-25:* until this date the independence read off was two increments at a time. It is now
independence of any number of increments (`HasIndepIncrements` on `[0,T]`, through
`hasIndepIncrements_of_indep_past`), which with the other two properties fixes the
finite-dimensional law of a Brownian motion on `[0,T]`. Path continuity is not stated. -/

/-- info: 'MathFinLib.isBrownianOn_of_expMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isBrownianOn_of_expMartingale

/-- info: 'MathFinLib.hasIndepIncrements_of_expMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasIndepIncrements_of_expMartingale

/-- info: 'MathFinLib.Btheta_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isBrownianOn

/-- info: 'MathFinLib.Btheta_simple_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_simple_isBrownianOn

/-- info: 'MathFinLib.Btheta_isBrownianOn_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isBrownianOn_adapted

/-! ### Continuous-time first FTAP: an EMM precludes simple-strategy arbitrage

A model-agnostic continuous-market frame (`Pricing/ContinuousMarket.lean`): an **equivalent
martingale measure** for a discounted price process precludes arbitrage against **simple**
(piecewise-constant, predictable, bounded) strategies — the honest, economically transparent
meaning-1 scope (general admissible strategies, NFLVR, and the converse are the deferred
Delbaen–Schachermayer meaning-2). The notion is the one `IsEMM`, at time `ℝ≥0`, with its horizon
`T`: `S` is a `Q`-martingale on `[0, T]`. The forward theorem is the discrete one: a simple strategy is a
discrete predictable strategy for the price sampled at its own dates (`IsEMM.sampled`),
its gains are the `F`-valued martingale transform (Theorem 2.2.9), and `IsEMM.noArbitrage`
(closing through `ae_zero_of_nonneg_of_integral_zero`) applies. Instantiated at `F = ℝ` by the discounted GBM under its risk-neutral measure (`Q = P`,
`discountedGBM_isMartingale` a `P`-martingale on all of `ℝ≥0`, hence an EMM at every horizon) and by
the Girsanov measure `bs_discounted_isEMM` (a martingale measure on `[0, T]` only). -/

/-- info: 'MathFinLib.ae_zero_of_nonneg_of_integral_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_zero_of_nonneg_of_integral_zero

/-- info: 'MathFinLib.ContinuousMarket.isEMM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isEMM_noArbitrageSimple

/-- info: 'MathFinLib.ContinuousMarket.IsSelfFinancing' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.IsSelfFinancing

/-- info: 'MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_const

/-- info: 'MathFinLib.ContinuousMarket.SimpleStrategy.isSelfFinancing' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.SimpleStrategy.isSelfFinancing

/-- info: 'MathFinLib.ContinuousMarket.SimpleStrategy.terminalValue_eq_martingaleTransform' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.SimpleStrategy.terminalValue_eq_martingaleTransform

/-- info: 'MathFinLib.Contracts.BlackScholes.hasItoDifferential_pathAssets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.hasItoDifferential_pathAssets

/-- info: 'MathFinLib.Contracts.BlackScholes.hasItoDifferential_discounted_pathAssets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.hasItoDifferential_discounted_pathAssets

/-- info: 'MathFinLib.Contracts.BlackScholes.pricePath_stockVol_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.pricePath_stockVol_ae_eq

/-- info: 'MathFinLib.Contracts.BlackScholes.longStock_isSelfFinancing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.longStock_isSelfFinancing

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_isSelfFinancing

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_admissible

/-- info: 'MathFinLib.HJM.HJMModel.bankAccount_eq_integral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.bankAccount_eq_integral

/-- info: 'MathFinLib.discountedGBM_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedGBM_isEMM

/-- info: 'MathFinLib.discountedGBM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discountedGBM_noArbitrageSimple

/-! ### Martingale representation, and the completeness it buys

The Itô integral `φ ↦ ∫₀ᵀ φ dB` is an isometry (`itoIsometry`, audited above); these theorems
identify its IMAGE exactly as the centered `𝓕ᴮ_T`-measurable part of `L²(μ)`. Surjectivity of an
isometry is a *totality* statement about its range, and it is proved as one: the range is closed
(the isometric image of a complete space) hence orthogonally complemented, so a centered
`𝓕ᴮ_T`-measurable `F` splits as `y + z` with `z ⊥ range`; `z` inherits measurability and centering,
so it is orthogonal to every step-integrand Doléans exponential
(`exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one` puts `D − 1` in the range, centering kills the
leftover `1`), and Wiener-exponential totality
(`eq_zero_of_orthogonal_prod_stepDoleans`) forces `z = 0`. No Malliavin calculus, no adapted-integrand
Itô formula.

* `itoIntegralCLM_surjective_onto_centered` — submodule form: range ⊔ constants = `lpMeas 𝓕ᴮ_T`.
* `exists_itoIntegral_representation` — terminal form, with a UNIQUE integrand (injectivity of an
  isometry).
* `martingale_representation` — process form (corpus `gir-thm-9.3.4`): `M t =ᵐ M 0 + (φ●B)_t` for
  `t ≤ T`, the terminal integrand spread over the horizon by
  `itoProcessCLM_eq_condExpL2`. `M 0` is not assumed constant — it is the representation at `t = 0`.

The finance reading (`Pricing/MarketCompleteness.lean`) is completeness:
`exists_replicating_strategy` hedges every square-integrable `𝓕ᴮ_T`-claim from initial wealth
`𝔼_μ[H]`, uniquely.

`measure_eq_of_pricesGainsAtZero` shows that a probability `Q ≪ μ` pricing all terminal Brownian
Itô gains at zero agrees with `μ` on `𝓕ᴮ_T`. This section takes `PricesGainsAtZero` as a
hypothesis. The tests in `BrownianPricing` below derive it from a stopped stock martingale
with nonvanishing volatility. `BrownianCompleteness` characterizes when a family of prices
determines the terminal law and replicates every square-integrable terminal claim. -/

/-- info: 'MathFinLib.itoIntegralCLM_surjective_onto_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.itoIntegralCLM_surjective_onto_centered

/-- info: 'MathFinLib.exists_itoIntegral_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_itoIntegral_representation

/-- info: 'MathFinLib.martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_representation

/-- info: 'MathFinLib.exists_replicating_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicating_strategy

/-- info: 'MathFinLib.measure_eq_of_pricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_eq_of_pricesGainsAtZero

/-! ### Downside performance metrics (#73)

The finite-state Omega identity, finite-path maximum drawdown, and Calmar
scaling law are audited here as one public acceptance bundle. -/

/-- info: 'MathFinLib.downsideMetrics_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.downsideMetrics_bundle

/-! ### von Neumann–Morgenstern expected utility (#178)

The layer beneath `Risk.UtilityDerivation`, which takes the expected-utility form as
given: lotteries with their mixture algebra, affinity of the expected-utility functional in
the mixture (the pivot — every axiom below is a corollary of it), the vNM axioms verified for
the induced preference, and cardinal uniqueness under positive affine rescaling. Soundness
half only: the representation theorem (axioms ⟹ ∃u) is deliberately out of scope, and the
module doc says so. -/

/-- info: 'MathFinLib.expectedUtility_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility_mix

/-- info: 'MathFinLib.prefersEU_affine_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prefersEU_affine_invariant

/-- info: 'MathFinLib.cdf_le_cdf_iff_integral_monotone_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cdf_le_cdf_iff_integral_monotone_le

/-! ### The Itô chain rule, the integral against a price, and the pricing measure

The phase that closed the `∫ φ dS` gap `MarketCompleteness` recorded. For a driver `φ` and
`M = φ●B`, the integral against `M` is built on the bracket-weighted `L²(φ²·trim_T)` and the
**chain rule** identifies it with `∫ ψφ dB`; the **band identity** `∫ Z·1_{(a,b]} dM =
Z·(M_b − M_a)` is what makes that construction the stochastic integral against `M` rather than
a name for a formula, and the weighted **density** theorem is what a dense family of such bands
requires. The conditional-density argument first treats measures with square-integrable
densities. For an Itô price with nonzero volatility almost everywhere, the bounded change
of law argument below extends the identification on terminal events to every dominated
probability making the stopped price a martingale. Integration of locally bounded processes
against general semimartingales is `IsSemimartingale.exists_isIntegralOperator`. -/

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.norm_itoIntegralAgainstCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.norm_itoIntegralAgainstCLM

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.simpleAssemblyOfMeasure_eq_sum_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.simpleAssemblyOfMeasure_eq_sum_bands

/-- info: 'MathFinLib.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange

/-- info: 'MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price

/-- info: 'MathFinLib.PricingMeasureL2Density.pricesGainsAtZero_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricingMeasureL2Density.pricesGainsAtZero_of_density

/-- info: 'MathFinLib.PricingMeasureL2Density.measure_eq_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricingMeasureL2Density.measure_eq_of_density

/-! ### The coherence pass over the chain-rule tower (2026-08-16)

Three things the first pass left. The band identity is now **summed** over a whole simple
process, so uniqueness can be stated against the written-out Riemann–Stieltjes sums rather than
against agreement with the integral being characterised. The construction is shown **closed under
itself**: `d⟨ψ●M⟩ = ψ² d⟨M⟩`. And the price gets an **adapted** version — `Martingale` requires
adaptedness pointwise, while the `Lp`-valued `pricePath` supplies only its a.e. version, so the
pricing-measure theorems were conditioned on a hypothesis with no exhibited witness;
`exists_density_price_martingale` is that witness, the price-side counterpart of
`pricesGainsAtZero_self`. -/

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_simpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_simpleProcess

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_unique_of_riemannStieltjes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_unique_of_riemannStieltjes

/-- info: 'MathFinLib.ItoIntegralAgainstMartingale.bracketMeasure_mulLI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralAgainstMartingale.bracketMeasure_mulLI

/-- info: 'MathFinLib.LpMulIsometry.sqWeight_sqWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LpMulIsometry.sqWeight_sqWeight

/-- info: 'MathFinLib.FilteredIto.uncurry_ae_eq_sum_rectTerm_of_ae_fst_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.uncurry_ae_eq_sum_rectTerm_of_ae_fst_ne_zero

/-- info: 'MathFinLib.MarketCompletenessInPrice.exists_adapted_price_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MarketCompletenessInPrice.exists_adapted_price_martingale

/-- info: 'MathFinLib.PricingMeasureL2Density.exists_density_price_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricingMeasureL2Density.exists_density_price_martingale

/-! ### The contracts tower: pricing by composition, not by a third integral (2026-08-17)

`MathFinLib/Contracts/` (the language in `Core`, `Adapted` and `Pricing`; the instruments in
`Instruments/`; one file per model in `Models/`) separates a payoff's *meaning* — reified as `Payoff`/`Contract` data, independent of any stochastic model — from the
model that prices it. Every payoff elsewhere in this library is written inline as a lambda inside
the integral that prices it, so the payoff and the model are the same syntactic object; here they
are not, and that separation is what buys the capped call its headline: `cappedCall K₁ K₂ T` is
*defined* as a long call at `K₁` composed with a short call at `K₂`, `cappedCall_payoff_eq` proves
the composed object really pays `min(max(S − K₁, 0), K₂ − K₁)`, and `value_cappedCall` prices it as
the *difference of two already-proved `europeanCall` values* — by `Contract.value_both` and
`Contract.value_scale` alone, with no integral touched a third time. The instruments and what they
pay are in `Contracts/Instruments/Options.lean`, with no model; `Models/BlackScholes/BlackScholes.lean`
prices them, and reduces each of `europeanCall`, `europeanPut` and `digitalCall` to the library's existing closed
forms exactly once; every composed instrument built from them afterward prices by algebra on those
three values rather than by a fresh integration argument.

A second model prices the same terms (2026-10-28). `Models/Binomial/Binomial.lean` reads the
underlying off coin-flip paths and gives each European payoff its tree price; there every fixed-date
contract is integrable, because the model is bounded (`Contract.integrable_pathPV_of_bounded`).
`tendsto_binomial_value_europeanCall` then shows that `europeanCall K T`, one term, has CRR values
converging to its Black–Scholes value. The contract stays fixed and only the model moves.
In the tree the value is also the cost of a hedge (2026-10-29): `pathPV_eq_value_add_gains` writes
a European contract's discounted payoff, on every path, as its value plus the gains of a
predictable strategy in the discounted spot.
Beyond a single model (2026-10-29): put–call parity holds in closed form in every model whose
discounted price is a martingale (`value_europeanCall_sub_put_of_martingale`); a swap on a
deterministic curve is worth `payerSwapValue` (`value_payerSwap`); and the hedged binomial seller
has zero value-at-risk under every law of the flips (`Binomial.valueAtRisk_hedged_eq_zero`).

The layered design and the framing "the contract is not the model" are due to Paul Bilokon, *The
Contract Is Not the Model* (working paper, 9 August 2026), with code at
<https://github.com/thalesians/lean_contracts> (Apache-2.0); no code is copied from it — see each
module's `## Source` section for the full credit line. -/

/-- info: 'MathFinLib.Contracts.cappedCall_payoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.cappedCall_payoff_eq

/-- info: 'MathFinLib.Contracts.BlackScholes.value_cappedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_cappedCall

/-- info: 'MathFinLib.Contracts.tendsto_binomial_value_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_binomial_value_europeanCall

/-- info: 'MathFinLib.Contracts.Binomial.pathPV_eq_value_add_gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.pathPV_eq_value_add_gains

/-- info: 'MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanCall_sub_put_of_martingale

/-- info: 'MathFinLib.Contracts.value_europeanCall_ge_of_yield_martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanCall_ge_of_yield_martingale

/-- info: 'MathFinLib.Contracts.value_europeanPut_ge_of_yield_martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_europeanPut_ge_of_yield_martingale

/-- info: 'MathFinLib.Contracts.value_forward_eq_zero_iff_of_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_forward_eq_zero_iff_of_integral

/-- info: 'MathFinLib.Contracts.discount_eq_of_two_strikes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.discount_eq_of_two_strikes

/-- info: 'MathFinLib.bermudanPrice_call_sub_put_mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice_call_sub_put_mem_Icc

/-- info: 'MathFinLib.Contracts.value_payerSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_payerSwap

/-- info: 'MathFinLib.Contracts.Binomial.valueAtRisk_hedged_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.valueAtRisk_hedged_eq_zero

/-- info: 'MathFinLib.Contracts.BlackScholes.callGridLoss_eq_neg_contractLoss_sub_gains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.callGridLoss_eq_neg_contractLoss_sub_gains

/-- info: 'MathFinLib.Contracts.BlackScholes.callGridLoss_secondMoment' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.callGridLoss_secondMoment

/-- info: 'MathFinLib.Contracts.BlackScholes.eventually_abs_callCellRemainder_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.eventually_abs_callCellRemainder_le

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedShortfall_callGridLoss_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedShortfall_callGridLoss_le

/-- info: 'MathFinLib.Contracts.BlackScholes.tendsto_expectedShortfall_callGridLoss' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.tendsto_expectedShortfall_callGridLoss

/-- info: 'MathFinLib.Contracts.BlackScholes.uniformCallStrategy_isSelfFinancing' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.uniformCallStrategy_isSelfFinancing

/-- info: 'MathFinLib.expectedShortfall_le_integral_add_sqrt_variance' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_le_integral_add_sqrt_variance

/-! ### The bracket is conditional (2026-08-27)

`MathFinLib/Probability/Martingales/PointwiseBracket.lean` closes the rung above `norm_sq_increment_eq_bracket`:
for `M = φ●B` on `[0,T]` and `a ≤ b ≤ T`, `μ[(M_b − M_a)² | 𝓕_a] =ᵐ μ[⟨M⟩_b − ⟨M⟩_a | 𝓕_a]`, with
the bracket increment the *pathwise* `∫_a^b φ_u(ω)² du` (`bracketRep`) rather than the bracket
*measure*, which weights time-and-sample by `φ²` and so integrates `ω` out.

The identity is the Itô isometry localised. A conditional-expectation identity between integrable
variables is an identity of `𝓕_a`-set integrals; on such a set `𝟙_F` is a bounded
`𝓕_a`-measurable factor, so `itoIntegralCLM_smulAdapted` — the `𝓕_a`-linearity built for the
*first* moment — folds it back inside one Itô integral, of `𝟙_F·𝟙_{(a,b]}·φ`, and squaring costs
nothing because `𝟙_F² = 𝟙_F`. Tonelli through the trim takes the other side to the same rectangle
integral `∫_{(a,b]×F} φ²`. No density argument and no ε-extension.

Not claimed, and stated wherever the claim is: `bracketRep` is not asserted adapted, so the
bracket is delivered through its increments' conditional expectations rather than as an adapted
increasing process. That it is the limit of sums of squared increments is `ItoBracket`. -/

/-- info: 'MathFinLib.PointwiseBracket.condExp_band_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PointwiseBracket.condExp_band_second_moment

/-! ### The bracket is adapted, and compensates `M²` (2026-08-28)

`MathFinLib/Probability/Martingales/BracketCompensator.lean` supplies the adaptedness `PointwiseBracket`
deliberately did not claim, and cashes it. `⇑φ` is strongly measurable for the *predictable*
σ-algebra, which mixes all of `𝓕_s`; nothing about it is `𝓕_b`-measurable on its own. What is true
is a **trace** statement: intersected with a band `(a,b] × Ω`, every predictable set is
`Borel(ℝ≥0) ⊗ 𝓕_b`-measurable — on a generator `(c,d] × F` the *left* endpoint decides, either
`c ≤ b` and `F ∈ 𝓕_c ⊆ 𝓕_b`, or `c > b` and the intersection is empty. Clamping the squared
representative to the band therefore makes it product-measurable at `b`, and integrating the time
variable out leaves an honestly `𝓕_b`-measurable function of `ω` (`measurable_bracketRep`,
`bracketProcess_adapted`).

With `⟨M⟩_a` adapted it may be split off a conditional expectation, and the conditional bracket
identity rearranges into `μ[M_b² − ⟨M⟩_b | 𝓕_a] =ᵐ M_a² − ⟨M⟩_a` — the property that makes `⟨M⟩`
*the* compensator of `M²` rather than a formula with a suggestive name. Still not claimed: any
pathwise quadratic variation, and a bundled `Martingale` structure (the `Lp`-valued `M` supplies
only a.e. adaptedness). -/

/-- info: 'MathFinLib.BracketCompensator.bracketProcess_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BracketCompensator.bracketProcess_adapted

/-- info: 'MathFinLib.BracketCompensator.condExp_sq_sub_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BracketCompensator.condExp_sq_sub_bracket

/-! ### Glosten-Milgrom adverse selection (2026-09-01)

`MathFinLib/Markets/Microstructure/GlostenMilgrom.lean` derives the bid-ask spread from adverse selection
alone. Five theorems are pinned, one per load-bearing claim.

The **trade probabilities** are derived from the trader mix rather than assumed, which is what
separates a `full` entry from a restatement: `(μ[|H]).real B = (1 + p)/2`, on `μ.real` throughout.

`cond_real_eq` is the **seam**: Bayes in `ℝ` once, generically, which is
what identifies the model's posterior `(μ[|B]).real H` with the real function `postBuy` the closed
form is about. Without it the measure-theoretic half and the real-analysis half are true
statements about unrelated objects. Conditioning on a null event is the zero measure, so `x/0 ↦ 0`
is exactly where a careless step would manufacture a silent wrong answer.

`spread_pos_of_model` is the result itself, from the model's own primitives.

`spread_junk_at_corner` is why the statement carries `0 < θ < 1`, which the issue's acceptance
criterion omits: at `θ = 1, p = 1` the closed form returns the *entire* `V_H - V_L` as the
spread — the largest there could be — at the one point where the value is common knowledge and
the true spread is `0`. Nothing errors; `0/0 = 0` does it. Pinning it keeps that fact from
quietly changing under the entry that depends on it.

`spread_pos_witness` closes the vacuity question: a six-point space — value high or low, trader
informed or not, uninformed trader tossing a coin — satisfies every hypothesis of
`spread_pos_of_model`, symbolically in `θ` and `p`, so the result is not true for want of a
model. -/

/-- info: 'MathFinLib.Execution.cond_buy_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.cond_buy_high

/-- info: 'MathFinLib.Execution.cond_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.cond_real_eq

/-- info: 'MathFinLib.Execution.spread_pos_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.spread_pos_of_model

/-- info: 'MathFinLib.Execution.spread_junk_at_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.spread_junk_at_corner

/-- info: 'MathFinLib.Execution.spread_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.spread_pos_witness

/-! ## American put option exercise-boundary geometry -/

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut_market

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_dividendPutSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_dividendPutSolution

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.deriv_deriv_brownianUsualExerciseBoundary_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.deriv_deriv_brownianUsualExerciseBoundary_pos

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_intrinsic_of_deep_in_the_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_intrinsic_of_deep_in_the_money

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_americanPutValue_of_lt_exerciseThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_americanPutValue_of_lt_exerciseThreshold

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold

/-! ### The price with a drift (2026-09-29)

`gainsDrift_eq_setIntegral` identifies the drift part of `∫ψ dS` with the pathwise Lebesgue
integral of `ψb`. `gainsDrift_zero_drift` recovers the driftless integral at `b = 0`, a.e. rather
than definitionally, since `0 : Lp` is zero only almost everywhere. -/

/-- info: 'MathFinLib.PricePathDrift.gainsDrift_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricePathDrift.gainsDrift_eq_setIntegral

/-- info: 'MathFinLib.PricePathDrift.gainsDrift_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricePathDrift.gainsDrift_zero_drift

/-! ## Quantitative risk management: quantiles, VaR/ES for every law, copulas, EVT, IRB -/

/-- info: 'MathFinLib.hasLaw_quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_quantile

/-- info: 'MathFinLib.quantile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile_le_iff

/-- info: 'MathFinLib.isLeast_rockafellarUryasev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_rockafellarUryasev

/-- info: 'MathFinLib.ConvexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConvexOrder

/-- info: 'MathFinLib.expectedShortfall_le_of_convexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_le_of_convexOrder

/-- info: 'MathFinLib.CompletelyMixable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompletelyMixable

/-- info: 'MathFinLib.CompletelyMixable.exists_convexOrder_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompletelyMixable.exists_convexOrder_min

/-- info: 'MathFinLib.eventually_completelyMixable_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eventually_completelyMixable_of_absolutelyContinuous

/-- info: 'MathFinLib.expectedShortfall_isCoherentRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_isCoherentRiskMeasure

/-- info: 'MathFinLib.expectedShortfall_isCoherentRiskMeasure_and_isLawInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_isCoherentRiskMeasure_and_isLawInvariant

/-- info: 'MathFinLib.isGreatest_integral_mul_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_integral_mul_expectedShortfall

/-- info: 'MathFinLib.isCoherentRiskMeasure_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_superhedgingPrice

/-- info: 'MathFinLib.le_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.le_superhedgingPrice

/-- info: 'MathFinLib.representingSet_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.representingSet_expectedShortfall

/-- info: 'MathFinLib.expectedShortfall_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.valueAtRisk_sum_bernoulli_superadditive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_sum_bernoulli_superadditive_iff

/-- info: 'MathFinLib.valueAtRisk_add_gt_of_paretoHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_add_gt_of_paretoHalf

/-- info: 'MathFinLib.strictlyElicits_pinballLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictlyElicits_pinballLoss

/-- info: 'MathFinLib.not_isElicitable_expectedShortfall_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_isElicitable_expectedShortfall_integrable

/-- info: 'MathFinLib.strictlyElicits_fisslerZiegelExpScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictlyElicits_fisslerZiegelExpScore

/-- info: 'MathFinLib.isElicitable_quantile_lowerExpectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isElicitable_quantile_lowerExpectedShortfall

/-- info: 'MathFinLib.measureReal_le_eq_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_le_eq_copulaOf

/-- info: 'MathFinLib.isCopula_claytonCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCopula_claytonCopula

/-- info: 'MathFinLib.claytonCopula_real_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.claytonCopula_real_Iic

/-- info: 'MathFinLib.exists_isCopula_claytonCopulaFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isCopula_claytonCopulaFun

/-- info: 'MathFinLib.covariance_eq_integral_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_eq_integral_cdf

/-- info: 'MathFinLib.measureReal_poisson_max_gpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_poisson_max_gpd

/-- info: 'MathFinLib.gpdCDF_inMDA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gpdCDF_inMDA

/-- info: 'MathFinLib.tendsto_valueAtRisk_oneFactorLossFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_valueAtRisk_oneFactorLossFraction

/-- info: 'MathFinLib.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec

/-- info: 'MathFinLib.valueAtRisk_gbm_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_gbm_loss

/-! ### The CIR loadings (2026-10-14)

`hasDerivAt_cirBondB`: for `κ² + 2σ² > 0`, the closed-form CIR rate loading solves
`B' = 1 − κB − ½σ²B²` at every `T`. `hasDerivAt_cirBondA`: for `σ ≠ 0`, the log-form level
loading solves `A' = −κθB`. The bond price itself is not derived. -/

/-- info: 'MathFinLib.hasDerivAt_cirBondB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_cirBondB

/-- info: 'MathFinLib.hasDerivAt_cirBondA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_cirBondA

/-! ### Schwartz one-factor commodity futures (2026-10-18)

`schwartzFuturesPrice_eq_integral`: for the log spot `ln S_T` in its Ornstein–Uhlenbeck Wiener
representation, `E[S_T] = exp(m_T + v_T/2)` with `m_T = vasicekSDEMean` and
`v_T = vasicekSDEVariance`, via `mgf_gaussianReal` at `1`: the Schwartz (1997) one-factor futures
price. That the representation solves the Schwartz SDE is cited, not proved. -/

/-- info: 'MathFinLib.schwartzFuturesPrice_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzFuturesPrice_eq_integral

/-! ### Schwartz–Smith two-factor commodity futures (2026-12-14)

`schwartzSmithMarket_isPricingMeasure` + `schwartzSmithFuturesPrice_eq_spotMean`: the law of
the log spot at `T` is a pricing measure of the one-date market `schwartzSmithMarket` (the
numéraire the unit account, so the rate is zero), and the futures price — defined as that
`Market.price` of the spot delivered at `T` — equals the spot mean closed form
`schwartzSmithSpotMean`, the zero-rate market corollary. -/

/-- info: 'MathFinLib.schwartzSmithMarket_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithMarket_isPricingMeasure

/-- info: 'MathFinLib.schwartzSmithFuturesPrice_eq_spotMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.schwartzSmithFuturesPrice_eq_spotMean

/-! ### Calendar-spread arbitrage

Gatheral–Jacquier 2014, Lemma 2.1: martingale calls rise with maturity; prices rise with
maturity iff total variance does; the raw-SVI family form; and the slice-crossing quartic of two
raw SVI slices (their Lemma 3.3), with the strict order of variances, calls and markets when it
has no real root. -/

/-- info: 'MathFinLib.integral_posPart_sub_mono_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_posPart_sub_mono_of_martingale

/-- info: 'MathFinLib.calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.calendar_free_iff

/-- info: 'MathFinLib.monotone_totalVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.monotone_totalVariance_of_martingale

/-- info: 'MathFinLib.SVI.bsSmile_calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.bsSmile_calendar_free_iff

/-- info: 'MathFinLib.SVI.eval_crossingQuartic_of_variance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.eval_crossingQuartic_of_variance_eq

/-- info: 'MathFinLib.SVI.natDegree_crossingQuartic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.natDegree_crossingQuartic_le

/-- info: 'MathFinLib.SVI.crossing_encard_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.crossing_encard_le_four

/-- info: 'MathFinLib.SVI.variance_lt_of_eval_crossingQuartic_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.variance_lt_of_eval_crossingQuartic_ne

/-- info: 'MathFinLib.SVI.bsSmile_lt_of_eval_crossingQuartic_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.bsSmile_lt_of_eval_crossingQuartic_ne

/-- info: 'MathFinLib.SVI.exists_market_call_lt_of_eval_crossingQuartic_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_call_lt_of_eval_crossingQuartic_ne

/-! ### SABR: the ATM limit, the backbone law, the ATM Black-76 price (2026-10-22)

Hagan–Kumar–Lesniewski–Woodward 2002. `tendsto_sabrImpliedVol_atm`: the printed smile formula
(eq. 2.17a-c, `⋯` dropped) tends to the ATM formula (eq. 2.18) as `K → f`, `K ≠ f`, the `0/0`
of `z/x(z)` resolved by `x'(0) = 1`. `hasDerivAt_log_sabrBackbone`: along `α / f^(1-β)`,
`d log σ / df = (β − 1)/f`; `hasDerivAt_log_sabrBackbone_exp`: the log-log form
`d log σ / d log f = β − 1`. `sabrATMVol_black_futures_price`: Black-76 at eq. 2.18's vol, from
`black_futures_formula_atm`. The singular-perturbation derivation and any error bound against
the SABR model are not proved. -/

/-- info: 'MathFinLib.tendsto_sabrImpliedVol_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_sabrImpliedVol_atm

/-- info: 'MathFinLib.hasDerivAt_log_sabrBackbone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_log_sabrBackbone

/-- info: 'MathFinLib.hasDerivAt_log_sabrBackbone_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_log_sabrBackbone_exp

/-- info: 'MathFinLib.sabrATMVol_black_futures_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_black_futures_price

/-! ### Dupire: the distributional headline and the pointwise Thm 9.5 (2026-10-25)

Bagaria ch. 9, zero rates, on a driftless Itô process `dX = ∑ⱼ δⱼ dBʲ` with bounded
coefficients (`GyongyMimicry.IsBoundedCoeffItoProcess`); below `δ_t²` is short for `∑ⱼ (δⱼ)_t²`.
`dupire_weak` (Thm 9.5 ∘
Thm 9.7 in distributional form): for every smooth compactly supported strike density `ψ`,
`d/dT ∫ ψ(K) C(T, K) dK = ½ · 𝔼[ψ(X_T) · b̂²(T, X_T)]` — together with `breedenLitzenberger_weak`
this is `∂_T C = ½ · b̂²(T, ·) · ∂²_K C` in `D'(ℝ_K)`, with no density, no Tanaka formula and no
regularity hypothesis on the call surface: the payoff `(x − K)⁺`, not `C²`, is smeared against
`ψ` first (Carr–Madan spanning). `dupire_pointwise` (Thm 9.5 proper): when `σloc(K)²·K²` is a
continuous version of `𝔼[δ_t² | X_t = K]` on a strike window, `σloc(K)² = 2·∂_T C / (K²·∂²_K C)`
at every strike with `C_KK > 0`, the regularity of the defined `callSurface` carried as
hypotheses, never derived. The weak forward equation consumed here
(`GyongyMimicry.marginal_flow_weak_equation_fn`) is pinned transitively through the
`dupire_weak` guard. The mimicry theorem (`GyongyMimicry.gyongy_mimicry_of_flowUnique`) has its own
guard above. Nonzero rates and the lognormal flat-vol check are outside the
bounded-coefficient process class. -/

/-- info: 'MathFinLib.Dupire.dupire_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Dupire.dupire_weak

/-- info: 'MathFinLib.Dupire.dupire_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Dupire.dupire_pointwise

-- Blueprint nodes tagged 2026-11-06 (interest-rate parity, unilateral CVA): the covered and
-- uncovered parities agree, and CVA with Gaussian exposure under independence.

/-- info: 'MathFinLib.covered_eq_uncovered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covered_eq_uncovered_interest_parity

/-- info: 'MathFinLib.CVA.cva_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.cva_gaussian

/-- info: 'MathFinLib.CVA.price_defaultLoss_eq_cva' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.price_defaultLoss_eq_cva

/-- info: 'MathFinLib.Market.netExDividendValue' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.netExDividendValue

/-- info: 'MathFinLib.Market.netExDividendValue_ae_eq_of_setIntegral_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.netExDividendValue_ae_eq_of_setIntegral_eq

/-- info: 'MathFinLib.Market.exposureMeasures_netExDividendValue_eq_of_setIntegral_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exposureMeasures_netExDividendValue_eq_of_setIntegral_eq

/-- info: 'MathFinLib.Market.counterpartyCloseout' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout

/-- info: 'MathFinLib.Market.counterpartyCloseout_eq_neg_unilateral_of_no_bank_default' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout_eq_neg_unilateral_of_no_bank_default

/-- info: 'MathFinLib.Market.deflator_mul_netExDividendValue_ae_eq_condExp' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflator_mul_netExDividendValue_ae_eq_condExp

/-- info: 'MathFinLib.Market.expectedExposure_netExDividendValue_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.expectedExposure_netExDividendValue_le

/-- info: 'MathFinLib.Market.potentialFutureExposure_netExDividendValue_sub_const' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.potentialFutureExposure_netExDividendValue_sub_const

/-- info: 'MathFinLib.Market.integrable_deflator_mul_collateralizedExposure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.integrable_deflator_mul_collateralizedExposure

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_integral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_integral

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_grid' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_grid

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_grid_add_covariance' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_grid_add_covariance

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_eq_cdsParSpread_add_covariance' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_eq_cdsParSpread_add_covariance

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_prod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_prod

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_neg_prod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_neg_prod

/-- info: 'MathFinLib.CVA.valueOfDefaultLoss_prod_eq_density' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.valueOfDefaultLoss_prod_eq_density

/-- info: 'MathFinLib.Market.counterpartyCloseout_eq_grid' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout_eq_grid

/-- info: 'MathFinLib.numeraireMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure

/-- info: 'MathFinLib.snellEnvelope_le_supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope_le_supermartingale

/-- info: 'MathFinLib.marshallOlkin_firstToDefault_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marshallOlkin_firstToDefault_survival

/-- info: 'MathFinLib.sum_deriv_keyRate_eq_deriv_bondPriceDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_deriv_keyRate_eq_deriv_bondPriceDisc

/-- info: 'MathFinLib.Btheta_isFilteredPreBrownian_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Btheta_isFilteredPreBrownian_predictable_of_bdd

/-- info: 'MathFinLib.Contracts.BlackScholes.value_europeanCall_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_europeanCall_physical

/-- info: 'MathFinLib.Contracts.BlackScholes.value_physical_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_physical_eq_riskNeutral

/-- info: 'MathFinLib.isSelfFinancingPortfolio_hedge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSelfFinancingPortfolio_hedge

/-- info: 'MathFinLib.hasItoDifferential_discounted_bsCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasItoDifferential_discounted_bsCallPrice

/-- info: 'MathFinLib.StochasticFubini.stochFubini_ofCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_ofCLM

/-- info: 'MathFinLib.noArbitrage_iff_noArbitrageLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_iff_noArbitrageLocal

/-- info: 'MathFinLib.exists_isEMM_of_onePeriodDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEMM_of_onePeriodDensities

/-- info: 'MathFinLib.Contracts.BlackScholes.europeanCall_deltaHedge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.europeanCall_deltaHedge

/-! ## Blueprint objects and area anchors -/

/-- info: 'MathFinLib.Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Phi

/-- info: 'MathFinLib.quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile

/-- info: 'MathFinLib.valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk

/-- info: 'MathFinLib.expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall

/-- info: 'MathFinLib.IsConvexRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsConvexRiskMeasure

/-- info: 'MathFinLib.IsLawInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLawInvariant

/-- info: 'MathFinLib.acceptableUnderUtility_exp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.acceptableUnderUtility_exp_iff

/-- info: 'MathFinLib.entropicRisk_sub_dual_eq_klDiv_tilted' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropicRisk_sub_dual_eq_klDiv_tilted

/-- info: 'MathFinLib.eq_exponentialSellerPrice_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_exponentialSellerPrice_iff

/-- info: 'MathFinLib.existsUnique_max_caraUtility_wealth_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_max_caraUtility_wealth_of_finite

/-- info: 'MathFinLib.existsUnique_minimumEntropyPricingMeasure_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_minimumEntropyPricingMeasure_of_finite

/-- info: 'MathFinLib.exists_pricingMeasure_klDiv_pythagorean' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pricingMeasure_klDiv_pythagorean
/-- info: 'MathFinLib.isCompact_wealthsFromGains_inter_Ici' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCompact_wealthsFromGains_inter_Ici
/-- info: 'MathFinLib.strictConcaveOn_expectedUtility' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictConcaveOn_expectedUtility

/-- info: 'MathFinLib.exists_tendsto_exponentialIndifferencePrices_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_tendsto_exponentialIndifferencePrices_zero

/-- info: 'MathFinLib.exponentialBuyerPrice_le_price_le_exponentialSellerPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialBuyerPrice_le_price_le_exponentialSellerPrice

/-- info: 'MathFinLib.exponentialHedge_duality_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_of_finite

/-- info: 'MathFinLib.exponentialHedge_duality_of_tilt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_of_tilt

/-- info: 'MathFinLib.exponentialHedge_duality_tradedGains_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_tradedGains_of_finite

/-- info: 'MathFinLib.exponentialHedge_duality_tradedGains_of_isMinOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialHedge_duality_tradedGains_of_isMinOn

/-- info: 'MathFinLib.exponentialIndifferencePrices_of_mem_wealthsFromGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialIndifferencePrices_of_mem_wealthsFromGains

/-- info: 'MathFinLib.exponentialSellerPrice_le_superhedgingPriceForGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialSellerPrice_le_superhedgingPriceForGains

/-- info: 'MathFinLib.exponentialSellerPrice_smul' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialSellerPrice_smul

/-- info: 'MathFinLib.hedgedEntropicRisk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgedEntropicRisk

/-- info: 'MathFinLib.neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.neg_superhedgingPriceForGains_neg_le_exponentialBuyerPrice

/-- info: 'MathFinLib.real_singleton_tilted_mem_pricingProbVectorsForGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.real_singleton_tilted_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.tendsto_exponentialBuyerPrice_atTop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_exponentialBuyerPrice_atTop

/-- info: 'MathFinLib.tendsto_exponentialSellerPrice_atTop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_exponentialSellerPrice_atTop

/-- info: 'MathFinLib.superhedgingPrice_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.superhedgingPrice_isLUB

/-- info: 'MathFinLib.IsCoherentRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentRiskMeasure

/-- info: 'MathFinLib.IsEquivProbMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEquivProbMeasure

/-- info: 'MathFinLib.IsEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM

/-- info: 'MathFinLib.pricingProbVectorsForGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pricingProbVectorsForGains

/-- info: 'MathFinLib.snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope

/-- info: 'MathFinLib.Contracts.Contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract

/-- info: 'MathFinLib.Contracts.Contract.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.value

/-- info: 'MathFinLib.Contracts.HasCashflows.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasCashflows.value

/-- info: 'MathFinLib.Contracts.HasCashflows.valueOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.HasCashflows.valueOf

/-- info: 'MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall

/-- info: 'MathFinLib.Contracts.BlackScholes.knockOutValue_eq_heynenKatA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.knockOutValue_eq_heynenKatA

/-- info: 'MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_eq_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_eq_image

/-- info: 'MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_dividends_eq_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_continuousDownOutCall_dividends_eq_image

/-- info: 'MathFinLib.Market.IsPricingMeasure.monteCarlo_european' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.monteCarlo_european

/-- info: 'MathFinLib.Contracts.BlackScholes.monteCarlo_european_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.monteCarlo_european_price

/-- info: 'MathFinLib.Contracts.BlackScholes.monteCarlo_call_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.monteCarlo_call_price

/-- info: 'MathFinLib.Contracts.BlackScholes.monteCarlo_put_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.monteCarlo_put_price

/-- info: 'MathFinLib.Market.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price

/-- info: 'MathFinLib.zcbPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.zcbPrice

/-- info: 'MathFinLib.BinomialNoArb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BinomialNoArb

/-- info: 'MathFinLib.SurvivalModel.survivalFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.survivalFunction

/-- info: 'MathFinLib.HJM.HJMModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel

/-- info: 'MathFinLib.Contracts.martingale_forwardLibor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.martingale_forwardLibor

/-- info: 'MathFinLib.Contracts.LiborMarketData.exists_liborMarketModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.LiborMarketData.exists_liborMarketModel

/-- info: 'MathFinLib.Contracts.LiborMarketData.libor_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.LiborMarketData.libor_consistency

/-- info: 'MathFinLib.Contracts.BondModel.libor_consistency_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BondModel.libor_consistency_filtered

/-- info: 'MathFinLib.Contracts.BondModel.condExp_libor_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BondModel.condExp_libor_forward

/-- info: 'MathFinLib.HJM.HJMModel.HasExponentialVol.shortRate_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.HasExponentialVol.shortRate_sde

/-- info: 'MathFinLib.HJM.HJMModel.HasExponentialVol.bond_eq_hullWhite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.HasExponentialVol.bond_eq_hullWhite

/-- info: 'MathFinLib.HJM.HJMModel.HasExponentialVol.bond_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.HasExponentialVol.bond_affine

/-- info: 'MathFinLib.TenorGrid.piecewiseLinear_rate_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TenorGrid.piecewiseLinear_rate_between

/-- info: 'MathFinLib.gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianFactorCopula

/-- info: 'MathFinLib.martingaleTransform_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingaleTransform_isMartingale

/-- info: 'MathFinLib.tendsto_empiricalCDF_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_empiricalCDF_ae

/-- info: 'MathFinLib.tendstoUniformly_empiricalCDF_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUniformly_empiricalCDF_ae

/-- info: 'MathFinLib.tendsto_quantile_of_tendstoInDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_quantile_of_tendstoInDistribution

/-- info: 'MathFinLib.exists_isCopula_measureReal_le_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isCopula_measureReal_le_eq

/-- info: 'MathFinLib.MonteCarlo.sampleMean_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.sampleMean_tendsto_ae

/-- info: 'MathFinLib.compoundPoisson_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundPoisson_mgf

/-- info: 'MathFinLib.IsCompoundPoisson.integral_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompoundPoisson.integral_compoundSum

/-- info: 'MathFinLib.integral_itoLevyIntegralL2_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_itoLevyIntegralL2_eq_zero

/-- info: 'MathFinLib.hasSum_mul_measureReal_compoundSum_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasSum_mul_measureReal_compoundSum_poisson

/-- info: 'MathFinLib.martingale_levyIntegralProcess_eLpNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_levyIntegralProcess_eLpNorm_le

/-- info: 'MathFinLib.PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.exists_itoLevyIntegralL2_ae_eq_stochInt

/-- info: 'LinearMap.norm_extendOfNorm_eq_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.norm_extendOfNorm_eq_of_isometry

/-- info: 'MathFinLib.martingale_levyIntegralProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_levyIntegralProcess

/-- info: 'MathFinLib.dotProduct_mulVec_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_le_of_lagrangian_FOC

/-- info: 'MathFinLib.isRiskParity_of_uniform_log_barrier_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isRiskParity_of_uniform_log_barrier_FOC

/-- info: 'MathFinLib.bondPortfolio_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_immunization_first_order

/-- info: 'MathFinLib.vasicekBondFormula_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekBondFormula_solves_pde

/-- info: 'MathFinLib.Heston.hestonProfile_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonProfile_pde

/-- info: 'MathFinLib.DeFi.impermanentLoss_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.impermanentLoss_nonpos

/-- info: 'MathFinLib.DeFi.v3PositionValue_le_coveredCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_le_coveredCall

/-- info: 'MathFinLib.Execution.condExp_payoff_eq_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.condExp_payoff_eq_quote

/-- info: 'MathFinLib.prob_healthFactorV1_lt_one_eq_kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_healthFactorV1_lt_one_eq_kmvPD

/-- info: 'MathFinLib.kellyFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyFraction

/-- info: 'MathFinLib.sharpeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sharpeRatio

/-- info: 'MathFinLib.beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.beta

/-- info: 'MathFinLib.minVarWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.minVarWeightTwo

/-- info: 'MathFinLib.IsTangentPortfolioN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsTangentPortfolioN

/-- info: 'MathFinLib.trackingErrorSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trackingErrorSq

/-- info: 'MathFinLib.isLeast_rockafellarUryasev_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_rockafellarUryasev_compoundPoisson

/-! ## Shared objects and bridges -/

/-- info: 'MathFinLib.gbmValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gbmValue

/-- info: 'MathFinLib.FeynmanKacHeatEquation.feynmanU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FeynmanKacHeatEquation.feynmanU

/-- info: 'MathFinLib.martingaleTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingaleTransform

/-- info: 'MathFinLib.pathCylinder' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathCylinder

/-- info: 'MathFinLib.BSCallHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BSCallHyp

/-- info: 'MathFinLib.LognormalHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LognormalHyp

/-- info: 'MathFinLib.IsLundbergAdjustmentCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLundbergAdjustmentCoefficient

/-- info: 'MathFinLib.numeraireMeasure_isEquivProbMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.numeraireMeasure_isEquivProbMeasure

/-- info: 'MathFinLib.StochasticFubini.stochFubini_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_ito

/-- info: 'MathFinLib.StochasticFubini.stochFubini_exists_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticFubini.stochFubini_exists_versions

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry

/-- info: 'MathFinLib.JumpDiffusionHyp.call_eq_integral_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionHyp.call_eq_integral_bsCallFormula

/-- info: 'MathFinLib.Contracts.value_caplet_black76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_caplet_black76

/-- info: 'MathFinLib.Contracts.pathPV_fixedFlows_zcbPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.pathPV_fixedFlows_zcbPrice

/-- info: 'MathFinLib.binomialPrice_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_replication

/-- info: 'MathFinLib.valueAtRisk_portfolio_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.valueAtRisk_portfolio_gaussian

/-- info: 'MathFinLib.variance_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_le_of_lagrangian_FOC

/-- info: 'MathFinLib.tendsto_oneFactorLossFraction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_oneFactorLossFraction_ae

/-- info: 'MathFinLib.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula

/-- info: 'MathFinLib.integral_discounted_v3PositionValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_discounted_v3PositionValue_le

/-- info: 'MathFinLib.CAPM_from_market_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CAPM_from_market_equilibrium

/-- info: 'MathFinLib.isTangentPortfolioN_and_dotProduct_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isTangentPortfolioN_and_dotProduct_mulVec_le

/-- info: 'MathFinLib.dotProduct_mulVec_minVarWeightTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_minVarWeightTwo_le

/-- info: 'MathFinLib.exists_pos_smul_eq_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_smul_eq_of_stationary

/-- info: 'MathFinLib.exists_isEMM_of_isLocalMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEMM_of_isLocalMaxOn

/-! ## Blueprint landmarks

The landmarks of `docs/blueprint.md` that no section above pins: one `#print axioms` each. -/

/-- info: 'MathFinLib.doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.doob_decomposition

/-- info: 'MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le

/-- info: 'MeasureTheory.Martingale.lintegral_iSup_le_posLog_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Martingale.lintegral_iSup_le_posLog_le

/-- info: 'MeasureTheory.maximal_ineq_Lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.maximal_ineq_Lp

/-- info: 'MathFinLib.martingale_ae_tendsto_and_eLpNorm_two_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_ae_tendsto_and_eLpNorm_two_tendsto

/-- info: 'MathFinLib.LevyCharacterization.isBrownianReal_of_localMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LevyCharacterization.isBrownianReal_of_localMartingale

/-- info: 'MathFinLib.quantile_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantile_gaussianReal

/-- info: 'MathFinLib.IsCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCopula

/-- info: 'MathFinLib.IsCopula.measureReal_Iic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCopula.measureReal_Iic_le

/-- info: 'MathFinLib.kkt_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kkt_sufficient

/-- info: 'MathFinLib.Market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market

/-- info: 'MathFinLib.Market.IsPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure

/-- info: 'MathFinLib.forwardMeasure_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forwardMeasure_price

/-- info: 'MathFinLib.ftap_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ftap_two

/-- info: 'MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM

/-- info: 'MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM

/-- info: 'MathFinLib.encard_support_map_le_of_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.encard_support_map_le_of_existsUnique_isEMM

/-- info: 'MathFinLib.exists_replicatingStrategy_of_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicatingStrategy_of_existsUnique_isEMM

/-- info: 'MathFinLib.IsEMM.exists_gain_of_isCompleteMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.exists_gain_of_isCompleteMarket

/-- info: 'MathFinLib.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim_onGrid

/-- info: 'MathFinLib.mem_extremePoints_iff_dense_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_extremePoints_iff_dense_tradingSpan

/-- info: 'MeasureTheory.existsUnique_issuePrice_iff_mem_closure_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.existsUnique_issuePrice_iff_mem_closure_tradingSpan

/-- info: 'MeasureTheory.Lp.FatouClosure.iff_mem_weakStarClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Lp.FatouClosure.iff_mem_weakStarClosure

/-- info: 'ProbabilityTheory.isLocalMartingale_iff_martingale_exitFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.isLocalMartingale_iff_martingale_exitFamily

/-- info: 'ProbabilityTheory.NoFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.NoFreeLunchVanishingRisk

/-- info: 'ProbabilityTheory.BoundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.BoundedReplication

/-- info: 'ProbabilityTheory.exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk

/-- info: 'ProbabilityTheory.boundedReplication_of_maximal_valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.boundedReplication_of_maximal_valuation

/-- info: 'ProbabilityTheory.existsUnique_equivalent_local_martingale_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.existsUnique_equivalent_local_martingale_iff_boundedReplication

/-- info: 'ProbabilityTheory.existsUnique_trim_localMartingaleLaw_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.existsUnique_trim_localMartingaleLaw_iff_boundedReplication

/-- info: 'MathFinLib.convex_localMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convex_localMartingaleLaws

/-- info: 'MathFinLib.mem_extremePoints_localMartingaleLaws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_extremePoints_localMartingaleLaws_iff

/-- info: 'MathFinLib.isLeast_superhedge_sSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_superhedge_sSup

/-- info: 'MathFinLib.isGreatest_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isGreatest_iff_boundedReplication

/-- info: 'MathFinLib.localMartingaleValues_eq_Ioo_of_not_replicable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleValues_eq_Ioo_of_not_replicable

/-- info: 'MathFinLib.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure

/-- info: 'MathFinLib.Market.existsUnique_pricingLaw_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.existsUnique_pricingLaw_iff_boundedReplication

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_terminalClaim

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_contract

/-- info: 'MathFinLib.Market.exists_priceAt_of_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_priceAt_of_boundedReplication

/-- info: 'ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths

/-- info: 'MathFinLib.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one

/-- info: 'MathFinLib.exists_localMartingaleLaw_with_prices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_localMartingaleLaw_with_prices_iff

/-- info: 'MathFinLib.Market.exists_isPricingMeasure_with_prices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isPricingMeasure_with_prices_iff

/-- info: 'MathFinLib.Market.isLeast_superhedge_sSup_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isLeast_superhedge_sSup_price

/-- info: 'MathFinLib.Market.prices_eq_Ioo_of_not_replicable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.prices_eq_Ioo_of_not_replicable

/-- info: 'MeasureTheory.exists_memLp_withDensity_of_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_memLp_withDensity_of_le_smul

/-- info: 'MeasureTheory.Martingale.of_locally_of_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Martingale.of_locally_of_le_smul

/-- info: 'ProbabilityTheory.IsStableProcessSpace.stopLoss_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsStableProcessSpace.stopLoss_integral_le

/-- info: 'ProbabilityTheory.IsStableProcessSpace.boundedReplication_of_mem_closure_momentSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsStableProcessSpace.boundedReplication_of_mem_closure_momentSpan

/-- info: 'MathFinLib.boundedReplication_of_mem_closure_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.boundedReplication_of_mem_closure_tradingSpan

/-- info: 'MathFinLib.boundedReplication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.boundedReplication_iff_bounded_changes

/-- info: 'MathFinLib.existsUnique_trim_localMartingaleLaw_of_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_localMartingaleLaw_of_bounded_changes

/-- info: 'MathFinLib.existsUnique_localMartingaleLaw_iff_exists_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_localMartingaleLaw_iff_exists_extreme

/-- info: 'MathFinLib.Market.IsPricingMeasure.of_bounded_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.of_bounded_change

/-- info: 'MathFinLib.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes

/-- info: 'MathFinLib.Market.existsUnique_pricingLaw_iff_existsUnique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.existsUnique_pricingLaw_iff_existsUnique_localPricingLaw

/-- info: 'MathFinLib.Market.existsUnique_pricingLaw_iff_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.existsUnique_pricingLaw_iff_replication

/-- info: 'MathFinLib.Market.boundedReplication_iff_pricingMeasures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.boundedReplication_iff_pricingMeasures

/-- info: 'MathFinLib.Market.price_contract_eq_of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_contract_eq_of_trim_eq

/-- info: 'MathFinLib.Contracts.BlackScholes.noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.noFreeLunchVanishingRisk

/-- info: 'MathFinLib.Contracts.BlackScholes.existsUnique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.existsUnique_localPricingLaw

/-- info: 'MathFinLib.Contracts.BlackScholes.existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.existsUnique_pricingLaw

/-- info: 'MathFinLib.Contracts.BlackScholes.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.trim_eq_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_eq_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.boundedReplication_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.boundedReplication_of_measurable

/-- info: 'MathFinLib.Contracts.BlackScholes.not_isCompleteMarket_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.not_isCompleteMarket_onGrid

/-- info: 'MathFinLib.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_withDensity

/-- info: 'MeasureTheory.supermartingale_of_lower_bounded_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.supermartingale_of_lower_bounded_limits

/-- info: 'MeasureTheory.Supermartingale.martingale_of_integral_top_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Supermartingale.martingale_of_integral_top_eq_bot

/-- info: 'ProbabilityTheory.covered_iff_exists_admissibleGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.covered_iff_exists_admissibleGain

/-- info: 'ProbabilityTheory.IsAdmissibleGain.supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsAdmissibleGain.supermartingale

/-- info: 'ProbabilityTheory.IsAdmissibleGain.eq_and_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsAdmissibleGain.eq_and_martingale

/-- info: 'ProbabilityTheory.covered_sub_const_iff_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.covered_sub_const_iff_of_bddBelow

/-- info: 'ProbabilityTheory.exists_admissibleGain_of_maximal_valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.exists_admissibleGain_of_maximal_valuation

/-- info: 'MathFinLib.sum_mem_localMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_mem_localMartingaleLaws

/-- info: 'MathFinLib.bddAbove_localMartingaleValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bddAbove_localMartingaleValues

/-- info: 'MathFinLib.isLeast_superhedge_sSup_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_superhedge_sSup_of_bddBelow

/-- info: 'MathFinLib.exists_superhedge_iff_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_superhedge_iff_integrable

/-- info: 'MathFinLib.Market.priceAt_contract_eq_of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_contract_eq_of_trim_eq

/-- info: 'MathFinLib.Market.IsPricingMeasure.admissibleGain_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.admissibleGain_of_unique

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_contract_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_contract_of_bddBelow

/-- info: 'MathFinLib.Market.IsPricingMeasure.replicates_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.replicates_europeanCall

/-- info: 'MathFinLib.Bachelier.existsUnique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.existsUnique_localPricingLaw

/-- info: 'MathFinLib.Bachelier.existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.existsUnique_pricingLaw

/-- info: 'MathFinLib.Bachelier.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.trim_eq_of_isPricingMeasure

/-- info: 'MathFinLib.Bachelier.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFinLib.Bachelier.boundedReplication_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.boundedReplication_of_measurable

/-- info: 'MathFinLib.Bachelier.exists_admissibleGain_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.exists_admissibleGain_europeanCall

/-- info: 'MathFinLib.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.exists_admissibleGain_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.exists_admissibleGain_europeanCall

/-- info: 'MathFinLib.exists_localMartingaleLaws_of_notMem_closure_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_localMartingaleLaws_of_notMem_closure_tradingSpan

/-- info: 'MathFinLib.mem_closure_tradingSpan_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_closure_tradingSpan_iff_bounded_changes

/-- info: 'MathFinLib.mem_closure_tradingSpan_iff_maximal_valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_closure_tradingSpan_iff_maximal_valuation

/-- info: 'MathFinLib.exists_admissibleGain_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_admissibleGain_iff_bounded_changes

/-- info: 'MathFinLib.isLeast_localMartingaleValues_iff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_localMartingaleValues_iff_singleton

/-- info: 'MathFinLib.sSup_mem_localMartingaleValues_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sSup_mem_localMartingaleValues_iff

/-- info: 'MathFinLib.localMartingaleValues_eq_Ioo_or_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleValues_eq_Ioo_or_Ioc

/-- info: 'MathFinLib.trim_eq_of_martingales_of_continuous_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_martingales_of_continuous_versions

/-- info: 'MathFinLib.trim_eq_of_martingale_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_martingale_of_pricePath

/-- info: 'MathFinLib.pricesGainsAtZero_of_martingale_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pricesGainsAtZero_of_martingale_of_pricePath

/-- info: 'MathFinLib.martingale_iff_pricesGainsAtZero_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_iff_pricesGainsAtZero_of_pricePath

/-- info: 'MathFinLib.Market.trim_eq_of_unique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.trim_eq_of_unique_localPricingLaw

/-- info: 'MathFinLib.pricesGainsAtZero_of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pricesGainsAtZero_of_trim_eq

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice_of_isPricingMeasure

/-- info: 'MathFinLib.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment

/-- info: 'MathFinLib.FilteredIto.exists_integrand_optional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_integrand_optional

/-- info: 'MathFinLib.FilteredIto.exists_bounded_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_bounded_integral

/-- info: 'MathFinLib.LpMulIsometry.exists_mulLI_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LpMulIsometry.exists_mulLI_eq_iff

/-- info: 'MathFinLib.LpMulIsometry.countable_cover_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LpMulIsometry.countable_cover_iff

/-- info: 'MathFinLib.LpMulIsometry.exists_hasSum_mulLI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LpMulIsometry.exists_hasSum_mulLI

/-- info: 'MathFinLib.integral_mul_eventIncrement_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_mul_eventIncrement_eq_zero

/-- info: 'MathFinLib.exists_martingale_laws_of_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_martingale_laws_of_not_covered

/-- info: 'MathFinLib.exists_replicating_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicating_portfolio

/-- info: 'MathFinLib.not_hasSum_of_ae_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_hasSum_of_ae_mul_eq_zero

/-- info: 'MathFinLib.exists_unhedgeable_claim_of_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_unhedgeable_claim_of_not_covered

/-- info: 'MathFinLib.existsUnique_trim_martingaleLaw_iff_countable_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_martingaleLaw_iff_countable_cover

/-- info: 'MathFinLib.existsUnique_trim_martingaleLaw_iff_replicating_portfolios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_martingaleLaw_iff_replicating_portfolios

/-- info: 'MathFinLib.existsUnique_trim_martingaleLaw_iff_nonzero_volatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_martingaleLaw_iff_nonzero_volatility

/-- info: 'MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff

/-- info: 'MeasureTheory.exists_countable_ae_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_countable_ae_cover

/-- info: 'MeasureTheory.exists_measurable_partition_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_measurable_partition_of_cover

/-- info: 'MeasureTheory.Lp.hasSum_of_disjoint_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Lp.hasSum_of_disjoint_cover

/-- info: 'MeasureTheory.exists_tilt_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_tilt_of_orthogonal

/-- info: 'MeasureTheory.exists_martingales_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_martingales_of_orthogonal

/-- info: 'MeasureTheory.Martingale.setIntegral_mul_increment_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Martingale.setIntegral_mul_increment_of_density

/-- info: 'MathFinLib.inner_lpConst_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.inner_lpConst_right

/-- info: 'MathFinLib.exists_itoIntegralCLM_eq_sub_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_itoIntegralCLM_eq_sub_mean

/-- info: 'MathFinLib.coeFn_indicatorLpTwoCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coeFn_indicatorLpTwoCLM

/-- info: 'MathFinLib.LpMulIsometry.exists_countable_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LpMulIsometry.exists_countable_projection

/-- info: 'MathFinLib.brownianPortfolioGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.brownianPortfolioGains

/-- info: 'MathFinLib.mem_brownianPortfolioGains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_brownianPortfolioGains_iff

/-- info: 'MathFinLib.integral_portfolio_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_portfolio_eq_zero

/-- info: 'MathFinLib.exists_portfolio_of_ae_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_portfolio_of_ae_cover

/-- info: 'MathFinLib.inner_portfolio_eq_zero_of_ae_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.inner_portfolio_eq_zero_of_ae_mul_eq_zero

/-- info: 'MathFinLib.exists_bounded_orthogonal_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_bounded_orthogonal_integral

/-- info: 'MathFinLib.exists_brownian_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_brownian_decomposition

/-- info: 'MathFinLib.integral_sq_hedge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sq_hedge_error

/-- info: 'MathFinLib.brownian_hedge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.brownian_hedge_error

/-- info: 'MathFinLib.isVarianceOptimal_brownian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isVarianceOptimal_brownian_iff

/-- info: 'MathFinLib.exists_brownian_variance_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_brownian_variance_optimal

/-- info: 'MathFinLib.integral_eq_of_brownian_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_eq_of_brownian_replication

/-- info: 'MathFinLib.exists_martingale_laws_of_not_replicated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_martingale_laws_of_not_replicated

/-- info: 'MathFinLib.exists_brownian_replication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_brownian_replication_iff_bounded_changes

/-- info: 'MathFinLib.inner_portfolio_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.inner_portfolio_eq_zero

/-- info: 'MathFinLib.exists_countable_hedge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_countable_hedge_error

/-- info: 'MathFinLib.exists_brownian_price_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_brownian_price_shift

/-- info: 'MathFinLib.brownian_price_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.brownian_price_error_le

/-- info: 'MathFinLib.exists_varianceOptimal_isLeast_brownian_price_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_varianceOptimal_isLeast_brownian_price_bound

/-- info: 'MathFinLib.FilteredIto.trimMeasureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.trimMeasureT

/-- info: 'MathFinLib.PricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PricesGainsAtZero

/-- info: 'ProbabilityTheory.IsAdmissibleGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsAdmissibleGain

/-- info: 'MathFinLib.Market.continuousGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.continuousGains

/-- info: 'MathFinLib.bachelier_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bachelier_call_formula

/-- info: 'MathFinLib.Dupire.breedenLitzenberger_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Dupire.breedenLitzenberger_weak

/-- info: 'MathFinLib.kmvPD_eq_one_sub_survival_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kmvPD_eq_one_sub_survival_probability

/-- info: 'MathFinLib.Cox.cox_survival_timeVarying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_survival_timeVarying

/-- info: 'MathFinLib.Cox.cox_mixingSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_mixingSurvival_ge_meanIntensitySurvival

/-- info: 'MathFinLib.Cox.cox_mixingSurvival_gt_or_intensityConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_mixingSurvival_gt_or_intensityConst

/-- info: 'MathFinLib.Cox.cox_mixedSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cox_mixedSurvival_ge_meanIntensitySurvival

/-- info: 'MathFinLib.sum_componentVaR_eq_valueAtRisk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_componentVaR_eq_valueAtRisk_sub

/-- info: 'MathFinLib.not_isElicitable_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_isElicitable_expectedShortfall

/-- info: 'MathFinLib.CVA.potentialFutureExposure_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CVA.potentialFutureExposure_gaussian

/-- info: 'MathFinLib.prefersEU_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prefersEU_independence

/-- info: 'MathFinLib.vnm_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vnm_representation

/-- info: 'ProbabilityTheory.IsBrownianReal.reflection_principle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.reflection_principle

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.strong_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.strong_markov

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log

/-- info: 'ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log_nhdsGT_zero

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq

/-- info: 'MathFinLib.measure_inter_hittingAfter_Ici_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_inter_hittingAfter_Ici_add_le

/-- info: 'MeasureTheory.Martingale.integral_stoppedValue_of_uniformIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Martingale.integral_stoppedValue_of_uniformIntegrable

/-- info: 'ProbabilityTheory.IsBrownianReal.measureReal_exists_le_before_hittingAfter_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.measureReal_exists_le_before_hittingAfter_Ici

/-- info: 'ProbabilityTheory.IsBrownianReal.integral_exitTime_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.integral_exitTime_Ioo

/-- info: 'ProbabilityTheory.IsBrownianReal.reflection_inter_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.reflection_inter_lt

/-- info: 'ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge

/-- info: 'MathFinLib.Contracts.BlackScholes.measure_exists_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.measure_exists_drift_le

/-- info: 'MathFinLib.Contracts.BlackScholes.measure_exists_drift_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.measure_exists_drift_lt

/-- info: 'MathFinLib.prob_exists_pathAssets_le_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_exists_pathAssets_le_eq_blackCoxPD

/-- info: 'MathFinLib.prob_exists_pathAssets_lt_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_exists_pathAssets_lt_eq_blackCoxPD

/-- info: 'MathFinLib.prob_exists_isLiquidatable_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_exists_isLiquidatable_eq_blackCoxPD

/-- info: 'MathFinLib.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD

/-- info: 'ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici

/-- info: 'MathFinLib.expectedUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility

/-- info: 'MathFinLib.kelly_n_periods_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kelly_n_periods_deriv_at_kelly

/-- info: 'MathFinLib.not_exists_isCoherentRiskMeasure_log_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_exists_isCoherentRiskMeasure_log_acceptance

/-- info: 'MathFinLib.isCoherentRiskMeasure_distortionRisk_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCoherentRiskMeasure_distortionRisk_wangTransform

/-- info: 'MathFinLib.certaintyEquivalent_caraUtility_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.certaintyEquivalent_caraUtility_gaussianReal

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualCanonicalContactRule_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualCanonicalContactRule_optimal

/-- info: 'MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite

/-- info: 'MathFinLib.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_zero

/-- info: 'MathFinLib.hasDerivAt_deriv_marketPrice_S' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_marketPrice_S

/-- info: 'MathFinLib.bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsCallPrice

/-- info: 'MathFinLib.hasDerivAt_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsCallPrice_S

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge

/-- info: 'MathFinLib.exists_rectIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_rectIntegrand

/-- info: 'MathFinLib.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFinLib.Market.isPricingMeasure_oneDate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isPricingMeasure_oneDate

/-- info: 'MathFinLib.JumpDiffusion.isPricingMeasure_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.isPricingMeasure_esscher

/-- info: 'MathFinLib.JumpDiffusion.price_europeanCall_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.price_europeanCall_esscher

/-- info: 'MathFinLib.JumpDiffusion.exists_isPricingMeasure_price_call_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusion.exists_isPricingMeasure_price_call_ne

/-- info: 'MathFinLib.lifeAnnuityDue_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lifeAnnuityDue_eq_value

/-- info: 'MathFinLib.wholeLife_epv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.wholeLife_epv_eq

/-- info: 'MathFinLib.hasDerivAt_thieleReserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_thieleReserve

/-- info: 'MathFinLib.esscherPremium_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.esscherPremium_eq_price

/-- info: 'MathFinLib.isPricingMeasure_insuredMarket_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_insuredMarket_tilted

/-- info: 'MathFinLib.Execution.isPricingMeasure_toMarket_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.isPricingMeasure_toMarket_condExp

/-- info: 'MathFinLib.isCopula_gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCopula_gaussianFactorCopula

/-- info: 'MathFinLib.tendsto_bivariateNormalCDF_diag_div_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bivariateNormalCDF_diag_div_Phi

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_lowerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_lowerTail

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_upperTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_upperTail

/-- info: 'MathFinLib.continuousOn_gaussianFactorCopula_real_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.continuousOn_gaussianFactorCopula_real_Iic

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_real_Iic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_real_Iic_zero

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_real_Iic_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_real_Iic_one

/-- info: 'MathFinLib.tendsto_gaussianFactorCopula_real_Iic_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_gaussianFactorCopula_real_Iic_neg_one

/-- info: 'MathFinLib.studentTPair_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTPair_eq_map

/-- info: 'MathFinLib.isCopula_studentTCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCopula_studentTCopula

/-- info: 'MathFinLib.studentTCopula_real_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTCopula_real_Iic

/-- info: 'MathFinLib.studentTCopula_map_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTCopula_map_one_sub

/-- info: 'MathFinLib.tendsto_studentTPair_corner_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_studentTPair_corner_div

/-- info: 'MathFinLib.tendsto_studentTCopula_lowerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_studentTCopula_lowerTail

/-- info: 'MathFinLib.tendsto_studentTCopula_upperTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_studentTCopula_upperTail

/-- info: 'MathFinLib.studentTTailDependence_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.studentTTailDependence_pos

/-- info: 'MathFinLib.ext_of_isGaussian_of_covariance_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ext_of_isGaussian_of_covariance_eval

/-- info: 'MathFinLib.eq_map_gaussianFactorVec_of_equicorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_map_gaussianFactorVec_of_equicorrelated

/-- info: 'MathFinLib.copulaOf_eq_gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.copulaOf_eq_gaussianFactorCopula

/-- info: 'MathFinLib.liDefaultTime_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.liDefaultTime_le_iff

/-- info: 'MathFinLib.measure_lt_liDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_lt_liDefaultTime

/-- info: 'MathFinLib.measure_lt_liDefaultTime_gaussianFactorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_lt_liDefaultTime_gaussianFactorVec

/-- info: 'MathFinLib.copulaOf_liDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.copulaOf_liDefaultTime

/-- info: 'MathFinLib.measureReal_liDefaultTime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_liDefaultTime_le

/-- info: 'MathFinLib.DeFi.sqrtObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.sqrtObs

/-- info: 'MathFinLib.DeFi.constantProductPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.constantProductPayoff

/-- info: 'MathFinLib.DeFi.lpPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.lpPayoff

/-- info: 'MathFinLib.Contracts.trancheLossPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.trancheLossPayoff

/-- info: 'MathFinLib.Contracts.trancheLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.trancheLeg

/-- info: 'MathFinLib.capm_of_affine_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_of_affine_discountFactor

/-- info: 'MathFinLib.abs_sharpeRatio_le_of_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_sharpeRatio_le_of_discountFactor

/-- info: 'MathFinLib.Market.IsPricingMeasure.abs_sharpeRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.abs_sharpeRatio_le

/-- info: 'MathFinLib.Market.IsPricingMeasure.capm_of_affine_sdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.capm_of_affine_sdf

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_sdf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_sdf_pos

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_eq_expectation_add_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_eq_expectation_add_cov

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov_of_marginalUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_div_sdf_eq_expectation_add_cov_of_marginalUtility

/-- info: 'MathFinLib.exists_premia_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_premia_of_isPricingMeasure

/-- info: 'MathFinLib.exists_premia_of_exactFactorNoArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_premia_of_exactFactorNoArbitrage

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary

/-- info: 'MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal

/-- info: 'MathFinLib.expectedUtility_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedUtility_eq_integral

/-- info: 'MathFinLib.sum_mul_eq_capital_of_mem_wealthsFromGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_mul_eq_capital_of_mem_wealthsFromGains

/-- info: 'MathFinLib.isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.eq_of_isMaxOn_expectedUtility' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_of_isMaxOn_expectedUtility

/-- info: 'MathFinLib.isLeast_expectedUtility_affine_bounds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_expectedUtility_affine_bounds

/-- info: 'MathFinLib.exists_isMaxOn_expectedUtility_of_tendsto_atBot' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_expectedUtility_of_tendsto_atBot

/-- info: 'MathFinLib.exists_isMaxOn_expectedUtility_of_infinite_slope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_expectedUtility_of_infinite_slope

/-- info: 'MathFinLib.exists_isMaxOn_expectedUtility_of_inada' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_expectedUtility_of_inada

/-- info: 'MathFinLib.exists_isMaxOn_sqrtUtility' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMaxOn_sqrtUtility

/-- info: 'MathFinLib.existsUnique_isMaxOn_logUtility' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isMaxOn_logUtility

/-- info: 'MathFinLib.isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.sum_div_logOptimal_eq_capital_div' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_div_logOptimal_eq_capital_div

/-- info: 'MathFinLib.isMaxOn_logUtility_of_complete' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMaxOn_logUtility_of_complete

/-- info: 'MathFinLib.mem_wealthsFromGains_excessPayoffs_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_wealthsFromGains_excessPayoffs_iff

/-- info: 'MathFinLib.existsUnique_logOptimal_portfolioPayoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_logOptimal_portfolioPayoff

/-- info: 'MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_isMaxOn_logUtility' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.sdf_eq_div_of_isMaxOn_logUtility

/-- info: 'MathFinLib.exists_isEMM_of_dynamicLogOptimal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEMM_of_dynamicLogOptimal

/-- info: 'MathFinLib.noArbitrage_iff_existsUnique_dynamicLogOptimal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_iff_existsUnique_dynamicLogOptimal

/-- info: 'MathFinLib.martingale_div_dynamicLogOptimal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_div_dynamicLogOptimal

/-- info: 'MathFinLib.FilteredIto.isStochasticIntegral_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isStochasticIntegral_stopped

/-- info: 'MathFinLib.FilteredIto.ito_formula_stochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_stochasticIntegral

/-- info: 'MathFinLib.Heston.globalAffineTransform_eq_hestonTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.globalAffineTransform_eq_hestonTransform

/-- info: 'MathFinLib.Bates.exp_compensatedJumpLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bates.exp_compensatedJumpLaw

/-- info: 'MathFinLib.StochasticIntegralCharacterisation.General.isStochasticIntegral_of_predictable_versions' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticIntegralCharacterisation.General.isStochasticIntegral_of_predictable_versions

/-! ## Portfolio choice and Gaussian risk -/

/-- info: 'MathFinLib.variance_equal_weights_of_uncorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_equal_weights_of_uncorrelated

/-- info: 'MathFinLib.equicorrelationMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.equicorrelationMatrix

/-- info: 'MathFinLib.posSemidef_equicorrelationMatrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.posSemidef_equicorrelationMatrix_iff

/-- info: 'MathFinLib.indexVar_equicorrelation_flat_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indexVar_equicorrelation_flat_weights

/-- info: 'MathFinLib.isRiskParity_riskParityWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isRiskParity_riskParityWeightTwo

/-- info: 'MathFinLib.isMinOn_expectedShortfall_iff_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_expectedShortfall_iff_lagrangian_FOC

/-- info: 'MathFinLib.expectedShortfall_portfolio_le_of_kkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedShortfall_portfolio_le_of_kkt

/-- info: 'MathFinLib.mul_le_dotProduct_mulVec_equicorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mul_le_dotProduct_mulVec_equicorrelated

/-- info: 'MathFinLib.isMinOn_expectedShortfall_equal_weight_equicorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_expectedShortfall_equal_weight_equicorrelated

/-- info: 'MathFinLib.isMinOn_expectedShortfall_hedged_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_expectedShortfall_hedged_beta

/-- info: 'MathFinLib.hasFDerivAt_valueAtRisk_portfolio_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasFDerivAt_valueAtRisk_portfolio_gaussian

/-- info: 'MathFinLib.isRiskParity_iff_componentVaR_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isRiskParity_iff_componentVaR_eq

/-! ## Proportional transaction costs and shadow prices -/

/-- info: 'MathFinLib.ProportionalCostMarket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ProportionalCostMarket

/-- info: 'MathFinLib.costIntegral_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.costIntegral_const

/-- info: 'MathFinLib.costIntegral_indicator_Ici' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.costIntegral_indicator_Ici

/-- info: 'MathFinLib.costIntegral_indicator_Ioi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.costIntegral_indicator_Ioi

/-- info: 'MathFinLib.exists_pos_supporting_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_supporting_price

/-- info: 'MathFinLib.IsOptimalPlan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsOptimalPlan

/-- info: 'MathFinLib.exists_shadowPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_shadowPrice

/-- info: 'MathFinLib.exists_shadowPrice_of_qualification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_shadowPrice_of_qualification

/-- info: 'MathFinLib.exists_shadowPrice_of_domain_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_shadowPrice_of_domain_eq_univ

/-- info: 'MathFinLib.ShadowPriceCounterexample.not_exists_shadowPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ShadowPriceCounterexample.not_exists_shadowPrice

/-- info: 'MathFinLib.ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ProportionalCostMarket.IsSelfFinancing.budget_of_mem_spread

/-- info: 'MathFinLib.costIntegral_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.costIntegral_mono

/-- info: 'MathFinLib.DeFi.price_lpPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_lpPayoff

/-- info: 'MathFinLib.Contracts.value_trancheLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_trancheLeg

/-- info: 'MathFinLib.Contracts.map_eq_of_trancheLeg_values_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.map_eq_of_trancheLeg_values_eq

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_le_americanPutValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_le_americanPutValue

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money

/-- info: 'MathFinLib.americanPrice_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.americanPrice_eq_snellEnvelope

/-- info: 'MathFinLib.binomialPrice_lt_americanPrice_put_of_deep_in_the_money' depends on axioms: [propext,
  Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_lt_americanPrice_put_of_deep_in_the_money

/-- info: 'MathFinLib.binomialPrice_lt_americanPrice_put_of_immediate_exercise_gt_continuation' depends on axioms: [propext,
  Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialPrice_lt_americanPrice_put_of_immediate_exercise_gt_continuation

/-- info: 'MathFinLib.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation' depends on axioms: [propext,
  Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation

/-- info: 'MathFinLib.Rates.isPricingMeasure_deterministicMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.isPricingMeasure_deterministicMarket

/-- info: 'MathFinLib.Rates.isPricingMeasure_vasicekMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.isPricingMeasure_vasicekMarket

/-- info: 'MathFinLib.Rates.bondPortfolioValue_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.bondPortfolioValue_eq_price

/-- info: 'MathFinLib.Contracts.Merton.merton_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.merton_market

/-- info: 'MathFinLib.Bachelier.price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.price_europeanCall

/-- info: 'MathFinLib.Bachelier.superReplicationPrice_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.superReplicationPrice_europeanCall

/-- info: 'MathFinLib.Contracts.BlackScholes.pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.pathAssets

/-- info: 'MathFinLib.Market.superReplicationPrice_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superReplicationPrice_eq_price

/-- info: 'MathFinLib.Market.IsPricingMeasure.isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.isNormalizedCallPrice

/-- info: 'MathFinLib.exists_market_of_isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_market_of_isNormalizedCallPrice

/-- info: 'MathFinLib.exists_market_of_isArbitrageFreeQuotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_market_of_isArbitrageFreeQuotes

/-- info: 'MathFinLib.CubicSpline.exists_unique_natural_spline_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CubicSpline.exists_unique_natural_spline_moments

/-- info: 'MathFinLib.sabrATMVol_bsCallFormula_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_bsCallFormula_delta_chainRule

/-- info: 'MathFinLib.sabrATMVol_bsCallFormula_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrATMVol_bsCallFormula_vega_chainRule

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula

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

/-- info: 'MathFinLib.sabrImpliedVol_bsCallFormula_price_tendsto_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrImpliedVol_bsCallFormula_price_tendsto_atm

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue

/-- info: 'MathFinLib.SVI.butterflyFreeFormula_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.butterflyFreeFormula_of_isPricingMeasure

/-- info: 'MathFinLib.SVI.exists_market_of_butterflyFreeFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_of_butterflyFreeFormula

/-- info: 'MathFinLib.SVI.exists_market_of_naturalVarianceGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_of_naturalVarianceGate

/-- info: 'MathFinLib.SVI.exists_market_of_jwFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.exists_market_of_jwFix

/-- info: 'MathFinLib.SVI.naturalOfRaw_rawOfNatural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.naturalOfRaw_rawOfNatural

/-- info: 'MathFinLib.SVI.rawOfNatural_naturalOfRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.rawOfNatural_naturalOfRaw

/-- info: 'MathFinLib.SVI.variance_rawOfJWFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.variance_rawOfJWFix

/-- info: 'MathFinLib.SVI.jwOfRaw_rawOfJWFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.jwOfRaw_rawOfJWFix

/-! ### The market FTAP and finite-grid superhedging -/

/-- info: 'MathFinLib.Market.superhedgingPrice_isLUB_price_onGrid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superhedgingPrice_isLUB_price_onGrid

/-- info: 'MathFinLib.Market.superPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superPrice

/-- info: 'MathFinLib.Market.superPrice_onGrid_eq_superhedgingPrice' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superPrice_onGrid_eq_superhedgingPrice

/-- info: 'MathFinLib.superhedgingPriceForGains_isLUB' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.superhedgingPriceForGains_isLUB

/-- info: 'MathFinLib.dynamicSuperhedgingPrice_isLUB_martingale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dynamicSuperhedgingPrice_isLUB_martingale

/-- info: 'MathFinLib.dynamicSuperhedgingPrice_isLUB_emmPriceRange' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dynamicSuperhedgingPrice_isLUB_emmPriceRange

/-- info: 'MathFinLib.exists_dynamicSuperhedge_at_price' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_dynamicSuperhedge_at_price

/-- info: 'MathFinLib.Market.superPrice_onGrid_eq_dynamicSuperhedgingPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superPrice_onGrid_eq_dynamicSuperhedgingPrice

/-- info: 'MathFinLib.exists_optionalDecomposition' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_optionalDecomposition

/-- info: 'MathFinLib.Market.superPrice_eq_superReplicationPrice' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.superPrice_eq_superReplicationPrice

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_pay_eq_superhedgingPrice' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_pay_eq_superhedgingPrice

/-- info: 'MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.noArbitrage_iff_exists_isPricingMeasure

/-! ### Lattice, put-by-parity, VaR and spectral bridges (the lattice review, 2026-11-12) -/

/-- info: 'MathFinLib.isPricingMeasure_trinomialLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_trinomialLaw

/-- info: 'MathFinLib.trinomial_exp_moment_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomial_exp_moment_of_isPricingMeasure

/-- info: 'MathFinLib.integral_trinomialNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_trinomialNodes

/-- info: 'MathFinLib.willowScaled_secondMoment_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowScaled_secondMoment_eq_integral_sq

/-- info: 'MathFinLib.willowScaled_crossMoment_eq_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.willowScaled_crossMoment_eq_integral_mul

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure

/-- info: 'MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.clHistoricalVaR_eq_valueAtRisk

/-- info: 'MathFinLib.sum_eigenvalues_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sum_eigenvalues_eq_card

/-- info: 'MathFinLib.average_eigenvalue_mem_Icc_mpEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.average_eigenvalue_mem_Icc_mpEdges

/-- info: 'MathFinLib.snellEnvelope_optimalStopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope_optimalStopping

/-- info: 'MathFinLib.binomial_upAndIn_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomial_upAndIn_reflection

/-- info: 'MathFinLib.Market.americanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.americanPrice

/-- info: 'MathFinLib.Contracts.Binomial.americanPrice_market_coinFlipMeasure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.americanPrice_market_coinFlipMeasure

/-- info: 'MathFinLib.Contracts.Binomial.americanPrice_market_europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.americanPrice_market_europeanPutPayoff

/-- info: 'MathFinLib.Contracts.Binomial.americanPrice_eq_of_isPricingMeasure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.americanPrice_eq_of_isPricingMeasure

/-- info: 'MathFinLib.tendstoUniformly_walkStoppingValue_stoppingValue' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUniformly_walkStoppingValue_stoppingValue

/-- info: 'MathFinLib.tendstoUniformlyOn_crr_americanPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUniformlyOn_crr_americanPrice

/-- info: 'MathFinLib.Contracts.tendsto_americanPrice_crrMarket' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_americanPrice_crrMarket

/-- info: 'MathFinLib.Contracts.tendsto_americanPrice_crrMarket_europeanPutPayoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_americanPrice_crrMarket_europeanPutPayoff

/-- info: 'MathFinLib.Contracts.tendsto_americanPrice_sub_price_crrMarket_put' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.tendsto_americanPrice_sub_price_crrMarket_put

/-- info: 'MathFinLib.IsExerciseSuperhedge.initialSnellValue_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsExerciseSuperhedge.initialSnellValue_le

/-- info: 'MathFinLib.bermudanPrice_hedgeWithConsumption' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice_hedgeWithConsumption

/-- info: 'MathFinLib.bermudanPrice_isLeast_exerciseSuperhedge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bermudanPrice_isLeast_exerciseSuperhedge

/-- info: 'MathFinLib.Contracts.Binomial.americanPrice_isLeast_exerciseSuperhedge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.americanPrice_isLeast_exerciseSuperhedge

/-- info: 'MathFinLib.Contracts.Binomial.price_upAndIn_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.price_upAndIn_market

/-- info: 'MathFinLib.Contracts.BlackScholes.americanPrice_eq_stoppingValue_of_isPricingMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.americanPrice_eq_stoppingValue_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff

/-- info: 'MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall

/-- info: 'MathFinLib.Rates.vasicekMarket_price_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.vasicekMarket_price_solves_pde

/-- info: 'MathFinLib.Rates.vasicekBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.vasicekBondPrice_solves_pde

/-- info: 'MathFinLib.Rates.price_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_immunization_first_order

/-- info: 'MathFinLib.Rates.sum_deriv_keyRate_eq_deriv_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.sum_deriv_keyRate_eq_deriv_price

/-- info: 'MathFinLib.kellyGrowth_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyGrowth_deriv_at_kelly

/-- info: 'MathFinLib.kellyMarket_numeraire_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kellyMarket_numeraire_portfolio

/-- info: 'MathFinLib.Execution.gmQuote_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.gmQuote_isPricingMeasure

/-- info: 'MathFinLib.condDefault_eq_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condDefault_eq_oneFactorPD

/-- info: 'MathFinLib.kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kmvPD

/-- info: 'MathFinLib.Heston.hestonTransform_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTransform_pde

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_eq_carrMadan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_eq_carrMadan

/-- info: 'MathFinLib.Market.dupire_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.dupire_price_europeanCall

/-- info: 'MathFinLib.Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime

/-- info: 'MathFinLib.riskContribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.riskContribution

/-- info: 'MathFinLib.DeFi.v3PositionValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFinLib.marshallOlkin_firstToDefault_survivalFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.marshallOlkin_firstToDefault_survivalFunction

/-- info: 'MathFinLib.covariance_eq_integral_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_eq_integral_copulaOf

/-- info: 'MathFinLib.snellEnvelope_doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.snellEnvelope_doob_decomposition

/-- info: 'MathFinLib.predictablePart_scheduledSnell_antitone' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablePart_scheduledSnell_antitone

/-- info: 'MathFinLib.predictablePart_eq_zero_through_snellContactOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablePart_eq_zero_through_snellContactOn

/-- info: 'MathFinLib.IsEMM.exists_snellHedge_of_isCompleteMarket' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.exists_snellHedge_of_isCompleteMarket

/-- info: 'MathFinLib.IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket

/-- info: 'MathFinLib.condExp_stoppedValue_le_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_stoppedValue_le_snellEnvelope

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid

/-- info: 'MathFinLib.coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coinFlipMeasure

/-- info: 'MathFinLib.coinFlipMeasure_eq_markovPathMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.coinFlipMeasure_eq_markovPathMeasure

/-- info: 'MathFinLib.market_covered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_covered_interest_parity

/-- info: 'MathFinLib.market_fx_drift_eq_rate_differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_fx_drift_eq_rate_differential

/-- info: 'MathFinLib.market_fx_expected_terminal_eq_fxForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_fx_expected_terminal_eq_fxForward

/-- info: 'MathFinLib.Heston.hestonTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonTransform

/-- info: 'MathFinLib.Heston.tendsto_hestonTransform_smallVolOfVol_marketPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.tendsto_hestonTransform_smallVolOfVol_marketPrice

/-- info: 'MathFinLib.DeFi.price_constantProductPayoff_le_hodl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_constantProductPayoff_le_hodl

/-- info: 'MathFinLib.Execution.gmQuote_one_ae_eq_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.gmQuote_one_ae_eq_quote

/-- info: 'MathFinLib.kyleMarket_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleMarket_isPricingMeasure

/-- info: 'MathFinLib.kyleMarketEfficiency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleMarketEfficiency

/-- info: 'MathFinLib.existsKyleEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsKyleEquilibrium

/-- info: 'MathFinLib.kyleEquilibrium_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_exists

/-- info: 'MathFinLib.kyleEquilibrium_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_unique

/-- info: 'MathFinLib.kyleEquilibrium_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_iff

/-- info: 'MathFinLib.kyleEquilibriumCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibriumCoefficients

/-- info: 'MathFinLib.kylePrice_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kylePrice_adapted

/-- info: 'MathFinLib.kyleFlow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleFlow_apply

/-- info: 'MathFinLib.kyleMaxCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleMaxCoefficients

/-- info: 'MathFinLib.measurable_kyleFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measurable_kyleFlow

/-- info: 'MathFinLib.kyleProfit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleProfit_integral

/-- info: 'MathFinLib.kyleEquilibriumCoefficients_of_profit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibriumCoefficients_of_profit

/-- info: 'MathFinLib.buhlmann_mse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.buhlmann_mse_le

/-- info: 'MathFinLib.IsMackRow.isEMM_chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMackRow.isEMM_chainPrediction

/-- info: 'MathFinLib.chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.chainPrediction

/-! ### Martingale duality of the Snell envelope (2026-12-02) -/

/-- info: 'MathFinLib.stoppingValue_le_integral_sup_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stoppingValue_le_integral_sup_sub

/-- info: 'MathFinLib.isLeast_integral_sup_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_integral_sup_sub

/-! ## The Ho–Lee bond price, continued — the zero-drift identification and the bridge

`HoLeeBondPrice.lean`: at zero drift the Ho–Lee price is the driftless price of
`VasicekZeroMeanReversionLimit.lean`; and the Vasicek closed form at long-run level `θ/κ`
tends to the constant-drift Ho–Lee price as `κ → 0⁺` (the drift survives vanishing mean
reversion; substituting `κ = 0` in the level-rescaled form gives the junk value `1`, not the
limit). -/

/-- info: 'MathFinLib.HoLee.bondPrice_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HoLee.bondPrice_zero_drift

/-- info: 'MathFinLib.HoLee.tendsto_vasicekBondPrice_hoLee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HoLee.tendsto_vasicekBondPrice_hoLee

/-! ### Two-date competitive storage (2026-12-25)

The storage equilibrium exists and is unique, its convenience yield is `convenienceYield`, its spot
is `storageSpotPrice` at the inventory held, and its forward falls as supply rises once there is
inventory. -/

/-- info: 'MathFinLib.CompetitiveStorage.existsUnique_isEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.existsUnique_isEquilibrium

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.yield_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.yield_eq

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.eq_zero_iff

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.spot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.spot_eq

/-- info: 'MathFinLib.CompetitiveStorage.IsEquilibrium.forward_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.IsEquilibrium.forward_lt

/-- info: 'MathFinLib.CompetitiveStorage.existsUnique_isEquilibrium_isoelastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CompetitiveStorage.existsUnique_isEquilibrium_isoelastic

/-! ### Contango, backwardation and basis convergence (2026-11-23)

The commodity reading of the covered-parity forward `fxForward S r δ T = S·e^{(r−δ)T}`
(convenience yield in the foreign-rate slot) for spot `S > 0` and maturity `T > 0`: the sign
structure of the carry differential — contango iff `δ < r`, backwardation iff `r < δ`, the
forward meets the spot iff `r = δ` — the term-structure trichotomy (strictly increasing iff
`δ < r`, strictly decreasing iff `r < δ`, flat iff `r = δ`), and the spot-minus-forward basis
`S − F(T)` vanishing at `T = 0` and converging to `0` as `T → 0⁺`. Pure `Real.exp`
monotonicity on the forward curve that `covered_interest_parity` derives from no-arbitrage
and `uncovered_interest_parity` from the risk-neutral expectation. -/

/-- info: 'MathFinLib.fxForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward

/-- info: 'MathFinLib.fxForward_eq_spot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_eq_spot_iff

/-- info: 'MathFinLib.fxForward_contango_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_contango_iff

/-- info: 'MathFinLib.fxForward_backwardation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_backwardation_iff

/-- info: 'MathFinLib.fxForward_strictMono_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_strictMono_iff

/-- info: 'MathFinLib.fxForward_strictAnti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_strictAnti_iff

/-- info: 'MathFinLib.fxForward_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_const_iff

/-- info: 'MathFinLib.fxForward_basis_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_basis_zero

/-- info: 'MathFinLib.fxForward_basis_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_basis_tendsto_zero

/-! ### The cost-of-carry remainders (2026-12-19)

The statements Hull keeps beside the forward formula, on the same `fxForward S r δ T`:
the consumption-asset bound `F ≤ S₀e^{(r+u)T}` and its present-value form
`F ≤ (S₀+U)e^{rT}`, the expected-spot identity `fxForward S₀ r (r−k) T = E[S_T]` with the
three systematic-risk cases of Hull eq. 5.20, and the hedge decomposition `net = F₁ + b`
over the second-maturity forward `fxForward S₁ r δ (T − t₁)`. -/

/-- info: 'MathFinLib.consumptionForwardBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.consumptionForwardBound

/-- info: 'MathFinLib.consumptionForwardBound_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.consumptionForwardBound_additive

/-- info: 'MathFinLib.expectedSpot_eq_carryForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_eq_carryForward

/-- info: 'MathFinLib.expectedSpot_lt_fxForward_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_lt_fxForward_iff

/-- info: 'MathFinLib.fxForward_lt_expectedSpot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxForward_lt_expectedSpot_iff

/-- info: 'MathFinLib.expectedSpot_eq_fxForward_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_eq_fxForward_iff

/-- info: 'MathFinLib.hedgeNetReceived_eq_lockedIn_add_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeNetReceived_eq_lockedIn_add_basis

/-- info: 'MathFinLib.hedgeNetPaid_eq_lockedIn_add_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeNetPaid_eq_lockedIn_add_basis

/-! ### Constant-mean AMM: the Balancer invariant and spot price (2026-11-23) -/

/-- info: 'MathFinLib.DeFi.swap_preserves_constantMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.swap_preserves_constantMean

/-- info: 'MathFinLib.DeFi.hasDerivAt_swapOut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.hasDerivAt_swapOut_zero

/-- info: 'MathFinLib.DeFi.constantMeanInvariant_two_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.constantMeanInvariant_two_sq_eq

/-- info: 'MathFinLib.DeFi.spotPrice_two_eq_internalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.spotPrice_two_eq_internalPrice

/-- info: 'MathFinLib.DeFi.swapOut_two_eq_swapOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.swapOut_two_eq_swapOutput

/-- info: 'MathFinLib.DeFi.swapOut_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.swapOut_pos

/-- info: 'MathFinLib.DeFi.swapOut_lt_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.swapOut_lt_reserve

/-! ### The StableSwap invariant: unique positive total and its two limits (2026-12-25) -/

/-- info: 'MathFinLib.DeFi.stableswap_zero_root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_zero_root_eq

/-- info: 'MathFinLib.DeFi.stableswap_root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_root_unique

/-- info: 'MathFinLib.DeFi.stableswap_root_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_root_exists

/-- info: 'MathFinLib.DeFi.stableswap_two_zero_eq_constantMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_two_zero_eq_constantMean

/-- info: 'MathFinLib.DeFi.stableswap_two_zero_swap_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_two_zero_swap_preserves

/-- info: 'MathFinLib.DeFi.stableswap_root_mem_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFinLib.DeFi.stableswap_root_mem_limits

/-- info: 'MathFinLib.DeFi.stableswap_sum_deviation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_sum_deviation

/-- info: 'MathFinLib.DeFi.stableswap_sum_deviation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswap_sum_deviation_le

/-! ### Constant-mean LP position, priced (2026-11-25) -/

/-- info: 'MathFinLib.DeFi.eval_constantMeanPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.eval_constantMeanPayoff

/-- info: 'MathFinLib.DeFi.eval_constantMeanPayoff_eq_reserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.eval_constantMeanPayoff_eq_reserves

/-- info: 'MathFinLib.DeFi.price_constantMeanPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_constantMeanPayoff

/-- info: 'MathFinLib.DeFi.price_constantMeanPayoff_eq_hodl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_constantMeanPayoff_eq_hodl

/-- info: 'MathFinLib.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff

/-! ### Implied volatility at large strikes and Piterbarg's conjecture (2026-11-26) -/

/-- info: 'MathFinLib.expMomentIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expMomentIndex

/-- info: 'MathFinLib.Market.limsup_impliedVol_eq_piterbargValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.limsup_impliedVol_eq_piterbargValue

/-- info: 'MathFinLib.Market.piterbargFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.piterbargFormula_iff

/-- info: 'MathFinLib.Market.piterbargFormula_of_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.piterbargFormula_of_hasNoSharpRises

/-- info: 'MathFinLib.forall_piterbargFormula_iff_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_piterbargFormula_iff_hasNoSharpRises

/-- info: 'MathFinLib.exists_not_piterbargFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_not_piterbargFormula

/-- info: 'MathFinLib.Market.isPricingMeasure_revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isPricingMeasure_revealed

/-- info: 'MathFinLib.Market.exists_isStockPriceModel_map_asset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isStockPriceModel_map_asset_eq

/-- info: 'MathFinLib.Market.IsStockPriceModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsStockPriceModel

/-! ### Loss-versus-rebalancing (2026-11-27) -/

/-- info: 'MathFinLib.DeFi.isRebalancingValue_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.isRebalancingValue_iff

/-- info: 'MathFinLib.DeFi.IsRebalancingValue.sub_poolValue_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.IsRebalancingValue.sub_poolValue_eq

/-- info: 'MathFinLib.DeFi.IsRebalancingValue.poolValue_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.IsRebalancingValue.poolValue_le

/-- info: 'MathFinLib.DeFi.IsRebalancingValue.sub_cpPoolValue_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.IsRebalancingValue.sub_cpPoolValue_eq

/-- info: 'MathFinLib.DeFi.cpPoolValue_eq_lpPortfolioValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.cpPoolValue_eq_lpPortfolioValue

/-- info: 'MathFinLib.DeFi.cpPoolHedge_eq_reservesX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.cpPoolHedge_eq_reservesX

/-- info: 'MathFinLib.FiniteMarkov.IsStationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.IsStationary

/-- info: 'MathFinLib.FiniteMarkov.tendsto_chainLaw_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.tendsto_chainLaw_visit

/-- info: 'MathFinLib.contDoleansExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.contDoleansExp

/-- info: 'MathFinLib.Heston.hestonA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.hestonA

/-! ## Recovery conventions: market value and treasury -/

/-- info: 'MathFinLib.survivalFromIntensity_lossHazard_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survivalFromIntensity_lossHazard_split

/-- info: 'MathFinLib.Contracts.value_treasuryRecoveryBond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_treasuryRecoveryBond

/-- info: 'MathFinLib.survivalFromIntensity_const_lossHazard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survivalFromIntensity_const_lossHazard

/-- info: 'MathFinLib.Contracts.value_treasuryRecoveryAtDefault' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_treasuryRecoveryAtDefault

/-- info: 'MathFinLib.Contracts.value_treasuryRecoveryBond_coxDefaultTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_treasuryRecoveryBond_coxDefaultTime

/-! ### The quanto option on the quanto forward (2026-11-29) -/

/-- info: 'MathFinLib.quantoOption_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantoOption_of_gaussian

/-- info: 'MathFinLib.quantoOption_eq_blackOnQuantoForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantoOption_eq_blackOnQuantoForward

/-! ### Monte Carlo variance reduction: control variates and antithetic payoffs
(2026-11-30) -/

/-- info: 'MathFinLib.MonteCarlo.cv_consistency' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_consistency

/-- info: 'MathFinLib.MonteCarlo.cv_variance_min' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance_min

/-- info: 'MathFinLib.MonteCarlo.cv_variance_optimal_one_minus_rho_sq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance_optimal_one_minus_rho_sq

/-- info: 'MathFinLib.MonteCarlo.cv_variance_minimal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.cv_variance_minimal

/-- info: 'MathFinLib.MonteCarlo.antithetic_consistency' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.antithetic_consistency

/-- info: 'MathFinLib.MonteCarlo.antithetic_variance_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.antithetic_variance_le

/-- info: 'MathFinLib.MonteCarlo.bs_cv_consistency' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.bs_cv_consistency

/-- info: 'MathFinLib.MonteCarlo.bs_antithetic_consistency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.bs_antithetic_consistency

/-- info: 'MathFinLib.MonteCarlo.bs_antithetic_variance_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.bs_antithetic_variance_le

/-- info: 'MathFinLib.MonteCarlo.bsPutFormula_eq_marketPrice_put' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MonteCarlo.bsPutFormula_eq_marketPrice_put

/-! ### Hazard curve: recovery is not identifiable, the piecewise-constant bootstrap (2026-12-01) -/

/-- info: 'MathFinLib.cdsFairSpreadTV_flat_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cdsFairSpreadTV_flat_eq_iff

/-- info: 'MathFinLib.exists_cdsFlatPair_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_cdsFlatPair_distinct

/-- info: 'MathFinLib.cumHazard_piecewise_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cumHazard_piecewise_const

/-! ### The pricing-kernel gap (2026-12-02) -/

/-- info: 'MathFinLib.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap

/-! ## The OU semigroup: the heat flow in moving coordinates -/

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_eq_expectation_of_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_eq_expectation_of_hasLaw

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_comp

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_backward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_backward_eq

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_deriv_eq_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_deriv_eq_generator

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_commute

/-- info: 'MathFinLib.OUSemigroup.ouSemigroup_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouSemigroup_tendsto_zero

/-- info: 'MathFinLib.OUSemigroup.eval_ouGen_X_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.eval_ouGen_X_pow

/-- info: 'MathFinLib.OUSemigroup.ouDensity_continuity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouDensity_continuity_eq

/-- info: 'MathFinLib.OUSemigroup.ouDensity_forward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.ouDensity_forward_eq

/-- info: 'MathFinLib.OUSemigroup.integral_mul_ouMarginalDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.integral_mul_ouMarginalDensity

/-- info: 'MathFinLib.OUSemigroup.integral_mul_integral_ouDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.integral_mul_integral_ouDensity

/-- info: 'MathFinLib.OUSemigroup.hasDerivAt_integral_mul_ouMarginalDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OUSemigroup.hasDerivAt_integral_mul_ouMarginalDensity

/-! ## The callable convertible bond on the binomial tree with default -/

/-- info: 'MathFinLib.creditOnePeriodPrice_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.creditOnePeriodPrice_eq

/-- info: 'MathFinLib.ratio_mul_le_convertibleBondPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ratio_mul_le_convertibleBondPrice

/-- info: 'MathFinLib.convertibleBondPrice_succ_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_succ_le

/-- info: 'MathFinLib.defaultableBondPrice_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.defaultableBondPrice_succ

/-- info: 'MathFinLib.isPricingMeasure_creditPathLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPricingMeasure_creditPathLaw

/-- info: 'MathFinLib.convertibleBondPrice_saddle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_saddle

/-- info: 'MathFinLib.convertibleGameValue_optimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleGameValue_optimal

/-- info: 'MathFinLib.convertibleBondPrice_eq_bond_add_americanCall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_eq_bond_add_americanCall

/-- info: 'MathFinLib.convertibleBondPrice_le_bond_add_americanCall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convertibleBondPrice_le_bond_add_americanCall

/-! ## CDS accrual convention: the risky annuity, CS01 and jump to default -/

/-- info: 'MathFinLib.Contracts.value_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyerAccrual

/-- info: 'MathFinLib.Contracts.value_cdsPremiumLegAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsPremiumLegAccrual

/-- info: 'MathFinLib.Contracts.value_cdsBuyerAccrual_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyerAccrual_sub

/-- info: 'MathFinLib.Contracts.hasDerivAt_value_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.hasDerivAt_value_cdsBuyerAccrual

/-- info: 'MathFinLib.Contracts.value_cdsBuyerAccrual_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyerAccrual_mark

/-- info: 'MathFinLib.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual

/-- info: 'MathFinLib.Contracts.value_cdsBuyerAccrual_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_cdsBuyerAccrual_coxDefaultTime

/-! ### The continuous-funding limit (2026-11-30) -/

/-- info: 'MathFinLib.Funding.stream_eq_riskyAnnuityWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Funding.stream_eq_riskyAnnuityWeighted

/-- info: 'MathFinLib.Funding.unitStream_eq_cdsAnnuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Funding.unitStream_eq_cdsAnnuity

/-- info: 'MathFinLib.Funding.unitStream_const_eq_cdsAnnuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Funding.unitStream_const_eq_cdsAnnuity

/-! ### The Gaussian short rate, its integral and its bond price as processes -/

/-- info: 'MathFinLib.Rates.isScalarSDESolution_gaussRatePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.isScalarSDESolution_gaussRatePath

/-- info: 'MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_integratedRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_integratedRate

/-- info: 'MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_bondRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.setIntegral_gaussRatePath_ae_eq_bondRate

/-- info: 'MathFinLib.Rates.bondPrice_gaussRatePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.bondPrice_gaussRatePath

/-- info: 'MathFinLib.Rates.hasItoDifferential_bondFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.hasItoDifferential_bondFormula

/-! ### Jarrow–Yildirim: the identification and the real-rate drift shift (2026-12-02) -/

/-- info: 'MathFinLib.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure

/-- info: 'MathFinLib.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price

/-- info: 'MathFinLib.Inflation.JarrowYildirim.HasJYLoadings.forwardLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.HasJYLoadings.forwardLaw

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyIndexTilt_eq_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyIndexTilt_eq_forwardMeasure

/-- info: 'MathFinLib.Inflation.JarrowYildirim.jyRealRate_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Inflation.JarrowYildirim.jyRealRate_drift

/-! ## The backtest: the binomial count of exceptions and their independence; the futures hedge ratio -/

/-- info: 'MathFinLib.probability_of_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.probability_of_exception

/-- info: 'MathFinLib.exceptionCount_binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exceptionCount_binomial

/-- info: 'MathFinLib.finiteES_two_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finiteES_two_halves

/-- info: 'MathFinLib.finiteES_two_halves_lt_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finiteES_two_halves_lt_one_bond

/-- info: 'MathFinLib.markovPathMeasure_cylinders_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.markovPathMeasure_cylinders_eq_iff

/-- info: 'MathFinLib.clusterLikelihoodRatio_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.clusterLikelihoodRatio_eq_prod

/-- info: 'MathFinLib.clusterLikelihoodRatio_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.clusterLikelihoodRatio_eq_one_iff

/-- info: 'MathFinLib.RegimeFilter.posterior_eq_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RegimeFilter.posterior_eq_cond

/-- info: 'MathFinLib.RegimeFilter.cond_next_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RegimeFilter.cond_next_observation

/-- info: 'MathFinLib.RegimeFilter.predict_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RegimeFilter.predict_eq_self_iff

/-- info: 'MathFinLib.RegimeFilter.isStationary_transitionMatrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RegimeFilter.isStationary_transitionMatrix_iff

/-- info: 'MathFinLib.dotProduct_mulVec_covTwo_hedged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covTwo_hedged

/-- info: 'MathFinLib.dotProduct_mulVec_covTwo_hedge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covTwo_hedge_min

/-- info: 'MathFinLib.dotProduct_mulVec_covTwo_hedge_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_covTwo_hedge_min_eq

/-- info: 'MathFinLib.hedgeWeight_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hedgeWeight_eq_beta

/-- info: 'MathFinLib.variance_hedged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_hedged

/-- info: 'MathFinLib.variance_hedged_min_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_hedged_min_eq_beta

/-- info: 'MathFinLib.variance_hedged_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_hedged_min_eq

/-! ### Currency and equity swaps at inception (2026-12-02)

The fixed-for-fixed currency swap value `S·B_f − S·B_d` on unit foreign principal and domestic
principal at spot: the zero-value iff (`currencySwapValue_eq_zero_iff`, its `zcbPrice` instance), the
par-coupons corollary (`currencySwapValue_par_eq_zero`), the forward-route/bond-route agreement
on the covered-interest-parity forwards (`currencySwapForwardRoute_eq_bondRoute`), the market
schedule of parity forwards worth zero by `market_covered_interest_parity` at each date, and
the single-period total-return equity swap worth zero at reset. -/

/-- info: 'MathFinLib.currencySwapValue_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.currencySwapValue_eq_zero_iff

/-- info: 'MathFinLib.currencySwapValue_zcb_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.currencySwapValue_zcb_eq_zero_iff

/-- info: 'MathFinLib.currencySwapValue_par_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.currencySwapValue_par_eq_zero

/-- info: 'MathFinLib.currencySwapForwardRoute_eq_bondRoute' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.currencySwapForwardRoute_eq_bondRoute

/-- info: 'MathFinLib.market_currencySwapForwards_price_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_currencySwapForwards_price_zero

/-- info: 'MathFinLib.market_equitySwap_zero_at_reset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.market_equitySwap_zero_at_reset

/-! ### The ends of the one-factor family and the risk-neutral probability shift (2026-11-27) -/

/-! ### Change-of-numeraire drift rule, one Wiener direction (2026-12-01) -/

/-! ### The aggregate claims' mean and variance (2026-12-02, issue #127)

The first two Lundberg moments of the compound-Poisson aggregate claims
(`Insurance/AggregateClaims.lean`). -/
/-- info: 'MathFinLib.integral_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_compoundSum_of_poissonCount

/-- info: 'MathFinLib.variance_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_compoundSum_of_poissonCount

/-! ### The two-equation Merton calibration (2026-12-01) -/

/-- info: 'MathFinLib.Contracts.Merton.calibration_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_exists

/-- info: 'MathFinLib.Contracts.Merton.calibration_exists_market' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_exists_market

/-- info: 'MathFinLib.Contracts.Merton.calibration_of_residual_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_of_residual_eq_zero

/-- info: 'MathFinLib.Contracts.Merton.calibration_curve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_curve

/-! ### Merton calibration: uniqueness and derived equity dynamics (2026-12-10) -/

/-- info: 'MathFinLib.integral_sq_mul_gaussianPDFReal_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sq_mul_gaussianPDFReal_Ioi

/-- info: 'MathFinLib.gaussianPDFReal_sq_add_mul_Phi_lt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianPDFReal_sq_add_mul_Phi_lt

/-- info: 'MathFinLib.isEquivalent_Phi_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isEquivalent_Phi_neg

/-- info: 'MathFinLib.Contracts.Merton.calibrationResidual_eq_zero_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibrationResidual_eq_zero_unique

/-- info: 'MathFinLib.Contracts.Merton.calibration_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_unique

/-- info: 'MathFinLib.Contracts.Merton.calibration_existsUnique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_existsUnique

/-- info: 'MathFinLib.Contracts.Merton.calibration_existsUnique_market' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_existsUnique_market

/-- info: 'MathFinLib.Contracts.Merton.calibration_existsUnique_market_equityVolatility' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.calibration_existsUnique_market_equityVolatility

/-- info: 'MathFinLib.Contracts.Merton.equityVolatility_mul_market_price' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.equityVolatility_mul_market_price

/-- info: 'MathFinLib.Contracts.Merton.hasItoDifferential_equity_constGirsanovMeasure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.hasItoDifferential_equity_constGirsanovMeasure

/-- info: 'MathFinLib.Contracts.Merton.hasItoDifferential_equity_physical' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.hasItoDifferential_equity_physical

/-- info: 'MathFinLib.ItoIntegralL2.natFiltration' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ItoIntegralL2.natFiltration

/-- info: 'MathFinLib.WienerIntegralL2.wienerIntegralLp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.WienerIntegralL2.wienerIntegralLp

/-- info: 'MathFinLib.statePricePricing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.statePricePricing

/-- info: 'MathFinLib.crrUpProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.crrUpProb

/-- info: 'MathFinLib.jumpDiffusionLogReturn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionLogReturn

/-- info: 'MathFinLib.gaussianVaR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianVaR

/-- info: 'MathFinLib.gaussianCVaR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gaussianCVaR

/-- info: 'MathFinLib.Contracts.Contract.value_eq_of_equiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Contract.value_eq_of_equiv

/-- info: 'MathFinLib.jumpDiffusionIncrementLaw_conv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionIncrementLaw_conv

/-- info: 'MathFinLib.martingale_compensated_claims' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_compensated_claims

/-- info: 'MathFinLib.cramerLundberg_embedded_ruin_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cramerLundberg_embedded_ruin_le

/-- info: 'MathFinLib.cramerLundberg_ruin_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cramerLundberg_ruin_le

/-- info: 'MathFinLib.IsPoissonProcess.cramerLundberg_ruin_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.cramerLundberg_ruin_le

/-- info: 'MathFinLib.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation

/-- info: 'MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.value_convexOn_spot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.value_convexOn_spot

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.value_eq_of_contact_martingale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.value_eq_of_contact_martingale

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownian_price_identification' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownian_price_identification

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.exists_pricing_dirichlet_solution' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.exists_pricing_dirichlet_solution

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_stoppingValue_exerciseGrid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.tendsto_stoppingValue_exerciseGrid

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.gridValue_tendsto_americanValue' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.gridValue_tendsto_americanValue

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.gridValue_eq_integral_snellEnvelope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.gridValue_eq_integral_snellEnvelope

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianAmericanPut_wait_integral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianAmericanPut_wait_integral

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalDiscountedPrice_usual_supermartingale'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalDiscountedPrice_usual_supermartingale

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuation_pde' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuation_pde

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_differentiableAt_spatial'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_differentiableAt_spatial

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalLogBoundary_continuousOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalLogBoundary_continuousOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuousBoundaryPutSolution'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuousBoundaryPutSolution

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.ContinuousBoundaryPutSolution' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.ContinuousBoundaryPutSolution

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.obstacle_comparison'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.obstacle_comparison

/-- info:
'MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_ratio_tendsto_atBot' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_ratio_tendsto_atBot

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.price_monotoneOn' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.price_monotoneOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.MonotonePutSolution.boundary_antitoneOn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.MonotonePutSolution.boundary_antitoneOn

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.Comparison.dividend_log_curvature' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.Comparison.dividend_log_curvature

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_deriv_neg' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_deriv_neg

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Boundary.dividend_stock_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Boundary.dividend_stock_curvature

/-- info: 'MathFinLib.SVI.variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.variance

/-- info: 'MathFinLib.SVI.durrleman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.durrleman

/-- info: 'MathFinLib.SVI.varianceGate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.varianceGate_iff

/-- info: 'MathFinLib.SVI.fullCertificateFormula_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.fullCertificateFormula_iff

/-- info: 'MathFinLib.SVI.blackCall_convex_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.blackCall_convex_iff

/-- info: 'MathFinLib.SVI.fullCertificateFormula_iff_bsSmile_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.fullCertificateFormula_iff_bsSmile_convex

/-- info: 'MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.extendedCertificateFormula_iff_bsSmile_convex

/-- info: 'MathFinLib.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice

/-- info: 'MathFinLib.SVI.ssviVariance_eq_variance' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SVI.ssviVariance_eq_variance

/-- info: 'MathFinLib.HasItoDifferential.isLocalMartingale_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.isLocalMartingale_iff

/-! ### The Itô integral process as a martingale (#186)

`itoProcess_martingale` is the Itô integral process of a general integrand as a bundled
`Martingale`, through which `pricesGainsAtZero_self` is derived. -/

/-- info: 'MathFinLib.pricesGainsAtZero_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pricesGainsAtZero_self

/-- info: 'MathFinLib.FilteredIto.itoProcess_ae_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoProcess_ae_eq

/-! ### Girsanov under Novikov's condition; the EMM of a predictable θ (#311, #40)

`girsanov_of_novikov` is Girsanov's theorem for a predictable θ under Novikov's condition at the
horizon; `discounted_isEMM_of_novikov` is the equivalent martingale measure it gives. -/

/-- info: 'MathFinLib.girsanov_of_novikov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.girsanov_of_novikov

/-- info: 'MathFinLib.discounted_isEMM_of_novikov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.discounted_isEMM_of_novikov

/-- info: 'MathFinLib.hasDerivAt_cirBond_riccati' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_cirBond_riccati

/-- info: 'MathFinLib.cirBondFormula_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cirBondFormula_solves_pde

/-- info: 'MathFinLib.affineBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.affineBondPrice_solves_pde

/-- info: 'MathFinLib.hasDerivAt_neg_log_cirBondFormula' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_neg_log_cirBondFormula

/-- info: 'MathFinLib.Contracts.SwapModel.cms_adjustment_linear' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.SwapModel.cms_adjustment_linear

/-- info: 'MathFinLib.Contracts.Merton.creditSpread_defaultableZCB' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Merton.creditSpread_defaultableZCB

/-- info: 'MathFinLib.measureReal_oneFactorPD_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_oneFactorPD_le

/-- info: 'MathFinLib.hasDerivAt_measureReal_oneFactorPD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_measureReal_oneFactorPD_le

/-- info: 'MathFinLib.map_oneFactorPD_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_oneFactorPD_eq_withDensity

/-- info: 'MathFinLib.largePoolLossDensity_eq_exp_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.largePoolLossDensity_eq_exp_sub_sq

/-- info: 'MathFinLib.largePoolLossDensity_lt_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.largePoolLossDensity_lt_mode

/-- info: 'MathFinLib.strictMonoOn_largePoolLossDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_largePoolLossDensity

/-- info: 'MathFinLib.strictAntiOn_largePoolLossDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_largePoolLossDensity

/-- info: 'MathFinLib.strictAntiOn_largePoolLossDensity_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_largePoolLossDensity_of_half_lt

/-- info: 'MathFinLib.strictMonoOn_largePoolLossDensity_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_largePoolLossDensity_of_half_lt

/-- info: 'MathFinLib.largePoolLossDensity_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.largePoolLossDensity_half

/-- info: 'MathFinLib.strictAntiOn_largePoolLossDensity_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_largePoolLossDensity_half

/-- info: 'MathFinLib.strictMonoOn_largePoolLossDensity_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_largePoolLossDensity_half

/-! ### The Brownian family (#702, #48)

`IsBrownianFamily` is a family of Brownian motions on one filtration, independent with jointly
independent future increments. -/

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily

/-- info: 'MathFinLib.FilteredIto.integralL2_commutes' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.integralL2_commutes

/-- info: 'MathFinLib.FilteredIto.continuousMod_commutes' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.continuousMod_commutes

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.singleton' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.singleton

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.sup_const' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.sup_const

/-- info: 'MathFinLib.FilteredIto.IsBrownianFamily.norm_sum_itoIntegralCLM_sq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsBrownianFamily.norm_sum_itoIntegralCLM_sq

/-- info: 'MathFinLib.FilteredIto.ito_formula' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula

/-- info: 'MathFinLib.FilteredIto.ito_formula_all' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_all

/-- info: 'MathFinLib.FilteredIto.LocalIto.isStop_energyStop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.isStop_energyStop

/-- info: 'MathFinLib.FilteredIto.LocalIto.memLp_energyTrunc' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.memLp_energyTrunc

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_eq_energyMod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_eq_energyMod

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_isStronglyPredictable' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_isStronglyPredictable

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_continuousOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_continuousOn

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_eq_continuousMod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_eq_continuousMod

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_eq_until' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_eq_until

/-- info: 'MathFinLib.FilteredIto.localState_contProcess' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.localState_contProcess

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_contDiff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_contDiff

/-- info: 'MathFinLib.FilteredIto.itoCutoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoCutoff

/-- info: 'MathFinLib.FilteredIto.itoCutoff_eventuallyEq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.itoCutoff_eventuallyEq

/-- info: 'MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod

/-- info: 'MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod_of_le_energyStop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.martingale_stoppedLocalItoMod_of_le_energyStop

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_zero_ae' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_zero_ae

/-- info: 'MathFinLib.FilteredIto.isStop_iff_isStoppingTime' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isStop_iff_isStoppingTime

/-- info: 'MathFinLib.FilteredIto.ito_formula_localised' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localised

/-- info: 'MathFinLib.FilteredIto.ItoProc.lift' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ItoProc.lift

/-- info: 'MathFinLib.oneFactor_measureReal_iInter_default_of_thresholds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_iInter_default_of_thresholds

/-! ### The survival model; Panjer's recursion for the aggregate loss (#116, #86)

`survive_eq_exp_neg_integral_force` writes the survival probability as the exponential of the
integrated force of mortality; `measureReal_compoundSum_panjer` is Panjer's recursion for the law
of the aggregate loss of an `(a, b, 0)` claim count with positive integer claims. -/

/-- info: 'MathFinLib.survive_eq_exp_neg_integral_force' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survive_eq_exp_neg_integral_force

/-- info: 'MathFinLib.measureReal_compoundSum_panjer' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_compoundSum_panjer

/-! ### Ergodicity of a finite chain, the reflected OU law, the error function, the
multi-asset FTAP, the model-free variance strip and Lee's moment formula
(#21, #702, #18, #313, #103, #17) -/

/-- info: 'MathFinLib.FiniteMarkov.finite_chain_ergodicity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FiniteMarkov.finite_chain_ergodicity

/-- info: 'MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw

/-- info: 'MathFinLib.erf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.erf

/-- info: 'MathFinLib.noArbitrage_iff_exists_isEMM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noArbitrage_iff_exists_isEMM

/-- info: 'MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.integral_log_eq_strip

/-- info: 'MathFinLib.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope

/-- info: 'MathFinLib.lagrangian_FOC_of_isMin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lagrangian_FOC_of_isMin

/-- info: 'MathFinLib.existsUnique_isRiskParity_budget' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isRiskParity_budget

/-- info: 'MathFinLib.indep_iSup_of_purged' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.indep_iSup_of_purged

/-- info: 'MathFinLib.prob_healthFactorV2_lt_one_le_kmvPD' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.prob_healthFactorV2_lt_one_le_kmvPD

/-- info: 'MathFinLib.Propagator.noPriceManipulation_iff_posSemidef' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Propagator.noPriceManipulation_iff_posSemidef

/-- info: 'MathFinLib.lagrangian_FOC_of_variance_isMin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lagrangian_FOC_of_variance_isMin

/-- info: 'MathFinLib.isTangentPortfolioN_covariance_and_variance_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isTangentPortfolioN_covariance_and_variance_le

/-- info: 'MathFinLib.capm_from_market_equilibrium_covariance' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.capm_from_market_equilibrium_covariance

/-- info: 'MathFinLib.kyleEquilibrium_noPriceManipulation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kyleEquilibrium_noPriceManipulation

/-- info: 'MathFinLib.IsPoissonProcess.interarrival_iid' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.interarrival_iid

/-- info: 'MathFinLib.IsPoissonProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess

/-! ### Shared definitions tagged in the 2026-12-10 run -/

/-- info: 'MathFinLib.constantRateFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.constantRateFactor

/-- info: 'MathFinLib.PoissonRandomMeasure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure

/-- info: 'MathFinLib.SurvivalModel.survive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SurvivalModel.survive

/-- info: 'MathFinLib.IsPoissonProcess.integral_compoundSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.integral_compoundSum

/-! ### Population Longstaff-Schwartz (2026-12-10) -/

/-- info: 'MathFinLib.LongstaffSchwartz.regression_future_payoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.regression_future_payoff

/-- info: 'MathFinLib.LongstaffSchwartz.valueAux_tendsto_of_mem_closure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.valueAux_tendsto_of_mem_closure

/-- info: 'MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure

/-- info: 'MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.integral_rule_payoff_tendsto

/-! ### Calibrated semistatic trading -/

/-- info: 'MathFinLib.calibratedMartingaleMeasures' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.calibratedMartingaleMeasures

/-- info: 'MathFinLib.SemistaticStrategy.Admissible' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SemistaticStrategy.Admissible

/-- info: 'MathFinLib.noSemistaticArbitrage_of_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noSemistaticArbitrage_of_calibrated

/-- info: 'MathFinLib.calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators

/-- info: 'MathFinLib.eq_exponentialSellerPrice_iff_semistatic' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_exponentialSellerPrice_iff_semistatic

/-- info: 'MathFinLib.exists_pos_mem_pricingProbVectorsForGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_pos_mem_pricingProbVectorsForGains

/-- info: 'MathFinLib.exists_quotedSuperhedge_at_price' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_quotedSuperhedge_at_price

/-- info: 'MathFinLib.exponentialSellerPrice_isGreatest_calibrated' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exponentialSellerPrice_isGreatest_calibrated

/-- info: 'MathFinLib.fatouClosure_sub_const_iff_le_calibrated' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fatouClosure_sub_const_iff_le_calibrated

/-- info: 'MathFinLib.fatouClosure_sub_const_iff_le_quoteCalibrated' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fatouClosure_sub_const_iff_le_quoteCalibrated

/-- info: 'MathFinLib.finiteEntropyCalibratedMartingaleMeasures_eq_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.finiteEntropyCalibratedMartingaleMeasures_eq_of_finite

/-- info: 'MathFinLib.ftap_finite_quotedGains' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ftap_finite_quotedGains

/-- info: 'MathFinLib.map_eq_iff_integral_terminalIndicator' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_eq_iff_integral_terminalIndicator

/-- info: 'MathFinLib.mem_quotedGainsSubmodule_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_quotedGainsSubmodule_iff

/-- info: 'MathFinLib.mem_terminalMarginalGains_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mem_terminalMarginalGains_iff

/-- info: 'MathFinLib.noSemistaticArbitrage_iff_calibrated_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noSemistaticArbitrage_iff_calibrated_of_finite

/-- info: 'MathFinLib.noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite

/-- info: 'MathFinLib.quoteCalibratedMartingaleMeasures_terminalIndicator' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quoteCalibratedMartingaleMeasures_terminalIndicator

/-- info: 'MathFinLib.quoteCalibrated_nonempty_iff_noFreeLunchWithQuotes' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quoteCalibrated_nonempty_iff_noFreeLunchWithQuotes

/-- info: 'MathFinLib.real_singleton_mem_pricingProbVectorsForGains_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.real_singleton_mem_pricingProbVectorsForGains_iff

/-- info: 'MathFinLib.semistaticExponentialHedge_duality_of_finite' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semistaticExponentialHedge_duality_of_finite

/-- info: 'MathFinLib.semistaticSuperhedging_isLeast' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semistaticSuperhedging_isLeast

/-- info: 'MathFinLib.superhedgingPriceForGains_isLUB_quoteCalibrated' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.superhedgingPriceForGains_isLUB_quoteCalibrated

/-! ### Finite-horizon DCF FTAP and deflated transversality -/

/-- info: 'MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral

/-- info: 'MathFinLib.riskNeutral_value_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.riskNeutral_value_unique

/-- info: 'MathFinLib.DCF.subjective_transversality_iff_unifIntegrable' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.subjective_transversality_iff_unifIntegrable

/-- info: 'MathFinLib.DCF.subjective_transversality_iff_unifIntegrable_of_ordered_accounts' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.subjective_transversality_iff_unifIntegrable_of_ordered_accounts

/-- info: 'MathFinLib.DCF.subjective_transversality_iff_unifIntegrable_of_ordered_rates' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.subjective_transversality_iff_unifIntegrable_of_ordered_rates

/-- info: 'MathFinLib.DCF.infinite_deflated_valuation_of_unifIntegrable' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.infinite_deflated_valuation_of_unifIntegrable

/-- info: 'MathFinLib.DCF.fundamentalDeflatedValue' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.fundamentalDeflatedValue

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_partialDeflatedValue' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_partialDeflatedValue

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.fundamental' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.fundamental

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.residual_martingale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.residual_martingale

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_continuation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.tendsto_continuation

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_iff

/-- info: 'MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_unique' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.NonnegativeDeflatedValuation.transversal_unique

/-- info: 'MathFinLib.DCF.valuationWithContinuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuationWithContinuation

/-- info: 'MathFinLib.DCF.valuationWithContinuation_of_isEMM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuationWithContinuation_of_isEMM

/-! ## Rank correlation and attainable correlations (2026-12-09) -/

/-- info: 'MathFinLib.correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.correlationTriple

/-- info: 'MathFinLib.isHermitian_correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isHermitian_correlationTriple

/-- info: 'MathFinLib.det_correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.det_correlationTriple

/-- info: 'MathFinLib.posSemidef_correlationTriple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.posSemidef_correlationTriple_iff

/-- info: 'MathFinLib.abs_le_of_posSemidef_correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_le_of_posSemidef_correlationTriple

/-- info: 'MathFinLib.dotProduct_mulVec_correlationTriple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dotProduct_mulVec_correlationTriple_iff

/-- info: 'MathFinLib.det_condition_of_covariance_eq_correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.det_condition_of_covariance_eq_correlationTriple

/-- info: 'MathFinLib.abs_le_of_covariance_eq_correlationTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_le_of_covariance_eq_correlationTriple

/-- info: 'MathFinLib.exists_det_condition_not_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_det_condition_not_posSemidef

/-- info: 'MathFinLib.kendallTau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kendallTau

/-- info: 'MathFinLib.IsCopula.kendallTau_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCopula.kendallTau_le_one

/-- info: 'MathFinLib.neg_one_le_kendallTau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.neg_one_le_kendallTau

/-- info: 'MathFinLib.kendallTau_comonotoneCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kendallTau_comonotoneCopula

/-- info: 'MathFinLib.kendallTau_countermonotoneCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kendallTau_countermonotoneCopula

/-- info: 'MathFinLib.kendallTau_independenceCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kendallTau_independenceCopula

/-- info: 'MathFinLib.kendallTau_fgmCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.kendallTau_fgmCopula

/-- info: 'MathFinLib.cov_exp_pair_le_diagCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.cov_exp_pair_le_diagCoupling

/-- info: 'MathFinLib.dualCoupling_le_cov_exp_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.dualCoupling_le_cov_exp_pair

/-- info: 'MathFinLib.corr_exp_stdNormalPair_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.corr_exp_stdNormalPair_bounds

/-- info: 'MathFinLib.corr_lognormal_gaussianCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.corr_lognormal_gaussianCoupling

/-! ### Discrete dividends: the forward, the strike map, the escrowed forward (2026-12-11) -/

/-- info: 'MathFinLib.forward_price_discreteDividends' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forward_price_discreteDividends

/-- info: 'MathFinLib.price_cumDividendCall_eq_bsShiftedStrike' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_cumDividendCall_eq_bsShiftedStrike

/-- info: 'MathFinLib.escrowedTerminal_forward_eq_dividendAdjusted' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.escrowedTerminal_forward_eq_dividendAdjusted

/-! ### The GARCH(1,1) and EWMA variance recursions (2026-12-11) -/

/-- info: 'MathFinLib.GarchEwma.ewmaVar_valueAtRisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.ewmaVar_valueAtRisk

/-- info: 'MathFinLib.GarchEwma.garchVar_valueAtRisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.garchVar_valueAtRisk

/-- info: 'MathFinLib.GarchEwma.garchForecast_valueAtRisk_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.garchForecast_valueAtRisk_tendsto

/-! ### ARCH(m), the GARCH likelihood, the EWMA covariance and the volatility bias (2026-12-25) -/

/-- info: 'MathFinLib.GarchEwma.archVar_valueAtRisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.archVar_valueAtRisk

/-- info: 'MathFinLib.GarchEwma.exp_garchLogLik' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.exp_garchLogLik

/-- info: 'MathFinLib.GarchEwma.dotProduct_ewmaCov_mulVec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.dotProduct_ewmaCov_mulVec

/-- info: 'MathFinLib.GarchEwma.posSemidef_ewmaCov' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.posSemidef_ewmaCov

/-- info: 'MathFinLib.GarchEwma.exists_entrywise_ewma_not_posSemidef' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.GarchEwma.exists_entrywise_ewma_not_posSemidef

/-- info: 'MathFinLib.integral_sqrt_mean_sq_gaussianReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sqrt_mean_sq_gaussianReal

/-- info: 'MathFinLib.integral_sqrt_mean_sq_sub_sq_gaussianReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sqrt_mean_sq_sub_sq_gaussianReal

/-- info: 'MathFinLib.DCF.discountDenom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.discountDenom

/-- info: 'MathFinLib.DCF.costOfCapital' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.costOfCapital

/-- info: 'MathFinLib.DCF.debtInterest_eq_of_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.debtInterest_eq_of_isEMM

/-- info: 'MathFinLib.DCF.milesEzzell_from_unlevered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_from_unlevered

/-- info: 'MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable

/-- info: 'MathFinLib.DCF.priceAt_eq_of_discountedGains' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.priceAt_eq_of_discountedGains

/-- info: 'MathFinLib.Market.exDividendPriceAt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt

/-- info: 'MathFinLib.Market.deflatedGains_martingale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.deflatedGains_martingale

/-- info: 'MathFinLib.Market.exDividendPriceAt_recursion' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt_recursion

/-- info: 'MathFinLib.Market.priceAt_eq_exDividendPriceAt_add_paid' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_eq_exDividendPriceAt_add_paid

/-- info: 'MathFinLib.Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment

/-- info: 'MathFinLib.Market.exDividendPriceAt_stopping_recursion' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt_stopping_recursion

/-- info: 'MathFinLib.Market.exDividendPriceAt_payFlows_withNumeraire' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exDividendPriceAt_payFlows_withNumeraire

/-- info: 'MathFinLib.DCF.exDividendPriceAt_payFlows_withContinuation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.exDividendPriceAt_payFlows_withContinuation

/-- info: 'MathFinLib.DCF.isEMM_discountedGains_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.isEMM_discountedGains_iff

/-- info: 'MathFinLib.DCF.valuation_under_subjective_measure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_under_subjective_measure

/-- info: 'MathFinLib.DCF.gordon_growth_iff_transversality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.gordon_growth_iff_transversality

/-- info: 'MathFinLib.DCF.valuation_equivalence_perpetual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.valuation_equivalence_perpetual

/-- info: 'MathFinLib.condExp_infinitePi_varying_flipFiltration_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.condExp_infinitePi_varying_flipFiltration_succ

/-- info: 'MathFinLib.RiskNeutralTransversality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RiskNeutralTransversality

/-- info: 'MathFinLib.DCF.ConstantCostCounterexample.riskNeutral_transversal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.ConstantCostCounterexample.riskNeutral_transversal

/-- info: 'MathFinLib.DCF.TrinomialExample.recombining_cashFlow_martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.TrinomialExample.recombining_cashFlow_martingale

/-- info: 'MathFinLib.DCF.TrinomialExample.solution_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.TrinomialExample.solution_exists

/-! ### Empirical Longstaff-Schwartz (2026-12-14) -/

/-- info: 'MathFinLib.LongstaffSchwartz.gramEmp_crossEmp_tendsto_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.gramEmp_crossEmp_tendsto_ae

/-- info: 'MathFinLib.LongstaffSchwartz.coefficientsEmp_tendsto_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.coefficientsEmp_tendsto_ae

/-- info: 'MathFinLib.LongstaffSchwartz.fitted_coefficientsP_eq_starProjection' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.fitted_coefficientsP_eq_starProjection

/-- info: 'MathFinLib.LongstaffSchwartz.fittedEmp_eLpNorm_tendsto_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.fittedEmp_eLpNorm_tendsto_ae

/-- info: 'MathFinLib.LongstaffSchwartz.regressionEmp_eLpNorm_tendsto_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LongstaffSchwartz.regressionEmp_eLpNorm_tendsto_ae

/-! ### The discrete-dividend process layer (2026-12-20) -/

/-- info: 'MathFinLib.affineDrop_carry_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.affineDrop_carry_eq

/-- info: 'MathFinLib.forward_price_affineDividends' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forward_price_affineDividends

/-- info: 'MathFinLib.stockFloor_affineDividends' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stockFloor_affineDividends

/-- info: 'MathFinLib.price_cumDividendParity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_cumDividendParity

/-- info: 'MathFinLib.price_cumDividendCall_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_cumDividendCall_ge

/-- info: 'MathFinLib.price_cumDividendPut_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_cumDividendPut_ge

/-- info: 'MathFinLib.price_proportionalDivCall_eq_bsDiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_proportionalDivCall_eq_bsDiv

/-- info: 'MathFinLib.impliedVol_exDate_gt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.impliedVol_exDate_gt

/-! ### Log price calibrated to the futures curve (2026-12-20) -/

/-- info: 'MathFinLib.expectedSpot_eq_futures' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expectedSpot_eq_futures

/-- info: 'MathFinLib.futures_repriced_by_forwardMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.futures_repriced_by_forwardMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.averageStrike_price_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.averageStrike_price_bounds

/-- info: 'MathFinLib.Contracts.BlackScholes.averageStrike_price_one_fixing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.averageStrike_price_one_fixing

/-! ### Correlation monotonicity of LHP expected losses (2026-12-23) -/

/-- info: 'MathFinLib.hasDerivAt_bivariateNormalCDF_corr' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bivariateNormalCDF_corr

/-- info: 'MathFinLib.strictMonoOn_bivariateNormalCDF_corr' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_bivariateNormalCDF_corr

/-- info: 'MathFinLib.strictMonoOn_integral_posPart_oneFactorPD_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_integral_posPart_oneFactorPD_sub

/-- info: 'MathFinLib.injOn_integral_posPart_oneFactorPD' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.injOn_integral_posPart_oneFactorPD

/-- info: 'MathFinLib.strictAntiOn_integral_tranchePayoff_base' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_integral_tranchePayoff_base

/-- info: 'MathFinLib.strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictMonoOn_integral_tranchePayoff_oneFactorPD_of_ge

/-- info: 'MathFinLib.strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.strictAntiOn_integral_tranchePayoff_oneFactorPD_of_le

/-! ### The finite-pool law and the variance decomposition (2026-12-09) -/

/-- info: 'MathFinLib.oneFactor_measureReal_lossFraction_eq_choose_integral_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.oneFactor_measureReal_lossFraction_eq_choose_integral_pow

/-- info: 'MathFinLib.variance_oneFactorLossFraction_eq_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.variance_oneFactorLossFraction_eq_add

/-- info: 'MathFinLib.tendsto_variance_oneFactorLossFraction' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_variance_oneFactorLossFraction

/-! ## The Black-Scholes calculus remainders -/

/-- info: 'MathFinLib.hasDerivAt_bsDivPutFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutFormula_S

/-- info: 'MathFinLib.hasDerivAt_deriv_bsDivPutFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsDivPutFormula_S

/-- info: 'MathFinLib.hasDerivAt_bsDivPutFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutFormula_sigma

/-- info: 'MathFinLib.hasDerivAt_bsDivPutFormula_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutFormula_r

/-- info: 'MathFinLib.hasDerivAt_bsDivPutFormula_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutFormula_tau

/-- info: 'MathFinLib.forward_pde_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forward_pde_holds

/-- info: 'MathFinLib.tendsto_bsCallFormula_S_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallFormula_S_atTop

/-- info: 'MathFinLib.tendsto_bsCallFormula_S_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallFormula_S_zero

/-- info: 'MathFinLib.tendsto_bsCallFormula_tau_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallFormula_tau_atTop

/-- info: 'MathFinLib.black76CallFormula_eq_bsDivCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.black76CallFormula_eq_bsDivCallFormula

/-- info: 'MathFinLib.hasDerivAt_black76CallFormula_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallFormula_spot

/-- info: 'MathFinLib.hasDerivAt_bsDivPutPrice_S' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutPrice_S

/-- info: 'MathFinLib.hasDerivAt_deriv_bsDivPutPrice_S' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_deriv_bsDivPutPrice_S

/-- info: 'MathFinLib.hasDerivAt_bsDivPutPrice_sigma' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutPrice_sigma

/-- info: 'MathFinLib.hasDerivAt_bsDivPutPrice_r' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutPrice_r

/-- info: 'MathFinLib.hasDerivAt_bsDivPutPrice_tau' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_bsDivPutPrice_tau

/-- info: 'MathFinLib.tendsto_bsCallPrice_S_atTop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallPrice_S_atTop

/-- info: 'MathFinLib.tendsto_bsCallPrice_S_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallPrice_S_zero

/-- info: 'MathFinLib.tendsto_bsCallPrice_tau_atTop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsCallPrice_tau_atTop

/-- info: 'MathFinLib.black76CallPrice_eq_bsDivCallPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.black76CallPrice_eq_bsDivCallPrice

/-- info: 'MathFinLib.hasDerivAt_black76CallPrice_spot' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasDerivAt_black76CallPrice_spot

/-! ### Exponential-moment indices and the stock-price models of a law (2026-12-25) -/

/-- info: 'MathFinLib.Market.revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.revealed

/-- info: 'MathFinLib.forall_tailExpMomentIndex_eq_expMomentIndex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_tailExpMomentIndex_eq_expMomentIndex_iff

/-- info: 'MathFinLib.Market.isStockPriceModel_ofLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isStockPriceModel_ofLaw

/-- info: 'MathFinLib.Market.map_asset_ofLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.map_asset_ofLaw

/-- info: 'MathFinLib.Contracts.BlackScholes.isStockPriceModel_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.isStockPriceModel_market

/-- info: 'MathFinLib.tailExpMomentIndex_expSpreadLaw_eq_liminf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tailExpMomentIndex_expSpreadLaw_eq_liminf

/-- info: 'MathFinLib.expAtomLaw_eq_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.expAtomLaw_eq_tilted

/-! ### Uniswap v3 fee growth (2026-12-19) -/

/-- info: 'MathFinLib.DeFi.feeGrowthInside_eq_outside_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.feeGrowthInside_eq_outside_sub

/-- info: 'MathFinLib.DeFi.uncollectedFees_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.uncollectedFees_eq

/-- info: 'MathFinLib.DeFi.v3PositionValue_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_merge

/-- info: 'MathFinLib.DeFi.v3PositionValue_ladder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.v3PositionValue_ladder

/-- info: 'MathFinLib.DeFi.price_lpPayoff_add_feeClaim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.price_lpPayoff_add_feeClaim

/-! ### Foundations, second round (2026-12-23) -/

/-- info: 'MathFinLib.tfae_hasFatouProperty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tfae_hasFatouProperty

/-- info: 'MathFinLib.HasFatouProperty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasFatouProperty

/-- info: 'MathFinLib.essSupLoss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.essSupLoss

/-- info: 'MathFinLib.essSupLoss_fatou_not_continuousFromAbove' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.essSupLoss_fatou_not_continuousFromAbove

/-- info: 'MathFinLib.Market.counterpartyCloseout_mono_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.counterpartyCloseout_mono_margin

/-- info: 'MathFinLib.tendsto_expectedShortfall_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_expectedShortfall_of_monotone

/-- info: 'MathFinLib.DCF.PositiveDCFExample.exit_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.PositiveDCFExample.exit_counterexample

/-- info: 'MathFinLib.DCF.value_eq_ratio_add_continuationValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.value_eq_ratio_add_continuationValue

/-- info: 'MathFinLib.DCF.milesEzzell_residual_continuationValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.milesEzzell_residual_continuationValue

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_log_bond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_log_bond

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_bond

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_discountedBond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.hasItoDifferential_discountedBond

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.forall_isLocalMartingale_discountedBond_iff_drift_eq

/-- info: 'MathFinLib.HJM.HJMModel.IsRegular.isPricingMeasure_bondMarket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HJM.HJMModel.IsRegular.isPricingMeasure_bondMarket

/-- info: 'MathFinLib.existsUnique_sum_itoIntegral_representation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_sum_itoIntegral_representation

/-- info: 'MathFinLib.FilteredIto.exists_hasItoDifferential_jointNatFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_hasItoDifferential_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.isLocalMartingale_iff_exists_hasItoDifferential_jointNatFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isLocalMartingale_iff_exists_hasItoDifferential_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.exists_ae_eq_integral_add_sum_localItoMod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_ae_eq_integral_add_sum_localItoMod

/-- info: 'MathFinLib.FilteredIto.hasPredictableRepresentation_iff_forall_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.hasPredictableRepresentation_iff_forall_integrable

/-- info: 'MathFinLib.exists_replicating_holdings_ae_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicating_holdings_ae_unique

/-- info: 'MathFinLib.exists_replicating_holdings_of_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_replicating_holdings_of_integrable

/-- info: 'MathFinLib.exists_isSelfFinancingPortfolio_of_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSelfFinancingPortfolio_of_integrable

/-- info: 'MathFinLib.trim_eq_of_vectorMartingales_of_orthogonal_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_vectorMartingales_of_orthogonal_eq_zero

/-- info: 'MathFinLib.existsUnique_trim_pricingLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_pricingLaw

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_admissibleGain_deflatedGains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_admissibleGain_deflatedGains

/-- info: 'MathFinLib.Market.IsPricingMeasure.exists_predictable_gains_deflatedGains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.exists_predictable_gains_deflatedGains

/-- info: 'MathFinLib.DCF.dynamicValue_payFlows_withContinuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.dynamicValue_payFlows_withContinuation

/-- info: 'MathFinLib.DCF.exists_predictable_gains_discountedGains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DCF.exists_predictable_gains_discountedGains

/-- info: 'MathFinLib.Contracts.BlackScholes.exists_admissibleGain_callStrip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.exists_admissibleGain_callStrip

/-- info: 'MathFinLib.FilteredIto.ito_formula_localState_c12' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_localState_c12

/-- info: 'MathFinLib.exists_isLocalBracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLocalBracket

/-- info: 'MathFinLib.tendsto_integral_abs_sqSum_itoProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_integral_abs_sqSum_itoProcess

/-- info: 'MathFinLib.IsSemimartingaleDecomposition.exists_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleDecomposition.exists_integral

/-- info: 'MathFinLib.Market.no_arbitrage_integralGains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.no_arbitrage_integralGains

/-- info: 'MathFinLib.IsIntegrandFor.exists_isLocalMartingaleIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegrandFor.exists_isLocalMartingaleIntegral

/-- info: 'MathFinLib.Market.price_forward_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_forward_eq_zero_iff

/-- info: 'MathFinLib.Bachelier.martingale_correlatedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.martingale_correlatedProduct

/-- info: 'MathFinLib.Bachelier.not_exists_isLocalMartingale_correlatedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Bachelier.not_exists_isLocalMartingale_correlatedProduct

/-- info: 'MathFinLib.trim_eq_of_martingales_of_orthogonal_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_martingales_of_orthogonal_eq_zero

/-- info: 'MathFinLib.bsPutFormula_logPrice_pde' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bsPutFormula_logPrice_pde

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_bsPut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_bsPut

/-- info: 'MathFinLib.Market.exists_integralGains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_integralGains

/-- info: 'MathFinLib.tendsto_bsPutFormula_payoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_bsPutFormula_payoff

/-- info: 'MathFinLib.IsSemimartingaleIntegral.ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleIntegral.ae_eq

/-- info: 'MathFinLib.IsSemimartingaleIntegral.tendsto_measure_leftPointSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleIntegral.tendsto_measure_leftPointSum

/-- info: 'MathFinLib.IsLocalBracket.tendsto_measure_sqSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.tendsto_measure_sqSum

/-- info: 'MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.lintegral_runningSup_rpow_le

/-- info: 'MathFinLib.IsLocalBracket.lintegral_rpow_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.lintegral_rpow_le

/-- info: 'MathFinLib.IsLocalBracket.lintegral_iSup_rpow_le_and' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.lintegral_iSup_rpow_le_and

/-- info: 'MathFinLib.HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.lintegral_runningSup_rpow_ne_top_iff

/-- info: 'MathFinLib.HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top

/-- info: 'MathFinLib.HasItoDifferential.lintegral_runningSup_le_posLog_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.lintegral_runningSup_le_posLog_terminal

/-- info: 'MathFinLib.LevyCharacterization.isBrownianReal_of_isLocalBracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.LevyCharacterization.isBrownianReal_of_isLocalBracket

/-! ### Kellerer's theorem on `ℝᵈ` for the raw filtration (2026-12-23) -/

/-- info: 'MathFinLib.IsMarkovMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMarkovMartingale

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.isMarkovMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.isMarkovMartingale

/-- info: 'MathFinLib.convexOrder_iff_exists_martingaleKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOrder_iff_exists_martingaleKernel

/-- info: 'MathFinLib.isLeast_erealIntegral_isTransportPlan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_erealIntegral_isTransportPlan

/-- info: 'MathFinLib.exists_isTransportPlan_compProd_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isTransportPlan_compProd_eq

/-- info: 'MathFinLib.isLeast_lintegral_coupling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_lintegral_coupling

/-- info: 'MathFinLib.lowerSemicontinuous_uncurry_weakTransportCost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lowerSemicontinuous_uncurry_weakTransportCost

/-- info: 'MathFinLib.lintegral_le_liminf_of_tendsto_compProd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_le_liminf_of_tendsto_compProd

/-- info: 'MathFinLib.isCostMonotone_of_lintegral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCostMonotone_of_lintegral_eq

/-- info: 'MathFinLib.isCostMonotone_iff_lintegral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isCostMonotone_iff_lintegral_eq

/-- info: 'MathFinLib.lintegral_eq_of_isCostMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_eq_of_isCostMonotone

/-- info: 'MathFinLib.IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le

/-- info: 'MathFinLib.exists_convexOn_gradient_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_convexOn_gradient_eq

/-- info: 'MathFinLib.weakTransportCost_barycentreCost_eq_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.weakTransportCost_barycentreCost_eq_iInf

/-- info: 'MathFinLib.exists_gradient_map_convexOrder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_gradient_map_convexOrder

/-- info: 'MathFinLib.exists_isOptimalBassPlan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isOptimalBassPlan

/-- info: 'MathFinLib.IsOptimalBassPlan.exists_monotone_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsOptimalBassPlan.exists_monotone_eq

/-- info: 'MathFinLib.IsOptimalBassPlan.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsOptimalBassPlan.unique

/-- info: 'MathFinLib.bass_martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bass_martingale

/-- info: 'MathFinLib.semimartingaleDist_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_triangle

/-- info: 'MathFinLib.semimartingaleDist_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_eq_zero_iff

/-- info: 'MathFinLib.semimartingaleDist_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleDist_ne_top

/-- info: 'MathFinLib.transportCost_le_semimartingaleDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.transportCost_le_semimartingaleDist

/-- info: 'MathFinLib.isPathCausal_iff_condIndep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPathCausal_iff_condIndep

/-- info: 'MathFinLib.semimartingaleHedgingError_eq_simpleShortfall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.semimartingaleHedgingError_eq_simpleShortfall

/-- info: 'MathFinLib.simpleShortfall_le_of_immersion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.simpleShortfall_le_of_immersion

/-- info: 'MathFinLib.abs_pathHedgingError_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_pathHedgingError_sub_le

/-- info: 'MathFinLib.IsMartingaleCoupling.exists_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMartingaleCoupling.exists_tendsto

/-- info: 'MathFinLib.isMartingaleCoupling_iff_condExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMartingaleCoupling_iff_condExp

/-- info: 'MathFinLib.isLeast_martingaleTransportCost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_martingaleTransportCost

/-- info: 'MathFinLib.tendsto_martingaleTransportCost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_martingaleTransportCost

/-- info: 'MathFinLib.integral_eq_martingaleTransportCost_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_eq_martingaleTransportCost_of_tendsto

/-- info: 'MathFinLib.tendsto_martingaleTransportCost_of_tendstoUniformly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_martingaleTransportCost_of_tendstoUniformly

/-- info: 'MathFinLib.martingaleTransportCost_eq_sInf_martingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingaleTransportCost_eq_sInf_martingaleLaws

/-- info: 'MathFinLib.convexOrder_iff_exists_isMartingaleCoupling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexOrder_iff_exists_isMartingaleCoupling

/-- info: 'MathFinLib.adaptedDist_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_triangle

/-- info: 'MathFinLib.adaptedDist_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_eq_zero_iff

/-- info: 'MathFinLib.adaptedDist_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.adaptedDist_ne_top

/-- info: 'MathFinLib.transportCost_le_adaptedDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.transportCost_le_adaptedDist

/-- info: 'MathFinLib.tendsto_of_tendsto_adaptedDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_of_tendsto_adaptedDist

/-- info: 'MathFinLib.tendsto_lintegral_edist_of_tendsto_adaptedDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_lintegral_edist_of_tendsto_adaptedDist

/-- info: 'MathFinLib.abs_hedgingError_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_hedgingError_sub_le

/-- info: 'MathFinLib.MartingaleTransport.isGreatest_erealIntegral_callPortfolios' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isGreatest_erealIntegral_callPortfolios

/-- info: 'MathFinLib.Market.IsPricingMeasure.erealIntegral_mem_Icc_of_price_europeanCall' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.IsPricingMeasure.erealIntegral_mem_Icc_of_price_europeanCall

/-- info: 'MathFinLib.MartingaleTransport.isGreatest_erealIntegral_martingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isGreatest_erealIntegral_martingaleLaws

/-- info: 'MathFinLib.MartingaleTransport.isLeast_erealIntegral_callPortfolios' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isLeast_erealIntegral_callPortfolios

/-- info: 'MathFinLib.MartingaleTransport.isLeast_erealIntegral_martingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MartingaleTransport.isLeast_erealIntegral_martingaleLaws

/-- info: 'MathFinLib.IsPeacock.exists_isMarkovMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPeacock.exists_isMarkovMartingale

/-! ### The duality `l(L^∞) = E'` in the robust binomial model (2026-12-23) -/

/-- info: 'MathFinLib.RobustBinomialModel.laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RobustBinomialModel.laws

/-- info: 'MathFinLib.exists_universallyMeasurable_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_universallyMeasurable_section

/-- info: 'MathFinLib.hasLInftyDuality_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLInftyDuality_tfae

/-- info: 'MathFinLib.hasLInftyDuality_iff_countable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLInftyDuality_iff_countable

/-- info: 'MathFinLib.RobustBinomialModel.hasLInftyDuality_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RobustBinomialModel.hasLInftyDuality_tfae

/-- info: 'MathFinLib.RobustBinomialModel.map_coinHistory_mem_laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RobustBinomialModel.map_coinHistory_mem_laws

/-- info: 'MathFinLib.RobustBinomialModel.hasLInftyDuality_iff_of_le_universalCompletion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.RobustBinomialModel.hasLInftyDuality_iff_of_le_universalCompletion

/-! ### The SABR model absorbed at zero (2026-12-23) -/

/-- info: 'MathFinLib.SABR.IsAbsorbedSABR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.IsAbsorbedSABR

/-- info: 'MathFinLib.SABR.exists_isAbsorbedSABR_nullAugmentation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.exists_isAbsorbedSABR_nullAugmentation

/-- info: 'MathFinLib.SABR.exists_space_isAbsorbedSABR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.exists_space_isAbsorbedSABR

/-- info: 'MathFinLib.SABR.IsAbsorbedSABR.ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.IsAbsorbedSABR.ae_eq

/-- info: 'MathFinLib.FilteredIto.LocalIto.localItoMod_linearCombination' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.LocalIto.localItoMod_linearCombination

/-- info: 'MathFinLib.exists_isBrownianFamily' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isBrownianFamily

/-! ### The right tail of absorbed SABR (2026-12-23) -/

/-- info: 'MathFinLib.FilteredIto.IsSolutionIn.le_mul_measureReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSolutionIn.le_mul_measureReal

/-- info: 'MathFinLib.FilteredIto.IsSolutionIn.lintegral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSolutionIn.lintegral_le

/-- info: 'MathFinLib.SABR.sabr_right_tail_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.sabr_right_tail_ge

/-- info: 'MathFinLib.SABR.exists_sabr_right_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.exists_sabr_right_tail

/-- info: 'MathFinLib.SABR.price_digitalCall_isBigO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SABR.price_digitalCall_isBigO

/-! ### Solutions of stochastic equations on a filtered space (2026-12-23) -/

/-- info: 'MathFinLib.FilteredIto.IsWeakSolutionLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsWeakSolutionLaw

/-- info: 'MathFinLib.FilteredIto.SDEUniqueInLawOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEUniqueInLawOn

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn

/-- info: 'MathFinLib.FilteredIto.IsSDESolution.lintegral_iSup_sub_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSDESolution.lintegral_iSup_sub_sq_le

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.ae_eq_of_lipschitzWith' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.ae_eq_of_lipschitzWith

/-- info: 'MathFinLib.FilteredIto.sdePathwiseUnique_of_lipschitzWith' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdePathwiseUnique_of_lipschitzWith

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solvesSDE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solvesSDE

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.exists_unique_solvesSDE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.exists_unique_solvesSDE

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.exists_isWeakSolutionLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.exists_isWeakSolutionLaw

/-! ### The Yamada–Watanabe theorem (2026-12-23) -/

/-- info: 'MathFinLib.pathwiseUnique_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.pathwiseUnique_iff

/-- info: 'MathFinLib.PathwiseUniqueFromStart.eq_of_map_start_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PathwiseUniqueFromStart.eq_of_map_start_eq

/-- info: 'MathFinLib.PathwiseUniqueFromStart.exists_strong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PathwiseUniqueFromStart.exists_strong

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.sdeUniqueInLawOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.sdeUniqueInLawOn

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solutionMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solutionMap

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solvesSDE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.exists_solvesSDE

/-- info: 'MathFinLib.FilteredIto.SDEPathwiseUniqueOn.ae_eq_of_filtrations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SDEPathwiseUniqueOn.ae_eq_of_filtrations

/-- info: 'MathFinLib.FilteredIto.sdePathwiseUniqueOn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdePathwiseUniqueOn_iff

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.sdeUniqueInLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.sdeUniqueInLaw

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.existsUnique_isWeakSolutionLaw' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.existsUnique_isWeakSolutionLaw

/-- info: 'MathFinLib.Market.price_eq_of_sdeUniqueInLawOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_eq_of_sdeUniqueInLawOn

/-! ### The Markov property of Lipschitz equations (2026-12-23) -/

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.restart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.restart

/-- info: 'MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solutionMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsLipschitzCoeff.exists_solutionMap

/-- info: 'MathFinLib.FilteredIto.solutionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.solutionKernel

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.map_eq_solutionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.map_eq_solutionKernel

/-- info: 'MathFinLib.FilteredIto.transitionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.transitionKernel

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.map_eq_transitionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.map_eq_transitionKernel

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.condExp_pathAfter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.condExp_pathAfter

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.condExp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.condExp_eq

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.hasCondDistrib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.hasCondDistrib

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.isMarkovProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.isMarkovProcess

/-- info: 'MathFinLib.FilteredIto.transitionKernel_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.transitionKernel_comp

/-- info: 'MathFinLib.FilteredIto.continuous_integral_solutionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.continuous_integral_solutionKernel

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow

/-- info: 'MathFinLib.FilteredIto.IsTangentFlow.hasFDerivAt_integral_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTangentFlow.hasFDerivAt_integral_comp

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasC12On_feynmanKacValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasC12On_feynmanKacValue

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.eqOn_feynmanKacValue_iff

/-- info: 'MathFinLib.eqOn_feynmanKacValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eqOn_feynmanKacValue

/-- info: 'MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsTwiceDifferentiableCoeff.exists_hasDerivAt_feynmanKacValue

/-- info: 'MathFinLib.Market.priceAt_ae_eq_value_solutionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_ae_eq_value_solutionKernel

/-- info: 'MathFinLib.Market.priceAt_ae_eq_value_of_bankAccount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.priceAt_ae_eq_value_of_bankAccount

/-- info: 'MathFinLib.Market.bondPrice_ae_eq_integral_solutionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.bondPrice_ae_eq_integral_solutionKernel

/-! ### Stochastic Volterra equations (2026-12-25) -/

/-- info: 'MathFinLib.FilteredIto.IsVolterraSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsVolterraSolution

/-- info: 'MathFinLib.FilteredIto.isVolterraSolution_const_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isVolterraSolution_const_iff

/-- info: 'MathFinLib.FilteredIto.isVolterraSolution_convCoeff_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isVolterraSolution_convCoeff_one_iff

/-- info: 'MathFinLib.FilteredIto.isVolterraSolution_convCoeff_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.isVolterraSolution_convCoeff_iff

/-! ### The exponential ruin bound (2026-12-23) -/

/-- info: 'MeasureTheory.Supermartingale.measure_exists_le_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Supermartingale.measure_exists_le_le

/-- info: 'MathFinLib.measure_exists_neg_le_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measure_exists_neg_le_exp

/-- info: 'MathFinLib.JumpDiffusionProcess.measure_exists_nonpos_le_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.measure_exists_nonpos_le_exp

/-- info: 'MathFinLib.perturbed_ruin_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.perturbed_ruin_le

/-! ### The call price by Fourier inversion (2026-12-23) -/

/-- info: 'MathFinLib.integral_max_exp_sub_exp_eq_fourierCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_max_exp_sub_exp_eq_fourierCallPrice

/-- info: 'MathFinLib.Market.price_europeanCall_eq_fourierCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.price_europeanCall_eq_fourierCallPrice

/-- info: 'MathFinLib.integral_bsCallFormula_poisson_eq_fourierCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_bsCallFormula_poisson_eq_fourierCallPrice

/-- info: 'MathFinLib.mertonCallFormula_eq_fourierCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_eq_fourierCallPrice

/-! ### Integration by parts for an Itô process and a path of finite variation (2026-12-23) -/

/-- info: 'MathFinLib.isItoProcess_mul_sub_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isItoProcess_mul_sub_integral

/-- info: 'MathFinLib.IsCadlagFiniteVariation.setIntegral_vectorMeasure_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCadlagFiniteVariation.setIntegral_vectorMeasure_eq

/-- info: 'MathFinLib.vectorMeasure_comp_eq_withDensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vectorMeasure_comp_eq_withDensity

/-- info: 'MathFinLib.IsItoProcess.integral_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoProcess.integral_sq

/-! ### Analytic selection and one step of a robust dynamic programme (2026-12-23) -/

/-- info: 'MeasureTheory.IsMeasurableAnalytic.exists_selection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.IsMeasurableAnalytic.exists_selection

/-- info: 'MeasureTheory.IsUpperSemianalytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.IsUpperSemianalytic

/-- info: 'MeasureTheory.exists_selection_upperExpectation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_selection_upperExpectation

/-! ### Laws of least relative entropy (2026-12-23) -/

/-- info: 'MathFinLib.IsMinEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMinEntropy

/-- info: 'MathFinLib.existsUnique_isMinEntropy_of_isEntropyClosed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_isMinEntropy_of_isEntropyClosed

/-- info: 'MathFinLib.IsMinEntropy.klDiv_add_klDiv_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsMinEntropy.klDiv_add_klDiv_le

/-- info: 'MathFinLib.exists_isEntropyFit_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isEntropyFit_tendsto

/-- info: 'MathFinLib.exists_isMinOn_entropicHedge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isMinOn_entropicHedge

/-! ### One Snell envelope for a nondominated family of laws (2026-12-23) -/

/-- info: 'MathFinLib.exists_isStoppingTime_rightCont_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isStoppingTime_rightCont_section

/-- info: 'MathFinLib.ConditionalLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws

/-- info: 'MathFinLib.ConditionalLaws.ofMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ConditionalLaws.ofMartingale

/-- info: 'MathFinLib.IsSnellEnvelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSnellEnvelope

/-- info: 'MathFinLib.exists_isSnellEnvelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSnellEnvelope

/-- info: 'MathFinLib.isSnellEnvelope_snellEnvelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSnellEnvelope_snellEnvelope

/-- info: 'MathFinLib.Market.exists_isSnellEnvelope_exerciseValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isSnellEnvelope_exerciseValue

/-! ### The Zakai equation with a singular control (2026-12-23) -/

/-- info: 'MathFinLib.IsZakaiSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsZakaiSolution

/-- info: 'MathFinLib.movingFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.movingFrame

/-- info: 'MathFinLib.zakaiForm_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.zakaiForm_le

/-- info: 'MathFinLib.exists_nonneg_density_of_smoothEnergy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_nonneg_density_of_smoothEnergy_le

/-- info: 'MathFinLib.density_of_isZakaiSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.density_of_isZakaiSolution

/-- info: 'MathFinLib.ae_forall_eq_of_isZakaiSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_forall_eq_of_isZakaiSolution

/-! ### Schrödinger potentials for joint SPX/VIX calibration (2026-12-23) -/

/-- info: 'MathFinLib.SpxVix.IsPotential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.IsPotential

/-- info: 'MathFinLib.SpxVix.IsCalibratingWeight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.IsCalibratingWeight

/-- info: 'MathFinLib.exists_change_tendsto_measurable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_change_tendsto_measurable

/-- info: 'MathFinLib.SpxVix.potentials_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.potentials_tfae

/-- info: 'MathFinLib.CalibrationProblem.integrable_potentials' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CalibrationProblem.integrable_potentials

/-- info: 'MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CalibrationProblem.IsPotential.isLeast_entropicRisk

/-- info: 'MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.IsCalibratingWeight.integrable_potentials

/-- info: 'MathFinLib.SpxVix.exists_isCalibratingWeight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.exists_isCalibratingWeight

/-- info: 'MathFinLib.SpxVix.exists_isMinEntropy_without_potentials' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.exists_isMinEntropy_without_potentials

/-- info: 'MathFinLib.SpxVix.exists_potentials_not_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SpxVix.exists_potentials_not_integrable

/-! ### Default with a random intensity, and the CIR bond price (2026-12-23) -/

/-- info: 'MathFinLib.Cox.defaultTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.defaultTime

/-- info: 'MathFinLib.Cox.lt_defaultTime_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.lt_defaultTime_iff

/-- info: 'MathFinLib.Cox.IsHazardProcess.condExp_lt_defaultTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsHazardProcess.condExp_lt_defaultTime

/-- info: 'MathFinLib.Cox.IsHazardProcess.condExp_survival_sup_defaultHistory' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsHazardProcess.condExp_survival_sup_defaultHistory

/-- info: 'MathFinLib.Cox.IsHazardProcess.condExp_survival_sup_defaultHistory_eq_condExp_sub'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsHazardProcess.condExp_survival_sup_defaultHistory_eq_condExp_sub

/-- info: 'MathFinLib.Cox.IsHazardProcess.condExp_lt_sup_defaultHistory' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsHazardProcess.condExp_lt_sup_defaultHistory

/-- info: 'MathFinLib.Cox.IsHazardProcess.value_defaultable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsHazardProcess.value_defaultable

/-- info: 'MathFinLib.Cox.IsIntensity.value_defaultable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsIntensity.value_defaultable

/-- info: 'MathFinLib.Cox.IsIntensity.integrable_defaultable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.IsIntensity.integrable_defaultable_iff

/-- info: 'MathFinLib.Cox.defaultTime_eq_coxDefaultTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.defaultTime_eq_coxDefaultTime

/-- info: 'MathFinLib.Cox.condExp_lt_defaultTime_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.condExp_lt_defaultTime_prod

/-- info: 'MathFinLib.Cox.measure_lt_defaultTime_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.measure_lt_defaultTime_prod

/-- info: 'MathFinLib.Rates.cirBondPrice_condExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.cirBondPrice_condExp

/-- info: 'MathFinLib.Rates.cirBondPrice_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.cirBondPrice_eq

/-- info: 'MathFinLib.Rates.price_fixedFlows_cir' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_fixedFlows_cir

/-- info: 'MathFinLib.Rates.price_zeroCouponBond_cir' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.price_zeroCouponBond_cir

/-- info: 'MathFinLib.Rates.cirMarket_asset_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Rates.cirMarket_asset_ae_eq

/-- info: 'MathFinLib.Cox.cir_survival' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cir_survival

/-- info: 'MathFinLib.Cox.cir_survival_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cir_survival_prod

/-- info: 'MathFinLib.Cox.cir_condExp_survival' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Cox.cir_condExp_survival

/-! ### Continuous local martingales given by their brackets (2026-12-23) -/

/-- info: 'MathFinLib.isBrownianFamily_iff_isLocalMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isBrownianFamily_iff_isLocalMartingale

/-- info: 'MathFinLib.FilteredIto.HasMatrixBracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.HasMatrixBracket

/-- info: 'MathFinLib.FilteredIto.hasMatrixBracket_iff_exists_brownianFamily' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.hasMatrixBracket_iff_exists_brownianFamily

/-- info: 'MathFinLib.FilteredIto.HasMatrixBracket.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.HasMatrixBracket.exists_extension

/-- info: 'MathFinLib.Market.HasCovarianceRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.HasCovarianceRate

/-- info: 'MathFinLib.Market.HasCovarianceRate.exists_brownianFamily' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.HasCovarianceRate.exists_brownianFamily

/-- info: 'MathFinLib.Market.HasCovarianceRate.price_basketCall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.HasCovarianceRate.price_basketCall

/-! ### Utility maximisation and no arbitrage in one period (2026-12-23) -/

/-- info: 'MathFinLib.OnePeriodVector.IsOptimalPortfolio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.IsOptimalPortfolio

/-- info: 'MathFinLib.OnePeriodVector.exists_isOptimalPortfolio_iff_noArbitrage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.exists_isOptimalPortfolio_iff_noArbitrage

/-- info: 'MathFinLib.OnePeriodVector.existsUnique_isOptimalPortfolio_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.existsUnique_isOptimalPortfolio_iff

/-- info: 'MathFinLib.OnePeriodVector.IsOptimalPortfolio.iff_sub_mem_gainsKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.IsOptimalPortfolio.iff_sub_mem_gainsKernel

/-- info: 'MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_integral_deriv_mul_inner_nonpos'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_integral_deriv_mul_inner_nonpos

/-- info: 'MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isCentringMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isCentringMeasure

/-- info: 'MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isEMM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.isOptimalPortfolio_iff_isEMM

/-- info: 'MathFinLib.OnePeriodVector.isOptimalPortfolio_neg_exp_iff_isCentringMeasure_tilted'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.isOptimalPortfolio_neg_exp_iff_isCentringMeasure_tilted

/-- info: 'MathFinLib.OnePeriodVector.exists_isCentringMeasure_tilted_iff_noArbitrage' depends on
axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.exists_isCentringMeasure_tilted_iff_noArbitrage

/-- info: 'MathFinLib.OnePeriodVector.exists_forall_potential_le_iff_noArbitrage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.exists_forall_potential_le_iff_noArbitrage

/-- info: 'MathFinLib.OnePeriodVector.forall_potential_le_iff_isCentringMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.OnePeriodVector.forall_potential_le_iff_isCentringMeasure

/-! ### Convex risk measures with the least penalty (2026-12-23) -/

/-- info: 'MathFinLib.convexRisk_representation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convexRisk_representation

/-- info: 'MathFinLib.IsRepresentedByPenalty.leastPenalty_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsRepresentedByPenalty.leastPenalty_le

/-- info: 'MathFinLib.isConvexOnBoundedLosses_and_hasFatouProperty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isConvexOnBoundedLosses_and_hasFatouProperty_iff

/-- info: 'MathFinLib.tfae_hasFatouProperty_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tfae_hasFatouProperty_of_convex

/-- info: 'MathFinLib.IsCoherentOnBoundedLosses.leastPenalty_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCoherentOnBoundedLosses.leastPenalty_eq

/-- info: 'MathFinLib.leastPenalty_entropicRisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.leastPenalty_entropicRisk

/-- info: 'MathFinLib.isLUB_klDiv_donskerVaradhan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLUB_klDiv_donskerVaradhan

/-- info: 'MeasureTheory.Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence

/-! ### Self-financing does not depend on the numéraire (2026-12-23) -/

/-- info: 'MathFinLib.FilteredIto.ito_formula_predictable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.ito_formula_predictable

/-- info: 'MathFinLib.HasItoDifferential.comp_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.comp_of_isOpen

/-- info: 'MathFinLib.HasItoDifferential.div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.div

/-- info: 'MathFinLib.HasItoDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential

/-- info: 'MathFinLib.ZTpred_const_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ZTpred_const_ae_eq

/-- info: 'MathFinLib.trim_eq_of_martingale_of_hasItoDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trim_eq_of_martingale_of_hasItoDifferential

/-- info: 'MathFinLib.HasItoDifferential.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.unique

/-- info: 'MathFinLib.hasItoDifferential_iff_itoContinuousMod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasItoDifferential_iff_itoContinuousMod

/-- info: 'MathFinLib.ContinuousMarket.IsSelfFinancingPortfolio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.IsSelfFinancingPortfolio

/-- info: 'MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_div_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_div_iff

/-- info: 'MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_option_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_option_iff

/-- info: 'MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_bank_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_bank_iff

/-! ### Superhedging and the optional decomposition in discrete time (2026-12-23) -/

/-- info: 'MeasureTheory.exists_convexHull_tendsto_ae_of_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_convexHull_tendsto_ae_of_integral_le

/-- info: 'MathFinLib.predictablyReplicates_zero_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablyReplicates_zero_of_tendsto

/-- info: 'MathFinLib.predictablySuperhedges_zero_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablySuperhedges_zero_of_tendsto

/-- info: 'MathFinLib.predictablySuperhedges_const_iff_forall_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablySuperhedges_const_iff_forall_integral_le

/-- info: 'MathFinLib.predictablySuperhedges_iff_forall_condExp_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.predictablySuperhedges_iff_forall_condExp_le

/-- info: 'MathFinLib.exists_least_superhedgingCapital' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_least_superhedgingCapital

/-- info: 'MathFinLib.iInf_superhedgingCapital_eq_iSup_lintegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.iInf_superhedgingCapital_eq_iSup_lintegral

/-- info: 'MathFinLib.isLeast_superhedgingCapital_iSup_lintegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_superhedgingCapital_iSup_lintegral

/-- info: 'MathFinLib.exists_optionalDecomposition_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_optionalDecomposition_ae

/-- info: 'MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition_of_nonneg'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_isEMM_supermartingale_iff_exists_optionalDecomposition_of_nonneg

/-! ### The integral of semimartingales with jumps (2026-12-23) -/

/-- info: 'MathFinLib.IsIntegralOperator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator

/-- info: 'MathFinLib.isIntegrator_of_isLocalMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isIntegrator_of_isLocalMartingale

/-- info: 'MathFinLib.IsSemimartingale.exists_isIntegralOperator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingale.exists_isIntegralOperator

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_add_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_add_integral

/-- info: 'MathFinLib.IsIntegralOperator.isStochasticIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.isStochasticIntegral

/-- info: 'MathFinLib.IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff

/-- info: 'MathFinLib.IsIntegrator.of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegrator.of_le

/-- info: 'MathFinLib.Market.isIntegralOperator_holdingGain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isIntegralOperator_holdingGain

/-- info: 'MathFinLib.Market.integralGains_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.integralGains_ae_eq

/-- info: 'MathFinLib.Market.exists_forall_measure_holdingGain_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_forall_measure_holdingGain_le

/-- info: 'MathFinLib.Market.isSemimartingaleIntegral_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isSemimartingaleIntegral_ae_eq

/-- info: 'MathFinLib.Market.isIntegralOperator_priceGain_revealed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.isIntegralOperator_priceGain_revealed

/-- info: 'MathFinLib.Market.mean_holdingGain_revealed_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.mean_holdingGain_revealed_prod

/-! ### Rules of the integral with jumps, local martingales, covariation (2026-12-23) -/

/-- info: 'MathFinLib.IsIntegralOperator.tendstoUcp_leftSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.tendstoUcp_leftSum

/-- info: 'MathFinLib.IsIntegralOperator.jump_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.jump_ae_eq

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_cutIoc_of_stopped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_cutIoc_of_stopped

/-- info: 'MathFinLib.IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous

/-- info: 'MathFinLib.covariation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariation

/-- info: 'MathFinLib.tendstoUcp_productSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoUcp_productSum

/-- info: 'MathFinLib.IsLocalBracket.covariation_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.covariation_ae_eq

/-- info: 'MathFinLib.ae_hasSum_covariation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_hasSum_covariation

/-- info: 'MathFinLib.IsIntegralOperator.mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.mul

/-- info: 'MathFinLib.IsIntegralOperator.isLocalMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.isLocalMartingale

/-- info: 'MathFinLib.IsIntegralOperator.eLpNorm_two_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.eLpNorm_two_eq

/-- info: 'MathFinLib.IsIntegralOperator.mul_measure_supUpTo_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.mul_measure_supUpTo_le

/-- info: 'MathFinLib.Market.supermartingale_sum_holdingGain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.supermartingale_sum_holdingGain

/-- info: 'MathFinLib.Market.no_arbitrage_sum_holdingGain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.no_arbitrage_sum_holdingGain

/-- info: 'MathFinLib.Market.mul_measure_holdingGain_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.mul_measure_holdingGain_le

/-! ### Itô's formula for processes with jumps (2026-12-23) -/

/-- info: 'MathFinLib.HasCovariationAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasCovariationAlong

/-- info: 'MathFinLib.HasCovariationAlong.ito_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasCovariationAlong.ito_formula

/-- info: 'MathFinLib.HasCovariationAlong.ito_formula_continuousPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasCovariationAlong.ito_formula_continuousPart

/-- info: 'MathFinLib.isPredictable_isLocallyBounded_comp_leftVector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPredictable_isLocallyBounded_comp_leftVector

/-- info: 'MathFinLib.ito_formula_cadlag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag

/-- info: 'MathFinLib.ito_formula_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_continuous

/-- info: 'MathFinLib.IsIntegralOperator.stochFubini' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.stochFubini

/-- info: 'MathFinLib.IsLocalTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalTime

/-- info: 'MathFinLib.IsSemimartingale.exists_isLocalTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingale.exists_isLocalTime

/-- info: 'MathFinLib.IsLocalTime.ito_tanaka_meyer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalTime.ito_tanaka_meyer

/-- info: 'MathFinLib.IsLocalTime.lintegral_pathMeasure_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalTime.lintegral_pathMeasure_eq

/-- info: 'MathFinLib.ito_formula_cadlag_continuousPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag_continuousPart

/-- info: 'MathFinLib.ito_formula_cadlag_time_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag_time_real

/-- info: 'MathFinLib.ito_formula_cadlag_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_cadlag_real

/-- info: 'MathFinLib.exists_isFiniteVariationProcess_covariationContinuousPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isFiniteVariationProcess_covariationContinuousPart

/-- info: 'MathFinLib.ito_formula_isSemimartingaleDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ito_formula_isSemimartingaleDecomposition

/-- info: 'MathFinLib.isSemimartingale_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSemimartingale_comp

/-- info: 'MathFinLib.exists_isLocalMartingale_localItoMod_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLocalMartingale_localItoMod_ae_eq

/-- info: 'MathFinLib.Market.value_sub_holdingGain_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.value_sub_holdingGain_ae_eq

/-- info: 'MathFinLib.Market.value_sub_sum_holdingGain_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.value_sub_sum_holdingGain_ae_eq

/-- info: 'MathFinLib.Market.theta_gamma_le_value_sub_sum_holdingGain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.theta_gamma_le_value_sub_sum_holdingGain

/-! ### Stochastic exponential with jumps, jump-diffusion with paths (2026-12-23) -/

/-- info: 'MathFinLib.covariation_integral_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariation_integral_ae_eq

/-- info: 'MathFinLib.stochasticExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stochasticExp

/-- info: 'MathFinLib.ae_summable_stochasticExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_summable_stochasticExp

/-- info: 'MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp

/-- info: 'MathFinLib.exists_eq_stochasticExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_eq_stochasticExp

/-- info: 'MathFinLib.stochasticExp_mul_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stochasticExp_mul_ae_eq

/-- info: 'MathFinLib.ae_stochasticExp_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ae_stochasticExp_pos_iff

/-- info: 'MathFinLib.exists_stochasticExp_mul_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_stochasticExp_mul_eq_one

/-- info: 'MathFinLib.eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_mul_stochasticExp_iff_sub_zero_eq_stochasticLog

/-- info: 'MathFinLib.isLocalMartingale_of_eq_mul_stochasticExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLocalMartingale_of_eq_mul_stochasticExp

/-- info: 'MathFinLib.IsLocalBracket.stochasticExp_ae_eq_contDoleansExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.stochasticExp_ae_eq_contDoleansExp

/-- info: 'MathFinLib.exists_isPoissonProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPoissonProcess

/-- info: 'MathFinLib.jumpDiffusionHyp_and_hasLaw_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.jumpDiffusionHyp_and_hasLaw_iff

/-- info: 'MathFinLib.JumpDiffusionDrivers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionProcess

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionHyp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionHyp

/-- info: 'MathFinLib.exists_jumpDiffusionDrivers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_jumpDiffusionDrivers

/-- info: 'MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral

/-- info: 'MathFinLib.JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff

/-- info: 'MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos

/-- info: 'MathFinLib.JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos

/-! ### The early-exercise premium of the American put (2026-12-23) -/

/-- info: 'MathFinLib.martingale_sub_integral_of_condExp_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.martingale_sub_integral_of_condExp_rate

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.martingale_discounted_americanPut_add_carry'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.martingale_discounted_americanPut_add_carry

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsDivPutPrice_add_carry'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsDivPutPrice_add_carry

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsPutPrice_add_premium'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsPutPrice_add_premium

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_pos_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_pos_iff

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_lt_americanPutValue_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.bsDivPutPrice_lt_americanPutValue_iff

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation_dividend'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation_dividend

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Stopping.brownianUsualExerciseBoundary_integral_equation

/-- info: 'MathFinLib.Contracts.BlackScholes.americanPrice_eq_price_europeanPut_add_premium'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.americanPrice_eq_price_europeanPut_add_premium

/-- info: 'MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPrice_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_europeanPut_lt_americanPrice_iff

/-! ### Verification for the HJB equation, and Merton's portfolio problem (2026-12-23) -/

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsSupersolution.isGreatest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsSupersolution.isGreatest

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsSupersolution.lintegral_gap_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsSupersolution.lintegral_gap_le

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsSupersolution.gap_ae_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsSupersolution.gap_ae_eq_zero

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsSupersolution.integral_reward_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsSupersolution.integral_reward_eq

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsSupersolution.integrable_reward_posPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsSupersolution.integrable_reward_posPart

/-- info: 'MathFinLib.MertonPortfolio.isMaxOn_integral_utility_fractionWealth_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isMaxOn_integral_utility_fractionWealth_iff

/-- info: 'MathFinLib.MertonPortfolio.integral_utility_fractionWealth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.integral_utility_fractionWealth

/-- info: 'MathFinLib.MertonPortfolio.isWealth_fractionWealth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isWealth_fractionWealth

/-- info: 'MathFinLib.MertonPortfolio.isGreatest_hamiltonian_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isGreatest_hamiltonian_value

/-- info: 'MathFinLib.MertonPortfolio.isGreatest_integral_utility' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isGreatest_integral_utility

/-- info: 'MathFinLib.MertonPortfolio.isGreatest_integral_crraUtility' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isGreatest_integral_crraUtility

/-- info: 'MathFinLib.MertonPortfolio.isGreatest_integral_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isGreatest_integral_log

/-- info: 'MathFinLib.MertonPortfolio.isGreatest_integral_reward_crraUtility' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.isGreatest_integral_reward_crraUtility

/-- info: 'MathFinLib.MertonPortfolio.IsWealth.ae_eq_mertonFraction_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.IsWealth.ae_eq_mertonFraction_mul

/-- info: 'MathFinLib.MertonPortfolio.exists_isWealth_of_isSelfFinancingPortfolio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.MertonPortfolio.exists_isWealth_of_isSelfFinancingPortfolio

/-! ### Verification on an infinite horizon (2026-12-25) -/

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_bounded

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsPerpetualSupersolution.isGreatest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsPerpetualSupersolution.isGreatest

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsPerpetualControl.expectedReward_discount_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsPerpetualControl.expectedReward_discount_eq

/-! ### Kyle's sequential auctions (2026-12-23) -/

/-- info: 'MathFinLib.KyleSequential.kyleSequentialEquilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.kyleSequentialEquilibrium

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_iff

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_iff_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_iff_ae_eq

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_linear_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_linear_iff

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_iff_isMax' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_iff_isMax

/-- info: 'MathFinLib.KyleSequential.exists_isKyleSequentialEquilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.exists_isKyleSequentialEquilibrium

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_one_iff

/-- info: 'MathFinLib.KyleSequential.isKyleSequentialEquilibrium_one_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.isKyleSequentialEquilibrium_one_iff_exists

/-- info: 'MathFinLib.KyleSequential.kyleSequentialModel_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleSequential.kyleSequentialModel_pi

/-- info: 'MathFinLib.IsKyleSequentialEquilibrium.condVar_and_condExp_profit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsKyleSequentialEquilibrium.condVar_and_condExp_profit

/-- info: 'MathFinLib.IsKyleSequentialEquilibrium.integral_order_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsKyleSequentialEquilibrium.integral_order_sq

/-- info: 'MathFinLib.IsKyleSequentialEquilibrium.martingale_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsKyleSequentialEquilibrium.martingale_price

/-- info: 'MathFinLib.IsKyleSequentialEquilibrium.isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsKyleSequentialEquilibrium.isPricingMeasure

/-- info: 'MathFinLib.KyleCoefficients.existsUnique_isSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleCoefficients.existsUnique_isSolution

/-- info: 'MathFinLib.KyleCoefficients.isSolution_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.KyleCoefficients.isSolution_one_iff

/-! ### Barrier claims in the Black–Scholes market (2026-12-23) -/

/-- info: 'MathFinLib.Contracts.BlackScholes.map_restrict_exists_drift_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.map_restrict_exists_drift_le

/-- info: 'MathFinLib.Contracts.BlackScholes.setIntegral_gbm_not_touched' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.setIntegral_gbm_not_touched

/-- info: 'MathFinLib.Contracts.BlackScholes.measureReal_gbm_survival' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.measureReal_gbm_survival

/-- info: 'MathFinLib.Contracts.BlackScholes.value_onAsset_knockOut_eq_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_onAsset_knockOut_eq_image

/-- info: 'MathFinLib.Contracts.BlackScholes.value_barrierOption_knockOut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_barrierOption_knockOut

/-- info: 'MathFinLib.Contracts.BlackScholes.value_barrierOption_knockOut_call_sub_put' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_barrierOption_knockOut_call_sub_put

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_barrierClaim_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_barrierClaim_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_barrierOption_knockOut_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_barrierOption_knockOut_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_barrierOption_knockIn_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_barrierOption_knockIn_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_barrierClaim_of_beyond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_barrierClaim_of_beyond

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_terminalClaim_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_terminalClaim_of_isPricingMeasure

/-- info: 'MathFinLib.value_binaryBarrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.value_binaryBarrier

/-- info: 'MathFinLib.price_exDividend_binaryBarrier_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_exDividend_binaryBarrier_of_isPricingMeasure

/-- info: 'MathFinLib.price_binaryBarrier_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_binaryBarrier_of_isPricingMeasure

/-- info: 'MathFinLib.price_exDividend_barrierOption_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.price_exDividend_barrierOption_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.value_partialBarrierCall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.value_partialBarrierCall

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_partialBarrierCall_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_partialBarrierCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_partialBarrierCall_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_partialBarrierCall_of_isPricingMeasure

/-- info: 'MathFinLib.Contracts.BlackScholes.price_exDividend_continuousDownOutCall_of_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.price_exDividend_continuousDownOutCall_of_isPricingMeasure

/-! ### Optimal dividends of several insurers (2026-12-23) -/

/-- info: 'MathFinLib.lintegral_exp_stieltjes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_exp_stieltjes

/-- info: 'MathFinLib.DividendModel.value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.value

/-- info: 'MathFinLib.DividendModel.value_eq_iSup_lintegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.value_eq_iSup_lintegral

/-- info: 'MathFinLib.DividendModel.value_eq_iSup_account' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.value_eq_iSup_account

/-- info: 'MathFinLib.DividendModel.Strategy.value_le_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.Strategy.value_le_total

/-- info: 'MathFinLib.DividendModel.IsWaitingBoundaryPoint.not_lump_not_slide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.IsWaitingBoundaryPoint.not_lump_not_slide

/-- info: 'MathFinLib.DividendModel.IsWaitingArc.value_eq_arcGain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.IsWaitingArc.value_eq_arcGain

/-- info: 'MathFinLib.DividendModel.IsWaitingArc.isWaitingBoundaryPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.IsWaitingArc.isWaitingBoundaryPoint

/-- info: 'MathFinLib.DividendModel.exists_isWaitingArc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.exists_isWaitingArc

/-- info: 'MathFinLib.DividendModel.HasExponentialClaims.exists_isWaitingBoundaryPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.HasExponentialClaims.exists_isWaitingBoundaryPoint

/-- info: 'MathFinLib.DividendModel.twoInsurers_isWaitingBoundaryPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.twoInsurers_isWaitingBoundaryPoint

/-- info: 'MathFinLib.DividendModel.twoInsurers_not_lump_not_slide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.twoInsurers_not_lump_not_slide

/-- info: 'MathFinLib.DividendModel.exists_mem_frontier_not_lump_not_slide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DividendModel.exists_mem_frontier_not_lump_not_slide

/-! ### Pathwise uniqueness in the unit ball, MF-OP-019 (2026-12-24)

For `dX = b(t, X) dt + γ(t) √(1 - |X|²) dB` two solutions in the closed unit ball with one Brownian
motion and one start agree, in every finite dimension, for a drift that is Lipschitz on the ball. The
linear drift `-c X` is allowed for every real `c`; there the law and the solution map follow. The
proof uses Osgood's lemma and Dynkin's formula for a bounded Itô process. -/

/-- info: 'MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv

/-- info: 'MathFinLib.eq_zero_of_le_integral_mul_sub_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.eq_zero_of_le_integral_mul_sub_log

/-- info: 'MathFinLib.FilteredIto.IsItoProcessUntil.integral_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsItoProcessUntil.integral_comp_eq

/-- info: 'MathFinLib.FilteredIto.SolvesSDE.ae_eq_of_unitBall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.SolvesSDE.ae_eq_of_unitBall

/-- info: 'MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall

/-- info: 'MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall_neg_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdePathwiseUniqueOn_unitBall_neg_mul

/-- info: 'MathFinLib.FilteredIto.sdeUniqueInLawOn_unitBall_neg_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.sdeUniqueInLawOn_unitBall_neg_mul

/-- info: 'MathFinLib.FilteredIto.exists_solutionMap_unitBall_neg_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_solutionMap_unitBall_neg_mul

/-! ### The n-piece GSR volatility: the forward-measure law (2026-12-14) -/

/-- info: 'MathFinLib.gsrShortRateN_hasLaw_forwardMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsrShortRateN_hasLaw_forwardMeasure

/-- info: 'MathFinLib.gsrBondPriceN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gsrBondPriceN_eq

/-- info: 'MathFinLib.Contracts.bondPrice_gsrN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.bondPrice_gsrN

/-- info: 'MathFinLib.Contracts.value_bondPut_gsrN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.value_bondPut_gsrN

/-! ### Geometric Brownian motion as the strong solution (#604)

The Black–Scholes path is a strong solution of `dX = rX dt + σX dB` on every horizon, and every
strong solution with the same initial value is indistinguishable from it. -/

/-- info: 'MathFinLib.Contracts.BlackScholes.pathAssets_strong_solution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.pathAssets_strong_solution

/-! ### The American call with a cash dividend: the ex-date threshold and Black's bound (2026-12-18) -/

/-- info: 'MathFinLib.Contracts.BlackScholes.cumDividendCall_equiv_dividendCallExercise' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.cumDividendCall_equiv_dividendCallExercise

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_eq_bsCallFormula' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_eq_bsCallFormula

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedExercise_expiry_eq_bsCallFormula' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedExercise_expiry_eq_bsCallFormula

/-- info: 'MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_le_expectedExercise_expiry'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_le_expectedExercise_expiry

/-- info: 'MathFinLib.Contracts.BlackScholes.blackApproximation_le_americanPrice' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.blackApproximation_le_americanPrice

/-- info: 'MathFinLib.Contracts.BlackScholes.blackApproximation_eq_expiry_of_dividend_le_threshold'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.BlackScholes.blackApproximation_eq_expiry_of_dividend_le_threshold

/-! ### The two-fund theorem

For a positive definite covariance matrix the minimum-variance portfolios are the mixes of any two
of them. -/

/-- info: 'MathFinLib.isMinOn_variance_iff_eq_two_fund' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinOn_variance_iff_eq_two_fund

/-! ### General integrals, fundamental theorems, utility duality and backward equations

The integral against a vector of semimartingales, the theorems of Delbaen and Schachermayer with
jumps, superhedging and completeness, utility maximisation by duality, and backward equations with
Lipschitz and quadratic drivers. -/

/-- info: 'MathFinLib.TendstoEmery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.TendstoEmery

/-- info: 'MathFinLib.exists_isIntegrator_tendstoEmery_of_cauchy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isIntegrator_tendstoEmery_of_cauchy

/-- info: 'MathFinLib.IsVectorIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral

/-- info: 'MathFinLib.IsSemimartingaleDecomposition.isVectorIntegrable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleDecomposition.isVectorIntegrable_iff

/-- info: 'MathFinLib.exists_isVectorIntegral_of_tendstoEmery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isVectorIntegral_of_tendstoEmery

/-- info: 'MathFinLib.isSemimartingale_iff_bounded_in_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSemimartingale_iff_bounded_in_probability

/-- info: 'MathFinLib.IsCompensator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCompensator

/-- info: 'MathFinLib.IsCadlagFiniteVariation.exists_isCompensator_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCadlagFiniteVariation.exists_isCompensator_iff

/-- info: 'MathFinLib.isSpecialSemimartingale_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isSpecialSemimartingale_iff

/-- info: 'MathFinLib.IsSigmaMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSigmaMartingale

/-- info: 'MathFinLib.IsVectorIntegral.supermartingale_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsVectorIntegral.supermartingale_of_le

/-- info: 'MathFinLib.IsWealthProcessSet.exists_tendstoEmery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsWealthProcessSet.exists_tendstoEmery

/-- info: 'MathFinLib.localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk

/-- info: 'MathFinLib.exists_le_add_admissibleGain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_le_add_admissibleGain_iff

/-- info: 'MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk

/-- info: 'MathFinLib.exists_isPredictableTime_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPredictableTime_section

/-- info: 'MathFinLib.exists_isPredictableLProjection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPredictableLProjection

/-- info: 'MathFinLib.IsPredictableBracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableBracket

/-- info: 'MathFinLib.IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPredictableBracket.exists_isVectorIntegral_isLocallySquareIntegrable_iff

/-- info: 'MathFinLib.exists_isKunitaWatanabeDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isKunitaWatanabeDecomposition

/-- info: 'MathFinLib.exists_forall_isVarianceOptimal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_forall_isVarianceOptimal_iff

/-- info: 'MathFinLib.exists_isDensityProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isDensityProcess

/-- info: 'MathFinLib.IsDensityProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_iff

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_sub_integral_inv_add

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_iff_add_covariation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_iff_add_covariation

/-- info: 'MathFinLib.IsDensityProcess.isCanonicalDecomposition_of_isCompensator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isCanonicalDecomposition_of_isCompensator

/-- info: 'MathFinLib.IsCadlagFiniteVariation.absolutelyContinuous_iff_exists_density' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsCadlagFiniteVariation.absolutelyContinuous_iff_exists_density

/-- info: 'MathFinLib.isFilteredPreBrownian_withDensity_contDoleansExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isFilteredPreBrownian_withDensity_contDoleansExp

/-- info: 'MathFinLib.IsDensityProcess.isLocalMartingale_iff_ae_eq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDensityProcess.isLocalMartingale_iff_ae_eq_neg

/-- info: 'MathFinLib.exists_eq_integral_of_isLocalMartingale_of_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_eq_integral_of_isLocalMartingale_of_continuous

/-- info: 'MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff

/-- info: 'MathFinLib.JumpDiffusionDrivers.exists_isPricingMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.exists_isPricingMeasure

-- The Esscher measure of a jump-diffusion process (2026-12-25): up to the horizon the process is a
-- jump-diffusion with the tilted characteristics; when an interest rate has exactly one Esscher
-- parameter, also for σ = 0; when the market has a pricing measure

/-- info: 'MathFinLib.map_path_eq_of_hasIndepIncrements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_path_eq_of_hasIndepIncrements

/-- info: 'MathFinLib.forall_existsUnique_esscher_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_existsUnique_esscher_iff

/-- info: 'MathFinLib.JumpDiffusionProcess.map_path_tilted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.map_path_tilted

/-- info: 'MathFinLib.JumpDiffusionProcess.isPricingMeasure_tilted_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.isPricingMeasure_tilted_iff

/-- info: 'MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.existsUnique_isPricingMeasure_tilted

/-- info: 'MathFinLib.JumpDiffusionProcess.price_europeanCall_market_tilted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.price_europeanCall_market_tilted

/-- info: 'MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff

/-- info: 'MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionProcess.exists_isPricingMeasure_iff_exists_tilted

/-- info: 'MathFinLib.JumpDiffusionDrivers.tilted_eq_withDensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.tilted_eq_withDensity

/-- info: 'MathFinLib.exists_mem_sigmaMartingaleLaws_near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_sigmaMartingaleLaws_near

/-- info: 'MathFinLib.exists_mem_sigmaMartingaleLaws_near_rightCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_mem_sigmaMartingaleLaws_near_rightCont

/-- info: 'MathFinLib.convex_sigmaMartingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.convex_sigmaMartingaleLaws

/-- info: 'MathFinLib.exists_le_add_admissibleGain_iff_sigmaMartingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_le_add_admissibleGain_iff_sigmaMartingaleLaws

/-- info: 'MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.forall_supermartingale_localMartingaleLaws_iff_exists_optionalDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_supermartingale_localMartingaleLaws_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSellerPriceProcess_sigmaMartingaleLaws

/-- info: 'MathFinLib.existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral

/-- info: 'MathFinLib.tfae_sigmaMartingaleLaws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tfae_sigmaMartingaleLaws

/-- info: 'MathFinLib.forall_trim_eq_iff_forall_isLocalMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.forall_trim_eq_iff_forall_isLocalMartingale

/-- info: 'MathFinLib.Market.existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral

/-- info: 'MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.forall_supermartingale_iff_exists_optionalDecomposition

/-- info: 'MathFinLib.isLeast_polarL0_polarL0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isLeast_polarL0_polarL0

/-- info: 'MathFinLib.IsSuperhedgingPair.setOf_eq_polarL0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSuperhedgingPair.setOf_eq_polarL0

/-- info: 'MathFinLib.utilityConjugate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.utilityConjugate

/-- info: 'MathFinLib.IsUtilityDualPair.exists_optimisers_of_asymptoticElasticity_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsUtilityDualPair.exists_optimisers_of_asymptoticElasticity_lt_one

/-- info: 'MathFinLib.exists_optimal_localizedGain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_optimal_localizedGain

/-- info: 'MathFinLib.robust_duality_localizedGains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.robust_duality_localizedGains

/-- info: 'MathFinLib.Market.exists_isLeast_isGreatest_exponentialHedge_of_continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Market.exists_isLeast_isGreatest_exponentialHedge_of_continuousOn

/-- info: 'MathFinLib.entropyMartingaleGains_eq_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.entropyMartingaleGains_eq_equiv

/-- info: 'MathFinLib.isMinEntropy_finiteEntropyMartingaleLaws_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isMinEntropy_finiteEntropyMartingaleLaws_iff

/-- info: 'MathFinLib.exists_isVectorIntegral_martingale_min_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isVectorIntegral_martingale_min_of_tendsto

/-- info: 'MathFinLib.exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isLeast_superhedge_tendsto_exponentialSellerPrice_atTop

/-- info: 'MathFinLib.exists_isSemimartingaleEquationSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSemimartingaleEquationSolution

/-- info: 'MathFinLib.IsSemimartingaleEquationSolution.tendstoUcp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSemimartingaleEquationSolution.tendstoUcp

/-- info: 'MathFinLib.FilteredIto.exists_unique_isBSDESolution_jointNatFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_unique_isBSDESolution_jointNatFiltration

/-- info: 'MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsScalarBSDESolution.ae_le

/-- info: 'MathFinLib.IsStochasticDifferentialUtility' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsStochasticDifferentialUtility

/-- info: 'MathFinLib.IsLocalBracket.martingale_exp_of_condMeanLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsLocalBracket.martingale_exp_of_condMeanLE

/-- info: 'MathFinLib.FilteredIto.IsQuadraticDriver.exists_unique_isScalarBSDESolution_jointNatFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsQuadraticDriver.exists_unique_isScalarBSDESolution_jointNatFiltration

/-- info: 'MathFinLib.IsEllipticMarket.exists_isGreatest_integral_caraUtility' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEllipticMarket.exists_isGreatest_integral_caraUtility

/-- info: 'MathFinLib.IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic

/-! ### The noncentral chi-squared law (#998)

The Poisson mixture of gamma laws, its Laplace transform, and the sum of squares of unit normals. -/

/-- info: 'MathFinLib.mgf_sq_gaussianReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mgf_sq_gaussianReal

/-- info: 'MathFinLib.isProbabilityMeasure_noncentralChiSquaredMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isProbabilityMeasure_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.mgf_id_noncentralChiSquaredMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mgf_id_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.integral_exp_neg_mul_noncentralChiSquaredMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_exp_neg_mul_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.hasLaw_sum_sq_noncentralChiSquaredMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasLaw_sum_sq_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.IsIntegralOperator.localItoMod_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsIntegralOperator.localItoMod_ae_eq

/-- info: 'MathFinLib.HasItoDifferential.exists_isSemimartingaleDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.exists_isSemimartingaleDecomposition

/-! ### One theory of stochastic differential equations (#947, #951)

One notion of solution, on any filtration, for finitely many coordinates and Brownian motions:
existence and uniqueness for Lipschitz coefficients and, for a real state, for a diffusion
coefficient that is Hölder of order `1/2`; one Feynman–Kac formula, for an Itô process and a rate
that is a process; and what is built on it: the square-root diffusion and the Heston equation as
cases, the reflected equation on the same estimates, the exponential-affine transforms, and the
characteristic function of the Bates model. -/

/-- info: 'MathFinLib.Heston.existsUnique_isWeakSolutionLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.existsUnique_isWeakSolutionLaw

/-- info: 'MathFinLib.FilteredIto.exists_unique_isScalarSDESolution_of_abs_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_unique_isScalarSDESolution_of_abs_le

/-- info: 'MathFinLib.FilteredIto.HolderCoeff.ae_forall_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.HolderCoeff.ae_forall_le

/-- info: 'MathFinLib.FilteredIto.IsHolderCoeff.exists_unique_solvesSDE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsHolderCoeff.exists_unique_solvesSDE

/-- info: 'MathFinLib.HasItoDifferential.ae_forall_eq_geometric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.ae_forall_eq_geometric

/-- info: 'MathFinLib.exists_isSquareRootDiffusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isSquareRootDiffusion

/-- info: 'MathFinLib.IsSquareRootDiffusion.ae_forall_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsSquareRootDiffusion.ae_forall_nonneg

/-- info: 'MathFinLib.ReflectedSDE.exists_isReflectedSDESolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ReflectedSDE.exists_isReflectedSDESolution

/-- info: 'MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_eq

/-- info: 'MathFinLib.HasItoDifferential.exists_isLocalMartingale_discounted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.exists_isLocalMartingale_discounted

/-- info: 'MathFinLib.HasItoDifferential.condExp_discounted_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.condExp_discounted_eq

/-- info: 'MathFinLib.FilteredIto.IsSDESolution.condExp_discounted_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsSDESolution.condExp_discounted_eq

/-- info: 'MathFinLib.FilteredIto.IsScalarSDESolution.integral_discounted_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.IsScalarSDESolution.integral_discounted_eq

/-- info: 'MathFinLib.HasItoDifferential.condExp_affineExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.condExp_affineExp

/-- info: 'MathFinLib.HasItoDifferential.condExp_exp_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasItoDifferential.condExp_exp_affine

/-- info: 'MathFinLib.Heston.exists_isHestonState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.exists_isHestonState

/-- info: 'MathFinLib.Heston.IsHestonState.ae_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.ae_forall_eq

/-- info: 'MathFinLib.Heston.IsHestonState.integral_discounted_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.integral_discounted_eq

/-- info: 'MathFinLib.Heston.IsHestonState.condExp_transform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.condExp_transform

/-- info: 'MathFinLib.Heston.IsHestonState.charFun_logSpot_trap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.charFun_logSpot_trap

/-- info: 'MathFinLib.Heston.IsHestonState.hasDerivWithinAt_charFun_logAsset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.hasDerivWithinAt_charFun_logAsset

/-- info: 'MathFinLib.Heston.IsHestonState.charFun_bates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Heston.IsHestonState.charFun_bates

/-! ### Ruin: Pollaczek–Khinchine, the key renewal theorem and Cramér's limit (#1002) -/

/-- info: 'MathFinLib.choquet_deny' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.choquet_deny

/-- info: 'MathFinLib.hasSum_integral_convPow_of_renewal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasSum_integral_convPow_of_renewal

/-- info: 'MathFinLib.tendsto_of_renewal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_of_renewal

/-- info: 'MathFinLib.IsPoissonProcess.survival_hasSum_convPow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.survival_hasSum_convPow

/-- info: 'MathFinLib.IsPoissonProcess.ruin_renewal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.ruin_renewal

/-- info: 'MathFinLib.IsPoissonProcess.eq_ruin_of_renewal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.eq_ruin_of_renewal

/-- info: 'MathFinLib.IsPoissonProcess.tendsto_exp_mul_ruin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.tendsto_exp_mul_ruin

/-- info: 'MathFinLib.isProbabilityMeasure_mpMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isProbabilityMeasure_mpMeasure

/-- info: 'MathFinLib.support_mpMeasure_of_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.support_mpMeasure_of_le_one

/-- info: 'MathFinLib.support_mpMeasure_of_one_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.support_mpMeasure_of_one_lt

/-- info: 'MathFinLib.integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix

/-- info: 'MathFinLib.mpMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mpMeasure

/-! ### The explicit finite-difference scheme as a trinomial tree (2026-12-25) -/

/-- info: 'MathFinLib.fdExplicitStep_eq_trinomialProb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fdExplicitStep_eq_trinomialProb

/-- info: 'MathFinLib.fdExplicitStep_eq_integral_trinomialLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fdExplicitStep_eq_integral_trinomialLaw

/-- info: 'MathFinLib.trinomialWeights_fdExplicitStep_nonneg_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.trinomialWeights_fdExplicitStep_nonneg_iff

/-- info: 'MathFinLib.monotone_fdExplicitStep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.monotone_fdExplicitStep_iff

/-- info: 'MathFinLib.abs_fdExplicitStep_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.abs_fdExplicitStep_le

/-- info: 'MathFinLib.tendsto_fdExplicitStep_sub_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_fdExplicitStep_sub_div

/-- info: 'MathFinLib.tendsto_fdExplicitStep_bsCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_fdExplicitStep_bsCallPrice

/-! ## The vanna-volga price and the broker strangle -/

/-- info: 'MathFinLib.hasVolGreeks_bsCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasVolGreeks_bsCallPrice

/-- info: 'MathFinLib.hasVolGreeks_bsPutPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.hasVolGreeks_bsPutPrice

/-- info: 'MathFinLib.VannaVolga.isDeltaStrikes_flat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.isDeltaStrikes_flat

/-- info: 'MathFinLib.VannaVolga.hasVolGreeks_strategies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.hasVolGreeks_strategies

/-- info: 'MathFinLib.VannaVolga.det_greekMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.det_greekMatrix

/-- info: 'MathFinLib.VannaVolga.hasVolGreeks_portfolio_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.hasVolGreeks_portfolio_iff

/-- info: 'MathFinLib.VannaVolga.price_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.price_eq

/-- info: 'MathFinLib.VannaVolga.price_eq_marketPrices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.price_eq_marketPrices

/-- info: 'MathFinLib.VannaVolga.price_strategies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.price_strategies

/-- info: 'MathFinLib.VannaVolga.exists_brokerStrangleVol' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.exists_brokerStrangleVol

/-- info: 'MathFinLib.VannaVolga.eq_vegaWeightedVol_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.eq_vegaWeightedVol_iff

/-- info: 'MathFinLib.VannaVolga.vegaWeightedVol_eq_half_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.vegaWeightedVol_eq_half_sum

/-- info: 'MathFinLib.VannaVolga.half_straddle_eq_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.half_straddle_eq_value

/-- info: 'MathFinLib.VannaVolga.strangle_eq_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.VannaVolga.strangle_eq_value

/-! ## The premium-included delta of FX options -/

/-- info: 'MathFinLib.fxPremiumIncludedDelta_bsDivCallPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPremiumIncludedDelta_bsDivCallPrice

/-- info: 'MathFinLib.fxPremiumIncludedDelta_bsDivPutPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPremiumIncludedDelta_bsDivPutPrice

/-- info: 'MathFinLib.deriv_bsDivStraddle_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.deriv_bsDivStraddle_eq_zero_iff

/-- info: 'MathFinLib.fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff

/-- info: 'MathFinLib.exists_two_strikes_fxPremiumIncludedDelta_call' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_two_strikes_fxPremiumIncludedDelta_call

/-- info: 'MathFinLib.existsUnique_strike_fxPremiumIncludedDelta_put' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.existsUnique_strike_fxPremiumIncludedDelta_put

/-! ### Donsker's invariance principle and the path of the binomial tree (2026-12-25) -/

/-- info: 'MathFinLib.tendstoInDistribution_sum_of_lindeberg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_sum_of_lindeberg

/-- info: 'MathFinLib.one_sub_mul_measure_exists_le_norm_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.one_sub_mul_measure_exists_le_norm_sum_le

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_of_lindeberg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_of_lindeberg

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_of_identDistrib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_of_identDistrib

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval_of_uniformIntegrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_unitInterval_of_uniformIntegrable

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_pi_of_lindeberg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_pi_of_lindeberg

/-- info: 'MathFinLib.tendstoInDistribution_interpolatedWalk_pi_of_identDistrib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_interpolatedWalk_pi_of_identDistrib

/-- info: 'MathFinLib.tendsto_measure_exists_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendsto_measure_exists_le_sum

/-- info: 'MathFinLib.tendstoInDistribution_crr_logSpot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_crr_logSpot

/-- info: 'MathFinLib.tendstoInDistribution_twoAsset_logSpot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.tendstoInDistribution_twoAsset_logSpot

/-- info: 'MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch

/-- info: 'MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch_blackScholes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Contracts.Binomial.tendsto_crr_price_oneTouch_blackScholes

/-! ### Poisson processes from waiting times, and Poisson random measures (2026-12-25) -/

/-- info: 'MathFinLib.exists_isArrivalCount_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isArrivalCount_iff

/-- info: 'MathFinLib.IsArrivalCount.exists_isPoissonProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsArrivalCount.exists_isPoissonProcess

/-- info: 'MathFinLib.isArrivalCount_arrivalCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isArrivalCount_arrivalCount

/-- info: 'MathFinLib.isArrivalCount_arrivalCount_of_iid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isArrivalCount_arrivalCount_of_iid

/-- info: 'MathFinLib.IsPoissonProcess.add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.add

/-- info: 'MathFinLib.IsPoissonProcess.thinned_streams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonProcess.thinned_streams

/-- info: 'MathFinLib.exists_isPoissonRandomMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isPoissonRandomMeasure

/-- info: 'MathFinLib.exists_poissonRandomMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_poissonRandomMeasure

/-- info: 'MathFinLib.isPoissonRandomMeasure_iff_iIndepFun_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isPoissonRandomMeasure_iff_iIndepFun_count

/-- info: 'MathFinLib.IsPoissonRandomMeasure.lintegral_exp_neg_lintegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonRandomMeasure.lintegral_exp_neg_lintegral

/-- info: 'MathFinLib.PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.exists_iIndepFun_isPoissonProcess

/-- info: 'MathFinLib.PoissonRandomMeasure.ae_count_instant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.ae_count_instant

/-! ### The Itô–Lévy formula (2026-12-25) -/

/-- info: 'MathFinLib.HasJumpIntensity.aestronglyMeasurable_lintegral_and_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasJumpIntensity.aestronglyMeasurable_lintegral_and_eq

/-- info: 'MathFinLib.HasJumpIntensity.martingale_compensatedMarkIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasJumpIntensity.martingale_compensatedMarkIntegral

/-- info: 'MathFinLib.PoissonRandomMeasure.hasJumpIntensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.PoissonRandomMeasure.hasJumpIntensity

/-- info: 'MathFinLib.IsPoissonRandomMeasure.ae_exists_eq_count_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonRandomMeasure.ae_exists_eq_count_restrict

/-- info: 'MathFinLib.IsItoLevyProcess.ito_levy_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess.ito_levy_formula

/-- info: 'MathFinLib.IsItoLevyProcess.exists_isLocalMartingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess.exists_isLocalMartingale

/-- info: 'MathFinLib.IsItoLevyProcess.martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess.martingale

/-- info: 'MathFinLib.IsItoLevyProcess.dynkin_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsItoLevyProcess.dynkin_formula

/-- info: 'MathFinLib.exists_isItoLevyProcess_poissonRandomMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_isItoLevyProcess_poissonRandomMeasure

/-- info: 'MathFinLib.JumpDiffusionDrivers.ito_levy_formula_jumps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.ito_levy_formula_jumps

/-- info: 'MathFinLib.JumpDiffusionDrivers.exists_isLocalMartingale_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.exists_isLocalMartingale_generator

/-- info: 'MathFinLib.JumpDiffusionDrivers.martingale_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.JumpDiffusionDrivers.martingale_generator

/-! ### The CEV model absorbed at zero (2026-12-25)

The law of the price at a date and the European call, derived from the stochastic equation, and
Schroder's identity between noncentral chi-squared laws. -/

/-- info: 'MathFinLib.lintegral_Ioi_rpow_noncentralChiSquaredMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lintegral_Ioi_rpow_noncentralChiSquaredMeasure

/-- info: 'MathFinLib.CEV.exists_isAbsorbedCEV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.exists_isAbsorbedCEV

/-- info: 'MathFinLib.CEV.exists_space_isAbsorbedCEV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.exists_space_isAbsorbedCEV

/-- info: 'MathFinLib.CEV.IsAbsorbedCEV.integral_mul_exp_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.IsAbsorbedCEV.integral_mul_exp_neg

/-- info: 'MathFinLib.CEV.IsAbsorbedCEV.measure_gt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.IsAbsorbedCEV.measure_gt

/-- info: 'MathFinLib.CEV.isPricingMeasure_market' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.isPricingMeasure_market

/-- info: 'MathFinLib.CEV.price_europeanCall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.price_europeanCall

/-- info: 'MathFinLib.CEV.price_europeanCall_of_rate_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.CEV.price_europeanCall_of_rate_ne_zero

/-! ## The shared objects and their connecting theorems on the blueprint (2026-12-26) -/

/-- info: 'MathFinLib.StoppingRule' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StoppingRule

/-- info: 'MathFinLib.isBrownianReal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.isBrownianReal_iff

/-- info: 'MathFinLib.brownian_markov_property' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.brownian_markov_property

/-- info: 'MathFinLib.IsArrivalCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsArrivalCount

/-- info: 'MathFinLib.IsWeakForwardFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsWeakForwardFlow

/-- info: 'MathFinLib.bivariateNormalLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bivariateNormalLaw

/-- info: 'MathFinLib.callTransform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.callTransform

/-- info: 'MathFinLib.rademacher' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.rademacher

/-- info: 'ProbabilityTheory.studentT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.studentT

/-- info: 'MathFinLib.gevCDF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gevCDF

/-- info: 'MathFinLib.gpdTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.gpdTail

/-- info: 'MathFinLib.integral_sub_cond_gpdMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.integral_sub_cond_gpdMeasure

/-- info: 'MathFinLib.copulaOf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.copulaOf

/-- info: 'MathFinLib.claytonCopulaFun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.claytonCopulaFun

/-- info: 'MathFinLib.exists_gaussian_uncorrelated_not_indepFun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_gaussian_uncorrelated_not_indepFun

/-- info: 'MathFinLib.treynorRatio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.treynorRatio

/-- info: 'MathFinLib.treynorRatio_eq_sharpeRatio_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.treynorRatio_eq_sharpeRatio_mul

/-- info: 'MathFinLib.NoArbitrage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.NoArbitrage

/-- info: 'MathFinLib.SuperReplicates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SuperReplicates

/-- info: 'MathFinLib.reflectAtFirstHit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.reflectAtFirstHit

/-- info: 'MathFinLib.binomialRN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.binomialRN

/-- info: 'MathFinLib.map_flips_coinFlipMeasure_eq_withDensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.map_flips_coinFlipMeasure_eq_withDensity

/-- info: 'MathFinLib.quantoForward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.quantoForward

/-- info: 'MathFinLib.sabrBackbone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrBackbone

/-- info: 'MathFinLib.sabrImpliedVol' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.sabrImpliedVol

/-- info: 'MathFinLib.mertonSpot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonSpot

/-- info: 'MathFinLib.mertonCallFormula_eq_tsum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mertonCallFormula_eq_tsum

/-- info: 'MathFinLib.fraForwardRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.fraForwardRate

/-- info: 'MathFinLib.payerSwapValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.payerSwapValue

/-- info: 'MathFinLib.annuityValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.annuityValue

/-- info: 'MathFinLib.bondPortfolioDur' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolioDur

/-- info: 'MathFinLib.bondPortfolioConv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolioConv

/-- info: 'MathFinLib.bondPortfolio_immunization_second_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.bondPortfolio_immunization_second_order

/-- info: 'MathFinLib.vasicekBondB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.vasicekBondB

/-- info: 'MathFinLib.compoundMass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.compoundMass

/-- info: 'MathFinLib.DeFi.constantMeanInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.constantMeanInvariant

/-- info: 'MathFinLib.DeFi.stableswapResidual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.stableswapResidual

/-- info: 'MathFinLib.DeFi.Compound.exchangeRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.Compound.exchangeRate

/-- info: 'MathFinLib.DeFi.Compound.exchangeRate_accrued_le_inv_zcbPrice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.DeFi.Compound.exchangeRate_accrued_le_inv_zcbPrice

/-- info: 'MathFinLib.Knots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Knots

/-- info: 'MathFinLib.Execution.postBuy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.Execution.postBuy

/-- info: 'MathFinLib.ratingBucket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.ratingBucket

/-- info: 'MathFinLib.measureReal_default_prod_gaussianThresholds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_default_prod_gaussianThresholds

/-- info: 'MathFinLib.effNotionalIR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.effNotionalIR

/-- info: 'MathFinLib.effNotionalIR_eq_sqrt_variance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.effNotionalIR_eq_sqrt_variance

/-- info: 'MathFinLib.stdDevPrinciple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stdDevPrinciple

/-- info: 'MathFinLib.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.stdDevPrinciple_eq_expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFinLib.IsPoissonRandomMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsPoissonRandomMeasure

/-! ### Primary and excess losses (2026-12-25) -/

/-- info: 'MathFinLib.mixtureLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mixtureLaw

/-- info: 'MathFinLib.excessLoss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.excessLoss

/-- info: 'MathFinLib.exists_primaryExcessCorrelation_not_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_primaryExcessCorrelation_not_monotone

/-! ### Lambda value at risk (2026-12-25) -/

/-- info: 'MathFinLib.lambdaValueAtRisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lambdaValueAtRisk

/-- info: 'MathFinLib.lambdaValueAtRisk_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.lambdaValueAtRisk_const

/-- info: 'MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_infConvolution_lambdaValueAtRisk_ne

/-! ### Systemic risk sets (2026-12-25) -/

/-- info: 'MathFinLib.systemicRiskSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.systemicRiskSet

/-- info: 'MathFinLib.exists_systemicRiskSet_pair_mixture_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.exists_systemicRiskSet_pair_mixture_ne

/-- info: 'MathFinLib.not_isElicitable_systemicRiskSet_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.not_isElicitable_systemicRiskSet_pair

/-! ### Balance of signed correlation networks (2026-12-25) -/

/-- info: 'MathFinLib.SignedGraph.IsBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.IsBalanced

/-- info: 'MathFinLib.SignedGraph.isBalanced_correlationSigns_singleIndex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.isBalanced_correlationSigns_singleIndex

/-- info: 'MathFinLib.SignedGraph.exists_returns_conditioningRatio_eq_one_not_isBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.exists_returns_conditioningRatio_eq_one_not_isBalanced

/-- info: 'MathFinLib.covariance_singleIndex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.covariance_singleIndex

/-- info: 'MathFinLib.SignedGraph.conditioningRatio_eq_one_not_isBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.SignedGraph.conditioningRatio_eq_one_not_isBalanced

/-- info: 'MathFinLib.HasJumpIntensity.exists_isCompensator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasJumpIntensity.exists_isCompensator

/-- info: 'MeasureTheory.exists_equivalent_probability_iff_of_isLowerSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.exists_equivalent_probability_iff_of_isLowerSet

/-- info: 'MathFinLib.survivalFromIntensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.survivalFromIntensity

/-- info: 'MathFinLib.HasLowerTailDependence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.HasLowerTailDependence

/-- info: 'MathFinLib.measureReal_iInter_default_eq_integral_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.measureReal_iInter_default_eq_integral_prod

/-- info: 'MathFinLib.mean_add_mul_variance_shortfall_executionPath_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.mean_add_mul_variance_shortfall_executionPath_le

/-- info: 'MathFinLib.BlackScholes.AmericanPut.Geometry.physical_strict_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.BlackScholes.AmericanPut.Geometry.physical_strict_recovery

/-- info: 'MathFinLib.FilteredIto.exists_isVolterraSolution_of_isLipschitzCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.FilteredIto.exists_isVolterraSolution_of_isLipschitzCoeff

/-- info: 'MathFinLib.firstToDefault_survivalFromIntensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.firstToDefault_survivalFromIntensity

/-- info: 'MathFinLib.IsDynkinValue.exists_saddle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.IsDynkinValue.exists_saddle

/-- info: 'MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_isViscositySolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFinLib.StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_isViscositySolution

end MathFinLib.AxiomAudit
