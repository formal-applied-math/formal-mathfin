/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFin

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

open MathFin.FilteredIto.CommonPredictable (simpleAssemblyT)
-- The `#guard_msgs` docstrings below are Lean's own output, matched as printed.
set_option linter.style.longLine false

namespace MathFin.AxiomAudit

/-! ## Black-Scholes core -/

/-- info: 'MathFin.bs_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bs_call_formula

/-- info: 'MathFin.bsPutFormula_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bsPutFormula_eq_bsCallFormula

/-- info: 'MathFin.hasDerivAt_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasDerivAt_bsCallFormula_S

/-- info: 'MathFin.hasDerivAt_tau_deriv_deriv_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasDerivAt_tau_deriv_deriv_bsCallFormula_S

/-- info: 'MathFin.hasDerivAt_sigma_deriv_deriv_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasDerivAt_sigma_deriv_deriv_bsCallFormula_S

/-- info: 'MathFin.hasDerivAt_tau_deriv_bsCallFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasDerivAt_tau_deriv_bsCallFormula_sigma

/-- info: 'MathFin.hasDerivAt_deriv_deriv_bsCallFormula_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasDerivAt_deriv_deriv_bsCallFormula_sigma

/-- info: 'MathFin.bs_pde_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bs_pde_holds

/-- info: 'MathFin.expected_terminal_eq_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.expected_terminal_eq_forward

/-! ## Monte Carlo Greeks and the Euler step -/

/-- info: 'MathFin.pathwiseDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.pathwiseDeltaPayoff_mean

/-- info: 'MathFin.likelihoodRatioDeltaPayoff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.likelihoodRatioDeltaPayoff_mean

/-- info: 'MathFin.pathwiseDelta_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.pathwiseDelta_deriv

/-- info: 'MathFin.hasDerivAt_marketPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasDerivAt_marketPrice_S

/-- info: 'MathFin.eulerGbmStep_mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eulerGbmStep_mean_eq

/-- info: 'MathFin.eulerGbmStep_variance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eulerGbmStep_variance_eq

/-- info: 'MathFin.eulerGbmStep_mean_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.eulerGbmStep_mean_le_exact

/-- info: 'MathFin.eulerGbmStep_variance_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.eulerGbmStep_variance_le_exact

/-! ## Feynman–Kac → Black–Scholes-PDE keystone -/

/-- info: 'MathFin.FeynmanKacHeatEquation.feynmanU_heat_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.FeynmanKacHeatEquation.feynmanU_heat_equation

/-- info: 'MathFin.bsCallFormula_satisfies_bs_pde_via_feynmanKac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bsCallFormula_satisfies_bs_pde_via_feynmanKac

/-! ## Garman normal form + consumer-side corollaries -/

/-- info: 'MathFin.bsCallFormula_eq_bsVGarman_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bsCallFormula_eq_bsVGarman_standard

/-- info: 'MathFin.black_futures_price_eq_bsVGarman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.black_futures_price_eq_bsVGarman

/-- info: 'MathFin.bs_dividends_price_eq_bsVGarman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bs_dividends_price_eq_bsVGarman

/-! ## Gaussian MGF + lognormal moments -/

/-- info: 'MathFin.integral_exp_affine_gaussianPDFReal_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.integral_exp_affine_gaussianPDFReal_univ

/-- info: 'MathFin.nthMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.nthMoment_terminal

/-- info: 'MathFin.secondMoment_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.secondMoment_terminal

/-- info: 'MathFin.variance_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.variance_terminal

/-- info: 'MathFin.bsLogReturn_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bsLogReturn_mean

/-! ## Exponential-discount principle + the rate-recovery retrofits -/

/-- info: 'MathFin.rate_eq_neg_log_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.rate_eq_neg_log_deriv

/-- info: 'MathFin.forwardRate_eq_neg_log_discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.forwardRate_eq_neg_log_discount

/-- info: 'MathFin.force_eq_neg_log_deriv_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.force_eq_neg_log_deriv_survival

/-- info: 'MathFin.hazard_eq_neg_log_deriv_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hazard_eq_neg_log_deriv_survival

/-! ## Static Girsanov: the risk-neutral measure derived -/

-- The Gaussian Esscher transform (Probability/Laws/Esscher, 2026-10-08): the static Girsanov change of
-- measure is its case N(0,1), and the jump layer uses it without jumps and for Merton's lognormal
-- jumps. A law whose moment-generating function is finite near 0 is fixed by that function near 0;
-- the case of every exponential moment also serves the exponential-martingale characterization of
-- Brownian motion.

/-- info: 'MathFin.measure_eq_of_mgf_id_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_mgf_id_eventuallyEq

/-- info: 'MathFin.measure_eq_of_mgf_id_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_mgf_id_eq

/-- info: 'MathFin.gaussianReal_tilted_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianReal_tilted_const_mul

/-- info: 'MathFin.gaussianReal_withDensity_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.gaussianReal_withDensity_exp

/-- info: 'MathFin.BSCallHyp.exists_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.BSCallHyp.exists_of_physical

/-- info: 'MathFin.bsTerminal_physical_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bsTerminal_physical_eq_riskNeutral

/-- info: 'MathFin.discounted_terminal_eq_S0_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.discounted_terminal_eq_S0_of_physical

/-- info: 'MathFin.bs_call_formula_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bs_call_formula_of_physical

/-- info: 'MathFin.discounted_physical_terminal_eq_S0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_physical_terminal_eq_S0

/-! ## Margrabe exchange option (first multivariate result) -/

/-- info: 'MathFin.margrabe_effective_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.margrabe_effective_variance

/-- info: 'MathFin.exchange_payoff_eq_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.exchange_payoff_eq_ratio

/-- info: 'MathFin.margrabePrice_eq_bsVGarman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.margrabePrice_eq_bsVGarman

/-- info: 'MathFin.margrabe_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.margrabe_parity

/-- info: 'MathFin.margrabe_price_via_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.margrabe_price_via_call

/-! ## Convex pricing functional + FTAP / state-price wiring -/

/-- info: 'MathFin.statePricePricing_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.statePricePricing_convexOn

/-- info: 'MathFin.callPrice_finiteState_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.callPrice_finiteState_butterfly_nonneg

/-- info: 'MathFin.stateprice_call_butterfly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.stateprice_call_butterfly_nonneg

/-! ## Binomial trees -/

/-- info: 'MathFin.bermudanCallPrice_eq_binomialPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bermudanCallPrice_eq_binomialPrice

/-! ## Two-asset binomial tree with correlated moves -/

/-- info: 'MathFin.pairMass_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.pairMass_nonneg_iff

/-- info: 'MathFin.pairMass_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.pairMass_covariance

/-- info: 'MathFin.pairFlipMeasure_map_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.pairFlipMeasure_map_fst

/-- info: 'MathFin.isPricingMeasure_pairFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isPricingMeasure_pairFlipMeasure

/-- info: 'MathFin.twoAssetPrice_oneStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.twoAssetPrice_oneStep

/-- info: 'MathFin.price_twoAssetMarket_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.price_twoAssetMarket_pay

/-! ## Variance swap (QV limit) -/

/-- info: 'MathFin.tendsto_expected_bsLogPrice_equipartition_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.tendsto_expected_bsLogPrice_equipartition_sum

/-! ## L² quadratic variation of Brownian motion (Summit 1) + its in-probability corollary -/

/-- info: 'MathFin.QuadraticVariationL2.tendsto_qv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.QuadraticVariationL2.tendsto_qv

/-- info: 'MathFin.QuadraticVariationL2.tendstoInMeasure_qv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.QuadraticVariationL2.tendstoInMeasure_qv

/-- info: 'MathFin.BrownianQuadraticVariation.qv_equals_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BrownianQuadraticVariation.qv_equals_t

/-! ## Expectation-form Itô / Feynman–Kac (the QV → ½f″ correction, from first principles) -/

/-- info: 'MathFin.FeynmanKacHeatEquation.heatConvolution_eq_add_integral_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FeynmanKacHeatEquation.heatConvolution_eq_add_integral_deriv

/-- info: 'MathFin.FeynmanKacHeatEquation.expectation_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FeynmanKacHeatEquation.expectation_ito

/-- info: 'MathFin.FeynmanKacHeatEquation.expectation_ito_isPreBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FeynmanKacHeatEquation.expectation_ito_isPreBrownian

/-! ## Adapted Itô isometry (increment-independence cornerstone) -/

/-- info: 'MathFin.ItoIsometryAdapted.integral_adapted_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.ItoIsometryAdapted.integral_adapted_mul_increment

/-- info: 'MathFin.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq

/-- info: 'MathFin.ItoIsometryAdapted.ito_isometry_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.ItoIsometryAdapted.ito_isometry_discrete

/-- info: 'MathFin.ItoIsometryAdapted.ito_isometry_brownian_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.ItoIsometryAdapted.ito_isometry_brownian_self

/-- info: 'MathFin.ItoIsometryAdapted.integral_adapted_mul_increment_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIsometryAdapted.integral_adapted_mul_increment_sq

/-- info: 'MathFin.ItoIsometryAdapted.ito_isometry_discrete_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIsometryAdapted.ito_isometry_discrete_bilinear

/-! ## Predictable-rectangle pairing (inner-product core of the continuous Itô integral) -/

/-- info: 'MathFin.ItoIsometryAdapted.integral_adapted_mul_increment_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIsometryAdapted.integral_adapted_mul_increment_mul_increment

/-- info: 'MathFin.ItoIsometryAdapted.rect_increment_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIsometryAdapted.rect_increment_pairing

/-! ## The isometry core against a filtration (`IsFilteredPreBrownian`) -/

/-- info: 'MathFin.ItoIsometryAdapted.adapted_indepFun_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIsometryAdapted.adapted_indepFun_increment

/-! ## Continuous Itô integral as a CLM on `[0,T]` — the headline -/

/-- info: 'MathFin.FilteredIto.CommonPredictable.generateFrom_predictableRect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonPredictable.generateFrom_predictableRect

/-- info: 'MathFin.FilteredIto.CommonIntegral.norm_itoAssemblyT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIntegral.norm_itoAssemblyT

/-- info: 'MathFin.FilteredIto.CommonPredictable.simpleAssemblyT_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonPredictable.simpleAssemblyT_denseRange

/-- info: 'MathFin.ItoIntegralCLM.itoIntegralCLM_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCLM.itoIntegralCLM_norm

/-! ## Unbounded-horizon `[0,∞)` Itô integral CLM (Summit B / B2) -/

/-- info: 'MathFin.ItoIntegralL2.itoIntegralL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralL2.itoIntegralL2_norm

/-! ## Process-level elementary Itô integral `t ↦ (V●B)_t` — genuine `L²` content -/

/-- info: 'MathFin.FilteredIto.CommonProcess.memLp_itoSimpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.memLp_itoSimpleProcess

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_eq_itoSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_eq_itoSimple

/-! ## Keystone `∫₀ᵀ B dB = ½(B_T² − B₀² − T)` through the CLM (its first genuine consumer) -/

/-- info: 'MathFin.ItoIntegralBrownian.itoIntegralCLM_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralBrownian.itoIntegralCLM_brownian

/-! ## Discrete squaring identity (the pathwise Itô keystone) -/

/-- info: 'MathFin.discrete_squaring_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discrete_squaring_identity

/-! ## Itô's lemma for f(x) = x² — the L² continuous form (the QF-keystone) -/

/-- info: 'MathFin.itoSquared_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoSquared_L2_tendsto

/-- info: 'MathFin.itoSquared_L2_tendsto_div2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoSquared_L2_tendsto_div2

/-! ## Itô chain items 3-6: polynomial remainders, 2D Itô, GBM-SDE, BS-PDE -/

/-- info: 'MathFin.discrete_cubing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discrete_cubing_identity

/-- info: 'MathFin.discrete_ito_formula_2d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discrete_ito_formula_2d

/-- info: 'MathFin.hasDerivAt_gbmValue_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_gbmValue_space

/-- info: 'MathFin.gbm_solves_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gbm_solves_sde

/-- info: 'MathFin.discountedCallBrownian_heat_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedCallBrownian_heat_equation

/-! ## Margrabe BSCallHyp grounding (leap-3 closure via gaussian vector) -/

/-- info: 'MathFin.normalizedSpread_hasLaw_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.normalizedSpread_hasLaw_std

/-- info: 'MathFin.margrabe_bsCallHyp_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.margrabe_bsCallHyp_of_gaussian

/-- info: 'MathFin.margrabe_price_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.margrabe_price_of_gaussian

/-! ## Portfolio / risk / performance -/

/-- info: 'MathFin.portfolioVarTwo_ge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.portfolioVarTwo_ge_min

/-- info: 'MathFin.gaussianVaR_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.gaussianVaR_translation

/-- info: 'MathFin.gaussianCVaR_sub_VaR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.gaussianCVaR_sub_VaR

/-- info: 'MathFin.sharpeRatio_affine_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.sharpeRatio_affine_invariant

/-- info: 'MathFin.sampleSharpe_eq_sharpeRatio_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.sampleSharpe_eq_sharpeRatio_sample

/-- info: 'MathFin.cagr_eq_log_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.cagr_eq_log_form

/-- info: 'MathFin.annualizedVol_freq_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.annualizedVol_freq_rescale

/-- info: 'ProbabilityTheory.studentT_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProbabilityTheory.studentT_one

/-- info: 'ProbabilityTheory.studentTPDFReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProbabilityTheory.studentTPDFReal_eq

/-- info: 'MathFin.expectedShortfall_of_hasLaw_studentT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.expectedShortfall_of_hasLaw_studentT

/-! ## Implied correlation and dispersion -/

/-- info: 'MathFin.indexVar_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.indexVar_equicorrelation

/-- info: 'MathFin.indexVar_impliedCorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.indexVar_impliedCorrelation

/-- info: 'MathFin.bossuProxy_eq_add_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bossuProxy_eq_add_gap

/-- info: 'MathFin.realisedCorrelation_equicorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.realisedCorrelation_equicorrelation

/-! ## Certified cross-domain bridges -/

/-- info: 'MathFin.dotProduct_mulVec_diag_eq_herfindahl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_diag_eq_herfindahl

/-- info: 'MathFin.survivalFromForce_eq_hazardSurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survivalFromForce_eq_hazardSurvival

/-- info: 'MathFin.gompertz_cumHazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gompertz_cumHazard

/-! ## CRR → Black–Scholes characteristic-function convergence (the distributional CLT heart) -/

/-- info: 'MathFin.crr_charFun_pow_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_charFun_pow_tendsto

/-- info: 'MathFin.crr_charFun_pow_tendsto_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_charFun_pow_tendsto_gaussian

/-- info: 'MathFin.crr_tendsto_gaussian_inDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crr_tendsto_gaussian_inDistribution

/-! ## Continuous-time first FTAP (discounted GBM price is a Q-martingale) -/

/-- info: 'MathFin.discountedGBM_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_isMartingale

/-! ## Binomial pricing as discounted risk-neutral expectation (CRR→BS price bridge) -/

/-- info: 'MathFin.binomialPrice_eq_integral_convPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_eq_integral_convPow

/-! ## CRR → Black–Scholes call-price convergence (the named theorem) -/

/-- info: 'MathFin.binomialPrice_call_tendsto_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_call_tendsto_bs

/-! ## CRR → Black–Scholes call price in literal closed form `S₀Φ(d₁) − Ke^{−rT}Φ(d₂)` -/

/-- info: 'MathFin.binomialPrice_call_tendsto_bs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_call_tendsto_bs_closed

/-- info: 'MathFin.abs_binomialPrice_call_sub_bs_le_inverse_steps' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.abs_binomialPrice_call_sub_bs_le_inverse_steps

/-- info: 'MathFin.trinomialProb_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trinomialProb_unique

/-- info: 'MathFin.willowBeta_eq_sqrt_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.willowBeta_eq_sqrt_div

/-- info: 'MathFin.CubicSpline.exists_unique_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CubicSpline.exists_unique_moments

/-- info: 'MathFin.convexOn_piecewiseLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_piecewiseLinear

/-! ## Summit A: bounded-derivative continuous-time Itô formula in L² (CLM-identified) -/

/-- info: 'MathFin.ito_formula_L2_bddDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_L2_bddDeriv

/-! ## Summit A′: time-dependent Itô formula in L² (CLM-identified) -/

/-- info: 'MathFin.tendsto_weighted_qv_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_weighted_qv_process

/-- info: 'MathFin.tendsto_ito_remainder_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_ito_remainder_td

/-- info: 'MathFin.ItoIntegralRiemannBridgeTD.itoIntegralCLM_of_bdd_cont_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralRiemannBridgeTD.itoIntegralCLM_of_bdd_cont_td

/-- info: 'MathFin.ito_formula_td_L2_bddDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_td_L2_bddDeriv

/-! ## Localized (exponential-growth) time-dependent Itô formula — the rung-3 unlock to GBM -/

/-- info: 'MathFin.pathIntegral_expGrowth_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pathIntegral_expGrowth_memLp

/-- info: 'MathFin.ito_formula_td_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_td_localized

/-! ## Itô → pricing bridge: geometric Brownian motion decomposed by the Itô integral

`ItoFormulaGBM.lean`: the **first pricing-ward consumer of the analytic Itô tower** (which
until now had none — GBM/BS pricing ran via separate algebraic towers and the Wald
exponential). The localized formula, applied to the *time-localized* GBM exponent
`(t,x) ↦ S₀ exp((m−σ²/2)·φₙ(t) + σx)` (identity on `[0,T]`, globally bounded so the
exp-growth hypotheses hold uniformly in time), yields `ito_formula_gbm`:
`Ŝ(T) − Ŝ(0) =ᵐ itoIntegralCLM gfx + ∫₀ᵀ m·Ŝ ds`. Setting `m = 0`
(`discountedGBM_eq_itoIntegral`) makes the drift vanish — the Itô-integral content of the
discounted-GBM martingale, grounding it on the continuous Itô integral rather than the Wald
exponential. -/

/-- info: 'MathFin.ito_formula_gbm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_gbm

/-- info: 'MathFin.discountedGBM_eq_itoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_eq_itoIntegral

/-! ## Itô formula against a constant-coefficient Itô process

`ItoFormulaItoProcess.lean`: generalizes the GBM decomposition from the exponential value
function to an arbitrary `C³` exponential-growth `f`. For `X_t = X₀ + b·t + σ B_t`,
`ito_formula_itoProcess` gives `f(X_T) − f(X₀) =ᵐ itoIntegralCLM gfx + ∫₀ᵀ (f'(X)·b + ½f''(X)·σ²) ds`
— i.e. `∫ f'(X) dX + ½∫ f''(X)σ² ds`, the diffusion the genuine Itô integral. Same
time-localization of the `b·t` exponent as the GBM case; constant coefficients keep the
diffusion integrand a function of `B`. -/

/-- info: 'MathFin.ito_formula_itoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_itoProcess

/-! ## The time-dependent Itô formula as a process (semimartingale decomposition)

`ItoFormulaProcess.lean`: lifts the terminal Itô formula (a single fixed-horizon `Lp` statement)
to a process identity holding for **every** `t ≤ T`: `f(t,B_t) − f(0,B_0) =ᵐ itoProcessL2Inf t F +
∫₀ᵗ (f_t + ½f_xx) ds`, the stochastic term the genuine Itô-integral *process* — a continuous `L²`
martingale with an everywhere-continuous local-martingale modification. The witness is canonical
(`ito_formula_td_L2_bddDeriv` exposes `gfx =ᵐ [f_x(·,B)]`); the construction is the
zero-extension `exists_fullHorizon_extension` fed to the existing `[0,∞)` horizon-consistency. No
Markov property, no PDE — entirely inside the Itô tower. -/

/-- info: 'MathFin.ito_formula_td_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_td_process

/-! ## Carr–Madan static replication / spanning formula -/

/-- info: 'MathFin.carrMadan_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.carrMadan_spanning

/-- info: 'MathFin.carrMadan_log_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.carrMadan_log_spanning

/-! ## Strike-strip tail bounds -/

/-- info: 'MathFin.IsNormalizedCallPrice.stripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.stripTail_le

/-- info: 'MathFin.Market.IsPricingMeasure.expectedLogStripTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.expectedLogStripTail_le

/-- info: 'MathFin.IsNormalizedCallPrice.putRatio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.putRatio_tendsto

/-- info: 'MathFin.IsNormalizedCallPrice.putRatioSq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.putRatioSq_tendsto

/-- info: 'MathFin.IsNormalizedCallPrice.smallStrikeIntegral_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsNormalizedCallPrice.smallStrikeIntegral_diverge

/-! ## Gamma swap replication and fair strike -/

/-- info: 'MathFin.gammaSwapPayoff_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gammaSwapPayoff_eq_strip

/-- info: 'MathFin.Market.IsPricingMeasure.integral_eq_gammaSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_eq_gammaSwap

/-- info: 'MathFin.Market.IsPricingMeasure.gammaSwapFairStrike_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.gammaSwapFairStrike_eq_integral

/-! ## Binomial martingale representation (market completeness) -/

/-- info: 'MathFin.binomial_martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_martingale_representation

/-! ## Path-1 upgrades (2026-06-04): reduced cores earned to full derivations -/

/-- info: 'MathFin.dotProduct_mulVec_covariance_eq_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covariance_eq_variance

/-- info: 'MathFin.gaussianCVaR_isLeast_ruObjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR_isLeast_ruObjective

/-- info: 'MathFin.survival_probability_eq_Phi_distanceToDefault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survival_probability_eq_Phi_distanceToDefault

/-- info: 'MathFin.newtonStep_quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.newtonStep_quadratic_error

/-- info: 'MathFin.newtonSeq_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.newtonSeq_tendsto_root

/-- info: 'MathFin.snellAux_le_of_supermartingale_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellAux_le_of_supermartingale_of_ge

/-- info: 'MathFin.snellAux_eq_discounted_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellAux_eq_discounted_bermudanPrice

/-- info: 'MathFin.discounted_bermudanPrice_supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_bermudanPrice_supermartingale

/-- info: 'MathFin.discounted_intrinsic_le_bermudanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_intrinsic_le_bermudanPrice

-- Poisson-process theory + Itô-process QV (2026-06-05 full-push round)

/-- info: 'MathFin.PoissonThinning.markedPoissonMeasure_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonThinning.markedPoissonMeasure_eq_prod

/-- info: 'MathFin.PoissonThinning.thinned_streams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonThinning.thinned_streams

/-- info: 'MathFin.PoissonCounting.map_count_eq_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonCounting.map_count_eq_poissonMeasure

/-- info: 'MathFin.PoissonInterarrival.map_firstArrival_eq_expMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonInterarrival.map_firstArrival_eq_expMeasure

/-- info: 'MathFin.PoissonInterarrival.survival_factorizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonInterarrival.survival_factorizes

/-- info: 'MathFin.ItoProcessQV.tendsto_qv_ito_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoProcessQV.tendsto_qv_ito_process

-- Finance layer over the Poisson/QV track (2026-06-06): variance-swap drift
-- immunity, first-to-default additivity, Poisson pgf, Merton jump-diffusion

/-- info: 'MathFin.tendsto_realizedVariance_gbm_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_realizedVariance_gbm_L2

/-- info: 'MathFin.firstToDefault_spread_eq_sum_hazards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.firstToDefault_spread_eq_sum_hazards

/-- info: 'MathFin.PoissonPgf.integral_pow_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonPgf.integral_pow_poissonMeasure

/-- info: 'MathFin.mertonCallTerm_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallTerm_eq_integral

/-- info: 'MathFin.integral_mertonSpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_mertonSpot

/-- info: 'MathFin.merton_put_call_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.merton_put_call_parity

-- Merton dominance + classic display; Markov path law (2026-06-06): jump
-- risk is never free (spot convexity + compensation identity), the
-- Λ′ = Λ(1+k) textbook display (rate-shift identity), and Saporito 1.1.2
-- derived from the pin's Ionescu–Tulcea trajectory kernels

/-- info: 'MathFin.convexOn_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_bsCallFormula_S

/-- info: 'MathFin.bsCallFormula_le_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_le_mertonCallPrice

/-- info: 'MathFin.mertonCallPrice_eq_classic_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_eq_classic_tsum

-- Merton's model derived (2026-10-07): the jump-diffusion terminal price
-- (Gaussian diffusion, Poisson jump count, i.i.d. lognormal jumps) prices to
-- the Poisson mixture that MertonJumpDiffusion defined, through the freezing
-- lemma; and the compound-Poisson MGF with a random claim count

/-- info: 'MathFin.integral_comp_prodMk_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_comp_prodMk_of_indepFun

/-- info: 'MathFin.JumpDiffusionHyp.put_eq_mertonPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.put_eq_mertonPutPrice

/-- info: 'MathFin.JumpDiffusionHyp.discounted_terminal_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.discounted_terminal_merton

/-- info: 'MathFin.compoundPoisson_mgf_of_indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.compoundPoisson_mgf_of_indepFun

-- The Merton Greeks (2026-10-07, issue #129): the Poisson series of
-- Black–Scholes prices differentiated term by term (delta, gamma for the price
-- through deriv, vega), the compensation identity bounding the delta below
-- one, and the shape of the price the signs imply

/-- info: 'MathFin.hasDerivAt_mertonCallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mertonCallPrice_spot

/-- info: 'MathFin.mertonDelta_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonDelta_lt_one

/-- info: 'MathFin.hasDerivAt_deriv_mertonCallPrice_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_mertonCallPrice_spot

/-- info: 'MathFin.hasDerivAt_mertonCallPrice_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_mertonCallPrice_sigma

/-- info: 'MathFin.mertonCallPrice_strictConvexOn_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_strictConvexOn_spot

-- Jump-diffusions with an arbitrary jump law (2026-10-07): the mixing formula
-- (the call is the Black–Scholes price averaged over an independent jump
-- part), the compound-Poisson compensator as the unique drift correction,
-- Merton's general formula, and jump risk is never free (Jensen through a
-- supporting line); integrating out a countable variable and re-associating
-- mutual independence as one lemma each

/-- info: 'MathFin.integral_comp_of_hasLaw_of_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_comp_of_hasLaw_of_countable

/-- info: 'MathFin.jumpDiffusion_call_eq_integral_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_call_eq_integral_bsCallFormula

/-- info: 'MathFin.JumpDiffusionHyp.discounted_terminal_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.discounted_terminal_eq_iff

/-- info: 'MathFin.JumpDiffusionHyp.call_poisson_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_poisson_mixture

/-- info: 'MathFin.bsCallFormula_le_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_le_jumpDiffusion_call

/-- info: 'MathFin.indepFun_prodMk_of_indepFun_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.indepFun_prodMk_of_indepFun_prodMk

/-- info: 'MathFin.le_integral_of_affine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.le_integral_of_affine_le

-- Jumps lift the implied volatility (2026-10-08): strict Jensen through a
-- supporting line and strict spot convexity make jump risk strictly priced;
-- the call tends to the spot as σ → ∞, so the jump-diffusion call has a
-- unique Black–Scholes implied volatility, above σ, for any non-degenerate
-- compensated jump law

/-- info: 'MathFin.lt_integral_of_affine_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lt_integral_of_affine_lt

/-- info: 'MathFin.strictConvexOn_bsCallFormula_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_bsCallFormula_S

/-- info: 'MathFin.tendsto_bsCallFormula_sigma_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_bsCallFormula_sigma_atTop

/-- info: 'MathFin.exists_impliedVol_gt_of_bsCallFormula_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_impliedVol_gt_of_bsCallFormula_lt


/-! ## 2026-11-26: implied volatility for every arbitrage-free price (issue #317) -/

/-- info: 'MathFin.tendsto_bsCallFormula_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_bsCallFormula_sigma_zero

/-- info: 'MathFin.exists_impliedVol_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_impliedVol_of_lt

/-- info: 'MathFin.impliedVol_safeguardedNewton_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_safeguardedNewton_converges

/-- info: 'MathFin.bsCallFormula_safeguarded_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_safeguarded_tendsto_root

/-- info: 'MathFin.impliedVol_defining_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_defining_eq

/-- info: 'MathFin.bisect_tendsto_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bisect_tendsto_root

/-- info: 'MathFin.bsCallFormula_bisect_threshold_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_bisect_threshold_root

/-- info: 'MathFin.impliedVol_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_eq_zero_iff

/-- info: 'MathFin.bsCallFormula_lt_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_lt_S

/-- info: 'MathFin.bsCallFormula_gt_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_gt_intrinsic

/-- info: 'MathFin.impliedVol_eq_zero_iff_not_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_eq_zero_iff_not_mem_Ioo

/-- info: 'MathFin.impliedVol_eq_of_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_eq_of_existsUnique

/-- info: 'MathFin.tendsto_marketCallPrice_sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_marketCallPrice_sigma_zero

/-- info: 'MathFin.impliedVol_eq_model_vol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.impliedVol_eq_model_vol

/-- info: 'MathFin.marketCallPrice_bisect_threshold_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marketCallPrice_bisect_threshold_root

/-- info: 'MathFin.bsCallFormula_lt_jumpDiffusion_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallFormula_lt_jumpDiffusion_call

/-- info: 'MathFin.jumpDiffusion_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_impliedVol_gt

/-- info: 'MathFin.JumpDiffusionHyp.impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.impliedVol_gt

-- The jump-diffusion model exists for every expected jump count and jump law, its call
-- depends only on them, and the discounted price process is a martingale exactly
-- at the compensated drift (2026-10-08)

/-- info: 'MathFin.jumpDiffusionHyp_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionHyp_canonical

/-- info: 'MathFin.JumpDiffusionHyp.call_eq_integral_infinitePi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_eq_integral_infinitePi

/-- info: 'MathFin.martingale_exp_sub_of_indep_increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_exp_sub_of_indep_increments

/-- info: 'MathFin.integral_exp_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_exp_jumpDiffusionIncrementLaw

/-- info: 'MathFin.JumpDiffusionProcess.martingale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.martingale_iff

-- Prices at every date (2026-10-08): given 𝓕_t a payoff at T is the payoff averaged
-- over the increment with X_t frozen (the conditional freezing lemma, also behind the
-- American put's Brownian transitions); the put and the call are their price
-- functions at S_t and T − t; at the compensated drift the call price function is
-- Merton's formula, with implied volatility above σ at every date before maturity

/-- info: 'MathFin.condExp_exp_eq_of_indep_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_exp_eq_of_indep_increment

/-- info: 'MathFin.condExp_comp_prodMk_of_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_comp_prodMk_of_indep

/-- info: 'MathFin.JumpDiffusionProcess.condExp_comp_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_comp_prodMk

/-- info: 'MathFin.JumpDiffusionProcess.condExp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_comp

/-- info: 'MathFin.JumpDiffusionProcess.condExp_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_put

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call

/-- info: 'MathFin.jumpDiffusionCallPrice_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionCallPrice_eq_merton

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call_eq_merton

/-- info: 'MathFin.jumpDiffusionCallPrice_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionCallPrice_impliedVol_gt

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call_impliedVol_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call_impliedVol_gt

-- Gaussian smoothing of the Black–Scholes price; Merton's 1976 series from the
-- general jump-diffusion, and at every date before maturity of the price process (2026-10-08)

/-- info: 'MathFin.integral_bsCallFormula_mul_exp_gaussianReal_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_bsCallFormula_mul_exp_gaussianReal_of_sq

/-- info: 'MathFin.JumpDiffusionHyp.call_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.call_eq_mertonCallPrice

/-- info: 'MathFin.JumpDiffusionProcess.condExp_call_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_call_eq_mertonCallPrice

/-- info: 'MathFin.JumpDiffusionProcess.condExp_put_eq_mertonPutPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.condExp_put_eq_mertonPutPrice

-- Coherence bridges (2026-10-08): Brownian motion with drift is a jump-diffusion
-- without jumps (witnessed on the constructed Brownian motion), so the process
-- results contain Black–Scholes at every date before maturity; Merton's model exists

/-- info: 'MathFin.jumpDiffusionProcess_brownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionProcess_brownian

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.martingale_discounted_iff

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.condExp_call_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.condExp_call_eq_bsCallFormula

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.condExp_put_eq_bsPut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.condExp_put_eq_bsPut

/-- info: 'MathFin.markovPathMeasure_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.markovPathMeasure_cylinder

-- The Laplace exponent (2026-10-08): the log-return's moment-generating function is the
-- Gaussian one times the compound-Poisson one (the actuarial MGF at every order), κ(θ)τ is
-- its cgf; scaling a jump-diffusion scales its characteristics; e^{θX_t − κ(θ)t} is the
-- discounted-price martingale of θX at the rate κ(θ); power claims at each date

/-- info: 'MathFin.JumpDiffusionHyp.mgf_logReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionHyp.mgf_logReturn

/-- info: 'MathFin.cgf_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cgf_id_jumpDiffusionIncrementLaw

/-- info: 'MathFin.jumpDiffusionMeasure_map_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionMeasure_map_jumps

/-- info: 'MathFin.JumpDiffusionProcess.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.const_mul

/-- info: 'MathFin.JumpDiffusionProcess.martingale_iff_exponent_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.martingale_iff_exponent_one

-- The Esscher transform of a jump-diffusion (2026-10-08): the tilted log-return law is the
-- log-return law of the tilted characteristics; at the Esscher condition the call is Merton's
-- formula for the tilted jumps (Merton's 1976 series for lognormal jumps), and without jumps
-- the Black–Scholes price at an explicit Esscher parameter

/-- info: 'MathFin.jumpDiffusionIncrementLaw_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_tilted

/-- info: 'MathFin.existsUnique_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_esscher

/-- info: 'MathFin.integral_call_tilted_eq_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_tilted_eq_merton

/-- info: 'MathFin.integral_call_tilted_eq_mertonCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_tilted_eq_mertonCallPrice

/-- info: 'MathFin.integral_call_tilted_zero_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_call_tilted_zero_eq_bsCallFormula

-- Incompleteness at one date (2026-10-08): call spreads tend to the digital, so call prices at
-- every strike determine the law; the law at one date determines the drift, σ² and the Lévy
-- measure off 0 (for jump laws whose moment-generating function is finite near 0); a change of
-- drift is static Girsanov on the Gaussian factor; so with σ ≠ 0, nontrivial jumps and a physical
-- drift off the compensated one, the Esscher law and the Merton measure's law, both equivalent to
-- the physical law and compensated, price some call differently

/-- info: 'MathFin.tendsto_call_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_call_spread

/-- info: 'MathFin.measure_eq_of_integral_call_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_integral_call_eq

/-- info: 'MathFin.jumpDiffusionIncrementLaw_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_eq_iff

/-- info: 'MathFin.jumpDiffusionIncrementLaw_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_absolutelyContinuous

/-- info: 'MathFin.exists_call_esscher_ne_merton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_call_esscher_ne_merton

-- Digital options and Breeden–Litzenberger with jumps (2026-10-08): where a law has no atom at
-- the strike, the strike derivative of the call price is minus the digital; with σ ≠ 0 and τ > 0
-- the jump-diffusion log-return law is a Gaussian mixture with a continuous density, so the second
-- strike derivative of the call is the discounted density of the price; without jumps that density
-- is lognormalTerminalPDF, read off the uniqueness of derivatives

/-- info: 'MathFin.hasDerivAt_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_integral_call

/-- info: 'MathFin.jumpDiffusionIncrementLaw_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_eq_withDensity

/-- info: 'MathFin.breedenLitzenberger_jumpDiffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.breedenLitzenberger_jumpDiffusion

/-- info: 'MathFin.jumpDiffusionDensity_div_eq_lognormalTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDensity_div_eq_lognormalTerminalPDF

-- Merton's digital and density (2026-10-08): Merton's call series differentiated term by term in
-- the strike gives the Poisson mixtures of Black–Scholes digitals and of lognormal densities; with
-- Gaussian log-jumps they are the digital price (at the compensated drift) and the density of the
-- price (at every drift), read off the uniqueness of derivatives

/-- info: 'MathFin.hasDerivAt_deriv_mertonCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_mertonCallPrice_strike

/-- info: 'MathFin.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalPrice

/-- info: 'MathFin.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDensity_gaussian_div_eq_mertonTerminalPDF

-- Kinks (2026-10-08): the call price is differentiable in the strike exactly where the law has no
-- atom (the spread below the strike tends to the digital at or above it); without a Gaussian part
-- the jump-diffusion law has an atom at bτ, so the call price has a kink at the strike Se^{bτ}

/-- info: 'MathFin.differentiableAt_integral_call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.differentiableAt_integral_call_iff

/-- info: 'MathFin.not_differentiableAt_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_differentiableAt_jumpDiffusionCallPrice_strike

-- The law of the price (2026-10-08): a law f(y) dy maps under y ↦ Seʸ to f(log(K/S))/K dK on
-- (0, ∞); so lognormalTerminalPDF and mertonTerminalPDF are densities of the price as measures and
-- integrate to one

/-- info: 'MathFin.map_mul_exp_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.map_mul_exp_withDensity

/-- info: 'MathFin.lintegral_lognormalTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lintegral_lognormalTerminalPDF_eq_one

/-- info: 'MathFin.lintegral_mertonTerminalPDF_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lintegral_mertonTerminalPDF_eq_one

-- Convexity in the strike (2026-10-08): the call price is convex under any law with a finite mean,
-- and strictly convex where the law charges every interval; with σ ≠ 0 and τ > 0 the jump-diffusion
-- density is positive, so with S > 0 and a finite forward the call price is strictly convex on
-- (0, ∞) for any jump law, and so are the Black–Scholes price and Merton's series. The
-- Black–Scholes convexity is the standard normal case, and gives back the sign of the lognormal
-- density through Breeden–Litzenberger

/-- info: 'MathFin.convexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_integral_call

/-- info: 'MathFin.convexOn_bsCallFormula_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convexOn_bsCallFormula_K

/-- info: 'MathFin.lognormalTerminalPDF_nonneg_via_strike_convexity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lognormalTerminalPDF_nonneg_via_strike_convexity

/-- info: 'MathFin.strictConvexOn_integral_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_integral_call

/-- info: 'MathFin.jumpDiffusionDensity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionDensity_pos

/-- info: 'MathFin.strictConvexOn_jumpDiffusionCallPrice_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_jumpDiffusionCallPrice_strike

/-- info: 'MathFin.strictConvexOn_bsCallFormula_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.strictConvexOn_bsCallFormula_K

/-- info: 'MathFin.mertonCallPrice_strictConvexOn_strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonCallPrice_strictConvexOn_strike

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

/-- info: 'MathFin.integral_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_logContract

/-- info: 'MathFin.integral_logContract_of_integral_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_logContract_of_integral_exp

/-- info: 'MathFin.deriv_jumpDiffusionExponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.deriv_jumpDiffusionExponent_zero

/-- info: 'MathFin.iteratedDeriv_two_jumpDiffusionExponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.iteratedDeriv_two_jumpDiffusionExponent_zero

/-- info: 'MathFin.integral_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_id_jumpDiffusionIncrementLaw

/-- info: 'MathFin.variance_id_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_id_jumpDiffusionIncrementLaw

/-- info: 'MathFin.integral_sq_jumpDiffusionIncrementLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sq_jumpDiffusionIncrementLaw

/-- info: 'MathFin.jumpDiffusion_logContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract

/-- info: 'MathFin.jumpDiffusion_logContract_sub_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract_sub_variance

/-- info: 'Real.exp_lt_quadratic_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.exp_lt_quadratic_of_neg

/-- info: 'Real.exp_le_quadratic_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.exp_le_quadratic_of_nonpos

/-- info: 'MathFin.integral_jumpBias_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_jumpBias_nonpos

/-- info: 'MathFin.integral_jumpBias_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_jumpBias_neg

/-- info: 'MathFin.jumpDiffusion_logContract_le_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract_le_variance

/-- info: 'MathFin.jumpDiffusion_logContract_lt_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusion_logContract_lt_variance

/-- info: 'MathFin.integral_sum_comp_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sum_comp_increment_equipartition

/-- info: 'MathFin.JumpDiffusionProcess.integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.integral_sum_sq_increment_equipartition

/-- info: 'MathFin.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.tendsto_integral_sum_sq_increment_equipartition

/-- info: 'MathFin.JumpDiffusionProcess.hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.hasLaw

/-- info: 'MathFin.JumpDiffusionProcess.integral_logContract_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.integral_logContract_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.tendsto_logContract_sub_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.logContract_le_realizedVariance_of_martingale

/-- info: 'MathFin.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusionProcess.logContract_lt_realizedVariance_of_martingale

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.logContract_realizedVariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.logContract_realizedVariance

/-- info: 'MathFin.mertonJump_logContract_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mertonJump_logContract_variance

-- Blueprint-spine closure (2026-06-06): every spine node is axiom-pinned.
-- Gap found by tests/test_values.py::test_blueprint_spine_is_audited on its
-- first run — seven tagged headliners (including bs_identity, the magic
-- identity itself) had no guard.

/-- info: 'MathFin.WienerIntegralL2.wiener_assembly_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.wiener_assembly_isometry

/-- info: 'MathFin.ItoIntegralCLM.itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCLM.itoIntegralCLM

/-- info: 'MathFin.discrete_ito_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discrete_ito_formula

/-- info: 'MathFin.hasLaw_esscher_tilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasLaw_esscher_tilt

/-- info: 'MathFin.BSCallHyp.of_isPreBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BSCallHyp.of_isPreBrownian

/-- info: 'MathFin.bs_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_identity

/-- info: 'MathFin.margrabe_exchange_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.margrabe_exchange_price

/-- info: 'MathFin.margrabe_exchange_price_numeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.margrabe_exchange_price_numeraire

-- Values round 6 (2026-06-09): Andre's reflection-principle counting
-- bijection (Models/Binomial/PathReflection.lean), wired to the corpus as
-- `mf-reflection-principle-counting`.

/-- info: 'MathFin.reflectionPrincipleEquivBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.reflectionPrincipleEquivBelow

-- Summit B / B1a (2026-06-10): the elementary Itô integral, viewed as a process
-- `t ↦ (V●B)_t`, is an adapted L² martingale
-- (Probability/Brownian/Ito/Filtered/CommonProcessMartingale.lean). Infrastructure for the
-- gated Girsanov/Lévy/martingale-representation/SDE cluster; no corpus entry
-- yet (the `full` entry lands with B1b, the general integrand).

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_adaptedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_adaptedAt

/-- info: 'MathFin.FilteredIto.CommonProcess.condExp_adapted_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.condExp_adapted_mul_increment

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isMartingale

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isometry_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isometry_time

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcessLp_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcessLp_l2_continuous

-- Summit B / B3 (2026-06-13): the elementary Itô integral as a continuous LOCAL
-- MARTINGALE — pathwise continuity (given continuous Brownian paths) + Degenne's
-- `Martingale.IsLocalMartingale` (`Probability/Brownian/Ito/Filtered/CommonProcessLocalMartingale.lean`).
-- The localization entry point; consumes the upstream local-martingale class.

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_pathContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_pathContinuous

/-- info: 'MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isLocalMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonProcess.itoSimpleProcess_isLocalMartingale

-- Summit B / B1b (2026-06-12): the GENERAL-integrand Itô integral
-- `(φ●B)_t = ∫₀ᵗ φ dB` for `φ ∈ L2Predictable[0,T]`, built by extending B1a's
-- t-process along the dense `simpleAssemblyT` (`Probability/Brownian/Ito/ItoIntegralProcessGeneral.lean`).
-- The key identity `(φ●B)_t = E[∫₀ᵀ φ dB | 𝓕_t]` gives the L² martingale property,
-- a.e.-adaptedness, the contraction and terminal Itô isometry, and L²-continuity.
-- The explicit time-indexed isometry E[(φ●B)_t²] = ∫₀ᵗ E[φ²] ds is deferred.

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_eq_condExpL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_eq_condExpL2

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_isMartingale

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_aeStronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_aeStronglyMeasurable

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_le

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_terminal

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_l2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_l2_continuous

-- The deferred per-`t` Itô isometry `E[(φ●B)_t²] = ∫_{(0,t]×Ω} φ²`
-- (`Probability/Brownian/Ito/ItoIntegralProcessIsometry.lean`), proved by density-transferring the
-- band-restricted simple-process isometry against the band-truncation CLM.
/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_sq

-- Covariation of Itô integrals (2026-06-23): the BILINEAR Itô isometry. The Itô
-- integral, bundled as a `LinearIsometry` (`itoIsometry`), preserves the
-- L²-inner product (`LinearIsometry.inner_map_map`, polarization of the norm
-- isometry), giving `𝔼[(∫φ dB)(∫ψ dB)] = ⟪φ, ψ⟫` and, on the diagonal, the Itô
-- isometry itself (`Probability/Brownian/Ito/ItoIntegralCovariation.lean`). The bilinear
-- completion of B1 and the covariance backbone for covariance-swap pricing.

/-- info: 'MathFin.ItoIntegralCovariation.itoIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCovariation.itoIsometry

/-- info: 'MathFin.ItoIntegralCovariation.inner_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCovariation.inner_itoIntegralCLM

/-- info: 'MathFin.ItoIntegralCovariation.covariation_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCovariation.covariation_itoIntegralCLM

/-- info: 'MathFin.ItoIntegralCovariation.variance_itoIntegralCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralCovariation.variance_itoIntegralCLM

-- Continuous modification of the general-integrand Itô process (2026-06-26): the
-- first PATHWISE-regularity result for the general integrand and the tower→pricing
-- gate. Simple approximants `Vₙ ● B` (B3-continuous) are a.s.-uniformly Cauchy on
-- `[0,T]` (Doob's continuous-time maximal inequality + Borel–Cantelli on a fast
-- subsequence), so their uniform limit `itoContinuousMod` is pathwise continuous,
-- equals the L² process `itoProcessCLM T t φ` a.e. at every `t ≤ T` (a modification,
-- via `tendstoInMeasure_ae_unique`), and is bundled by `exists_continuous_modification_itoProcess`
-- (`Probability/Brownian/Ito/ItoIntegralProcessContinuousModification.lean`). Non-redundant: Degenne's
-- general càdlàg modification is `sorry`-backed, and this L²+Doob route yields a
-- genuinely continuous (not merely càdlàg) version.

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.itoContinuousMod_modification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.itoContinuousMod_modification

/-- info: 'MathFin.FilteredIto.CommonContinuous.itoContinuousMod_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonContinuous.itoContinuousMod_continuousOn

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.exists_continuous_modification_itoProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.exists_continuous_modification_itoProcess

-- The IsLocalMartingale follow-on (`Probability/Brownian/Ito/ItoIntegralProcessLocalMartingaleGeneral.lean`):
-- the everywhere-continuous representative of the modification, adapted to the
-- NULL-AUGMENTED Brownian filtration `𝓕ᴮ ⊔ 𝓝`, is a genuine `IsLocalMartingale`.
-- The measure-theoretic heart is `condExp_sup_nulls` — conditioning on the null
-- augmentation agrees a.e. with conditioning on `𝓕ᴮ` (proved via the σ-algebra crux
-- `exists_ae_eq_of_sup_nulls`), which transfers the L² martingale property to the
-- a.e.-defined modification while repairing it into an everywhere-continuous adapted
-- process — the `∀ ω, IsCadlag` hypothesis of Degenne's `Martingale.IsLocalMartingale`.
/-- info: 'MathFin.ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification

-- The Itô integral of an unbounded continuous adapted integrand
-- (`Probability/Brownian/Ito/ItoIntegralLocalisedLocalMartingale.lean`): `localItoIntegral` is, up to
-- indistinguishability on `[0, T]`, a continuous `IsLocalMartingale` for the null-augmented
-- Brownian filtration, localised by the exit times of `σ` (closed hit set, so stopping times of
-- the raw filtration). Up to `exitTime σ N` it is the clipped integral `M^N`, a martingale.
/-- info: 'MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_localItoIntegral

-- The Itô integral of a predictable integrand with almost surely continuous paths
-- (`Probability/Brownian/Ito/ItoIntegralLocalisedPredictable.lean`): `predItoIntegral` glues the `L²` integrals
-- of the clipped integrands at a level read on a countable dense set of times; it is the limit in
-- probability of its Riemann sums (`ItoIntegralPredictableRiemann`), indistinguishable integrands
-- have indistinguishable integrals, and it has a continuous local-martingale version for the
-- null-augmented filtration, localised by the exit times of a repaired version of `σ`.
/-- info: 'MathFin.ItoIntegralLocalised.ae_predItoIntegral_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.ae_predItoIntegral_congr

/-- info: 'MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_predItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.exists_continuous_localMartingale_predItoIntegral

-- `∫ w dM = ∫ w σ dB` for `M = localItoIntegral σ`: the Riemann–Stieltjes sums of a predictable,
-- almost surely continuous weight against `M` converge in probability to `predItoIntegral (w σ)`.
/-- info: 'MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannStieltjes_localItoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannStieltjes_localItoIntegral

-- Itô's formula as an identity of processes (`Probability/Brownian/Ito/ItoFormulaAdaptedProcess.lean`): almost
-- surely, at every `t ∈ [0, T]` at once, `f(t, X_t) = f(0, x₀) + ∫₀ᵗ (…) ds + (∫ f_x(·, X) σ dB)_t`
-- with unbounded continuous adapted `σ`, `b`; the stochastic term is a continuous local martingale
-- for the null-augmented filtration. No Doob–Meyer theorem is used.
/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_process

/-- info: 'MathFin.ItoFormulaAdapted.exists_localMartingale_ito_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.exists_localMartingale_ito_formula

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_C2_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_C2_process

-- The [0,∞) crown (`Probability/Brownian/Ito/ItoIntegralProcessLocalMartingaleInfinite.lean`): the per-horizon
-- continuous local martingales are glued — horizon consistency (`itoProcessL2Inf_eq_itoProcessCLM`,
-- itself resting on the `[0,T]` `SimpleProcess` clamp) makes each a modification of the SAME
-- unbounded-horizon process, and `indistinguishable_of_modification_on` agrees them on overlaps —
-- into a single everywhere-continuous local martingale on the WHOLE half-line, whose martingale
-- property is the GLOBAL `itoProcessL2Inf_isMartingale` through `condExp_sup_nulls` (no horizon clamp).
/-- info: 'MathFin.ItoLocalMartingaleInfinite.exists_continuous_localMartingale_modification_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoLocalMartingaleInfinite.exists_continuous_localMartingale_modification_infinite

/-! ## Finite-Ω Fundamental Theorem of Asset Pricing (Harrison–Pliska, 2026-06-25) -/

-- The separating-dual kernel (`Pricing/Duality/ConvexSeparation.lean`): a finite-dim
-- subspace disjoint from the standard simplex admits a strictly-positive
-- annihilating dual (finite-dimensional geometric Hahn–Banach). The geometric
-- core shared by the single- and multi-period FTAP backward directions.
/-- info: 'MathFin.exists_pos_dual_of_disjoint_stdSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_pos_dual_of_disjoint_stdSimplex

-- The cone-separation root (`Pricing/Duality/ConvexDuality.lean`): a closed convex
-- CONE disjoint from the standard simplex admits a strictly-positive functional
-- that is `≤ 0` on the cone (finite-dimensional geometric Hahn–Banach). Generalizes
-- the separating-dual kernel from a subspace (two-sided `= 0`) to a cone (one-sided
-- `≤ 0`); the geometric heart shared by the FTAP gains cone, the coherent-risk
-- acceptance cone, and the superhedging super-replication cone.
/-- info: 'MathFin.exists_pos_separating_of_cone_disjoint_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_pos_separating_of_cone_disjoint_simplex

/-- info: 'MathFin.exists_separating_of_not_mem_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_separating_of_not_mem_cone

/-- info: 'MathFin.coherentRisk_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coherentRisk_isLUB

/-- info: 'MathFin.worstCase_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.worstCase_isLUB

/-- info: 'MathFin.emm_le_superReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.emm_le_superReplication

-- The Bayes change-of-measure engine (`Probability/Martingales/ChangeOfMeasure.lean`): `Z` and
-- `Z·D` both `P`-martingales ⇒ `D` is a `Q`-martingale on `[0,T]` for `Q = withDensity Z_T`.
-- The abstract kernel of Girsanov, no stochastic calculus — only conditional expectations.
/-- info: 'MathFin.changeOfMeasure_setIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.changeOfMeasure_setIntegral_eq

-- Black–Scholes EMM via Girsanov (`Pricing/Girsanov.lean`): the discounted stock is a
-- martingale under the tilted measure `Q = withDensity(exp(−θX_T − ½θ²T))` — the risk-neutral
-- measure as an explicit change of measure, retiring the Wald shortcut. Consumes the engine.
/-- info: 'MathFin.bs_discounted_isQMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_discounted_isQMartingale

-- The same measure as an equivalent martingale measure of the continuous-market frame, at the
-- horizon `T` (`IsEMM`).
/-- info: 'MathFin.bs_discounted_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_discounted_isEMM

-- Multi-state single-period FTAP, now a biconditional (`FTAPMultiState.lean`):
-- the backward direction (no arbitrage ⟹ EMM) via the separating-dual kernel.
/-- info: 'MathFin.hasEMM_multi_iff_not_hasArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasEMM_multi_iff_not_hasArbitrage

-- Finite-Ω multi-period FTAP (`FTAPDiscrete.lean`): NoArbitrage ⟺ ∃ EMM, the
-- finite case of Dalang–Morton–Willinger. Backward via global separation of the
-- attainable-gains subspace from the simplex; forward via transform telescoping.
/-- info: 'MathFin.ftap_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ftap_discrete

-- Variance-optimal hedging (`VarianceOptimalHedge.lean`): in a finite-state market with an EMM
-- the hedge is the unique L²(Q) projection of the claim on the gains.
/-- info: 'MathFin.existsUnique_isVarianceOptimal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_isVarianceOptimal

-- Bermudan swaptions and callable bonds (`Models/Rates/BermudanClaims.lean`): an exercise claim is
-- worth the expected Snell envelope of its discounted reward.
/-- info: 'MathFin.Contracts.bermudanValue_eq_integral_snellEnvelope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.bermudanValue_eq_integral_snellEnvelope

-- General-Ω one-period FTAP (`FTAPOnePeriod.lean`): NoArbitrage ⟺ ∃ EMM for a
-- scalar L⁰ return on an arbitrary probability space (Föllmer–Schied §1.2 /
-- one-period DMW). A corollary of the vector theorem at `F = ℝ` (the logistic tilt
-- below) — no Hahn–Banach, no Kreps–Yan.
/-- info: 'MathFin.OnePeriod.ftap_one_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OnePeriod.ftap_one_period

-- General-Ω one-period FTAP, d assets (`FTAPOnePeriodVector.lean`): NoArbitrage ⟺ ∃ EMM
-- for a non-redundant ℝᵈ-valued L⁰ return on an arbitrary probability space. Backward via
-- the explicit Esscher / minimal-divergence density z = σ⟪θ₀,Y⟫ minimising the softplus
-- potential — no Hahn–Banach, no L⁰-cone closedness, no measurable selection.
/-- info: 'MathFin.OnePeriodVector.ftap_one_period_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.OnePeriodVector.ftap_one_period_vector

/-! ## Itô → pricing bridge: the deterministic-integrand Wiener integral is Gaussian

`WienerIntegralGaussian.lean`: a deterministic-integrand Itô integral
`∫ f dB` is `gaussianReal 0 ‖f‖²` (charFun route: simple-process Gaussianity +
density + Lévy / `Measure.ext_of_charFun`). Its first pricing consumer is the
Vasicek terminal law (`VasicekSDEGaussian.lean`): the SDE solution
`r_T = mean + σ ∫₀ᵀ e^{−κ(T−s)} dB_s` has the posited law `N(mean, σ²(1−e^{−2κT})/(2κ))`,
**derived** rather than assumed — the first Itô-tower consumer in FixedIncome. -/

/-- info: 'MathFin.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.wienerIntegralLp_map_eq_gaussianReal

/-- info: 'MathFin.vasicekShortRate_hasLaw_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vasicekShortRate_hasLaw_gaussian

/-! ## The Brownian exit times as a localizing sequence — the localization engine

`ExitTime.lean`: the exit times `τ_N = inf {t : N ≤ |B_t|}` of the closed exterior form the
repo's first genuine `IsLocalizingSequence` (`isLocalizingSequence_exitTime`). Each `τ_N` is a
stopping time for the **raw** Brownian filtration (`isStoppingTime_exitTime`) — the closed
exterior makes `{τ_N ≤ i}` the attained-`sInf` event, a rational `⋂ₘ⋃_{q≤i}` measurable in
`𝓕_i` with **no right-continuity** (the open-exterior route would need `𝓕_{i⁺}`, i.e. Blumenthal).
Monotone in `N` and escaping to `⊤` a.s. (continuous paths bounded on compacts), it is the
localization machinery that lifts the bounded-derivative Itô formula toward unbounded
coefficients (Summit C). -/

/-- info: 'MathFin.isStoppingTime_exitTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isStoppingTime_exitTime

/-- info: 'MathFin.isLocalizingSequence_exitTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLocalizingSequence_exitTime

/-! ## The unrestricted-`C²` Itô formula via stopping-time localization (Summit C)

`ItoFormulaUnrestrictedLocMart.lean`: for a general `C²` `f` (`f_t`, `f_x`, `f_xx` with `HasDerivAt` witnesses, all four of
`f, f_t, f_x, f_xx` jointly continuous, **no** growth or boundedness hypothesis), the compensated process
`M_t = f(t,B_t) − f(0,B_0) − ∫₀ᵗ drift` is everywhere-continuous, satisfies the Itô identity by
construction, and is a genuine `IsLocalMartingale` on the null-augmented Brownian filtration
(`ito_formula_unrestricted`) and a **continuous local martingale in explicit form**
(`ito_formula_unrestricted_local`): a localizing sequence `σ_N = min(τ_N, N) ↑ ⊤` plus per-`N`
continuous **true** martingales `Mₙ` agreeing with `M` on the stochastic interval `{t ≤ σ_N}`.
Both come from `martingale_stoppedProcess_itoResidual`: `M` stopped at `σ_N` is a bounded
(`|B| ≤ N`, `t ≤ N`) local martingale, because it is indistinguishable from the continuous local
martingale of Itô's formula for the Itô process `B` (`σ = 1`, `b = 0`; `B` is `localItoIntegral` of
`1`, `ae_localItoIntegral_one_eq`), stopped; a bounded local martingale is a martingale. `M` is
adapted (`residual_stronglyMeasurable`), the drift integral being `𝓕_t`-measurable
(`driftPrimitive_stronglyMeasurable`: time-clamping the integrand, Carathéodory,
`StronglyMeasurable.integral_prod_right`). -/

/-- info: 'MathFin.ito_formula_unrestricted_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_unrestricted_local

/-- info: 'MathFin.ito_formula_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ito_formula_unrestricted

/-! ## SDE existence & uniqueness — the Picard fixed point (#44)

The strong solution of `dX = b(X)dt + σ(X)dB` is the unique fixed point of the Picard iterate
`Φ(X) = η + ∫₀ᵗ b(X)ds + ∫₀ᵗ σ(X)dB` on the predictable `L²` space `E`. `picardMap_contraction` is
the a priori contraction estimate `‖Φ X − Φ Y‖ ≤ (T·L_b + √T·L_σ)·‖X − Y‖` (drift operator norm `T` ×
Cauchy–Schwarz, Itô operator norm `√T` × isometry); `picardMap_exists_unique_fixedPoint` obtains
existence and uniqueness via Banach's theorem. Both stand on the assembled Itô/drift operators. -/

/-- info: 'MathFin.SDEExistence.picardMap_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.picardMap_contraction

/-- info: 'MathFin.SDEExistence.picardMap_exists_unique_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.picardMap_exists_unique_fixedPoint

/-! ## SDE strong-solution uniqueness — the L²-energy Grönwall argument (#19)

The uniqueness half of Theorem 8.2.5, now a genuinely *derived* theorem rather than an assumed
field. `gronwall_zero_of_le_const_mul_integral` is the reusable integral Grönwall (`g ≥ 0`,
`g t ≤ K·∫₀ᵗ g` on `[0,b]` ⟹ `g ≡ 0`), obtained from Mathlib's differential
`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` fed the primitive `G t = ∫₀ᵗ g` (FTC).
`sde_pathwise_uniqueness` runs the `L²`-energy method: `E t = 𝔼[(Xₜ−Yₜ)²]` satisfies
`E t ≤ (2·Cdrift·t + 2·Cdiff)·∫₀ᵗ E` on `[0, T]` and Grönwall forces `E ≡ 0`.
`IsL2SolutionPair.uniqueness` is the packaged Theorem 8.2.5 (uniqueness) on a horizon `[0, T]`:
the drift energy bound is *derived* from Lipschitz `μ` (via `drift_energy_le`, Cauchy–Schwarz +
Tonelli), the diffusion bound is a hypothesis, and `IsL2SolutionPair.uniqueness_ito` derives it
from the Itô isometry when the diffusion term is the Itô integral of `σ`. -/

/-- info: 'MathFin.gronwall_zero_of_le_const_mul_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gronwall_zero_of_le_const_mul_integral

/-- info: 'MathFin.sde_pathwise_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sde_pathwise_uniqueness

/-- info: 'MathFin.IsL2SolutionPair.uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsL2SolutionPair.uniqueness

/-! ## SDE pathwise existence — the E-fixed point as a sample-path process (#19 → existence bridge)

`SDEExistence` produced the strong solution as the abstract `L²` fixed point `picardSolution ∈ E`;
this bridge realizes it as a genuine *pathwise* process. `driftContinuousMod_tendsto` is the drift
analog of `itoContinuousMod_tendsto`: the elementary drifts `∫₀ᵗ Vₙ ds` converge a.e. — via a direct
Chebyshev maximal bound (no martingale, unlike the Itô side's Doob inequality) plus Borel–Cantelli.
`driftProcessAssembled_coeFn` is the crux: the abstract `extendOfNorm` drift operator's `coeFn` equals
that pointwise `limUnder` a.e. — two convergences of `driftSimpleProcessLp Vₙ` (CLM-continuity to the
operator, and a.e. to the pathwise limit, the latter lifted from per-slice to the trim measure through
the predictable-measurable convergence set) are unique in measure on the finite trim space.
`sde_pathwise_decomposition` slices the fixed-point equation `X = Φ(X)` into the sample-path identity
`X_t(ω) = η(ω) + driftContinuousMod(b∘X)_t(ω) + itoContinuousMod(σ∘X)_t(ω)`. -/

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_tendsto

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.driftProcessAssembled_coeFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.driftProcessAssembled_coeFn

/-- info: 'MathFin.SDEExistence.sde_pathwise_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.sde_pathwise_decomposition

/-! ## SDE pathwise drift — the honest single Lebesgue integral (#33)

The drift term of the pathwise solution, refined from the abstract `limUnder` to the recognizable
integral. `driftContinuousMod_eq_setIntegral` proves `driftContinuousMod g t ω = ∫₀ᵗ ⇑g(s,ω) ds` a.e.
for every `t ≤ T`: the elementary drifts `∫₀ᵗ Vₙ ds` converge to `driftContinuousMod` (Layer 2), and the
ω-slice energies `Dₙ(ω) = ∫₀ᵀ(⇑Vₙ − ⇑g)² ds` decay in `L¹(μ)` (`= ‖simpleAssemblyT Vₙ − g‖²`,
`drift_slice_energy_eq`, Tonelli through the trim↔product transfer), so a subsequence has `Dₙₖ(ω) → 0`
a.e., whence the interval Cauchy–Schwarz `|∫₀ᵗ(⇑Vₙₖ − ⇑g)| ≤ √(T·Dₙₖ(ω)) → 0` matches the limits.
`sde_pathwise_drift_eq_setIntegral` specializes it to `b∘X`, giving the strong solution's drift as
`∫₀ᵗ b(X_s(ω)) ds`. -/

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.drift_slice_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.drift_slice_energy_eq

/-- info: 'MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral

/-- info: 'MathFin.SDEExistence.sde_pathwise_drift_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.sde_pathwise_drift_eq_setIntegral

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

/-- info: 'MathFin.changeOfNumeraire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.changeOfNumeraire

/-- info: 'MathFin.numeraireMeasure_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.numeraireMeasure_isProbabilityMeasure

/-- info: 'MathFin.stockNumeraire_exercise_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stockNumeraire_exercise_probability

/-- info: 'MathFin.numeraireMeasure_rnDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.numeraireMeasure_rnDeriv

/-- info: 'MathFin.numeraireMeasure_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.numeraireMeasure_absolutelyContinuous

/-- info: 'MathFin.numeraireMeasure_absolutelyContinuous'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.numeraireMeasure_absolutelyContinuous'

/-! ## Two further numéraire seams: the Kelly portfolio ⟹ EMM, and the exchange option

`kellyNumeraire_isRiskNeutral` is the discrete numéraire-*portfolio* ⟹ EMM identity: the
growth-optimal (Kelly) wealth, used as deflator, turns the physical measure into the
risk-neutral one (`q₊·b + q₋·(−1) = 0`), the `p`-independence being the Kelly first-order
condition. `exchangeOption_numeraire_price` exhibits Margrabe's `S²`-numéraire valuation
as a genuine `changeOfNumeraire` instance (`X` = the exchange payoff, `N = S²`). -/

/-- info: 'MathFin.kellyNumeraire_isRiskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyNumeraire_isRiskNeutral

/-- info: 'MathFin.exchangeOption_numeraire_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exchangeOption_numeraire_price

/-! ## Gaussian exercise tilt and two-factor rates

The exercise probability under the normalized Gaussian weight is `Φ(bsd2 + σ₂ρ√T)`.
The two-factor bond price is an exponential moment of integrated Gaussian rates. The coupon
bond prices follow through `value_fixedFlows_twoFactor`. -/

/-- info: 'MathFin.gaussianTilt_exercise_probability' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianTilt_exercise_probability

/-- info: 'MathFin.twoFactorBondPrice_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.twoFactorBondPrice_eq

/-- info: 'MathFin.twoFactorBondPrice_affine' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.twoFactorBondPrice_affine

/-- info: 'MathFin.twoFactorBondPrice_independent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.twoFactorBondPrice_independent

/-- info: 'MathFin.Contracts.twoFactorZeroCurve_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.twoFactorZeroCurve_eq

/-- info: 'MathFin.Contracts.value_fixedFlows_twoFactor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_fixedFlows_twoFactor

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

/-- info: 'MathFin.isBrownianOn_of_expMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isBrownianOn_of_expMartingale

/-- info: 'MathFin.hasIndepIncrements_of_expMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasIndepIncrements_of_expMartingale

/-- info: 'MathFin.Btheta_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isBrownianOn

/-- info: 'MathFin.Btheta_simple_isBrownianOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_simple_isBrownianOn

/-- info: 'MathFin.Btheta_isBrownianOn_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isBrownianOn_adapted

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

/-- info: 'MathFin.ae_zero_of_nonneg_of_integral_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ae_zero_of_nonneg_of_integral_zero

/-- info: 'MathFin.ContinuousMarket.isEMM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ContinuousMarket.isEMM_noArbitrageSimple

/-- info: 'MathFin.discountedGBM_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_isEMM

/-- info: 'MathFin.discountedGBM_noArbitrageSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discountedGBM_noArbitrageSimple

/-! ### Martingale representation, and the completeness it buys

The Itô integral `φ ↦ ∫₀ᵀ φ dB` is an isometry (`itoIsometry`, audited above); these theorems
identify its IMAGE exactly as the centered `𝓕ᴮ_T`-measurable part of `L²(μ)`. Surjectivity of an
isometry is a *totality* statement about its range, and it is proved as one: the range is closed
(the isometric image of a complete space) hence orthogonally complemented, so a centered
`𝓕ᴮ_T`-measurable `F` splits as `y + z` with `z ⊥ range`; `z` inherits measurability and centering,
so it is orthogonal to every step-integrand Doléans exponential (`stepDoleans_sub_one_mem_range`
puts `D − 1` in the range, centering kills the leftover `1`), and Wiener-exponential totality
(`eq_zero_of_orthogonal_stepDoleans`) forces `z = 0`. No Malliavin calculus, no adapted-integrand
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

/-- info: 'MathFin.itoIntegralCLM_surjective_onto_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.itoIntegralCLM_surjective_onto_centered

/-- info: 'MathFin.exists_itoIntegral_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_itoIntegral_representation

/-- info: 'MathFin.martingale_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_representation

/-- info: 'MathFin.exists_replicating_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_replicating_strategy

/-- info: 'MathFin.measure_eq_of_pricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_eq_of_pricesGainsAtZero

/-! ### Downside performance metrics (#73)

The finite-state Omega identity, finite-path maximum drawdown, and Calmar
scaling law are audited here as one public acceptance bundle. -/

/-- info: 'MathFin.downsideMetrics_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.downsideMetrics_bundle

/-! ### von Neumann–Morgenstern expected utility (#178)

The layer beneath `Risk.UtilityDerivation`, which takes the expected-utility form as
given: lotteries with their mixture algebra, affinity of the expected-utility functional in
the mixture (the pivot — every axiom below is a corollary of it), the vNM axioms verified for
the induced preference, and cardinal uniqueness under positive affine rescaling. Soundness
half only: the representation theorem (axioms ⟹ ∃u) is deliberately out of scope, and the
module doc says so. -/

/-- info: 'MathFin.expectedUtility_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility_mix

/-- info: 'MathFin.prefersEU_affine_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prefersEU_affine_invariant

/-! ### The Itô chain rule, the integral against a price, and the pricing measure

The phase that closed the `∫ φ dS` gap `MarketCompleteness` recorded. For a driver `φ` and
`M = φ●B`, the integral against `M` is built on the bracket-weighted `L²(φ²·trim_T)` and the
**chain rule** identifies it with `∫ ψφ dB`; the **band identity** `∫ Z·1_{(a,b]} dM =
Z·(M_b − M_a)` is what makes that construction the stochastic integral against `M` rather than
a name for a formula, and the weighted **density** theorem is what a dense family of such bands
requires. The conditional-density argument first treats measures with square-integrable
densities. For an Itô price with nonzero volatility almost everywhere, the bounded change
of law argument below extends the identification on terminal events to every dominated
probability making the stopped price a martingale. Integration against general
semimartingales remains open. -/

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral

/-- info: 'MathFin.ItoIntegralAgainstMartingale.norm_itoIntegralAgainstCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.norm_itoIntegralAgainstCLM

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_elementary

/-- info: 'MathFin.ItoIntegralAgainstMartingale.simpleAssemblyOfMeasure_eq_sum_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.simpleAssemblyOfMeasure_eq_sum_bands

/-- info: 'MathFin.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PredictableDensityGeneral.simpleAssembly_sqWeight_denseRange

/-- info: 'MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price

/-- info: 'MathFin.PricingMeasureL2Density.pricesGainsAtZero_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricingMeasureL2Density.pricesGainsAtZero_of_density

/-- info: 'MathFin.PricingMeasureL2Density.measure_eq_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricingMeasureL2Density.measure_eq_of_density

/-! ### The coherence pass over the chain-rule tower (2026-08-16)

Three things the first pass left. The band identity is now **summed** over a whole simple
process, so uniqueness can be stated against the written-out Riemann–Stieltjes sums rather than
against agreement with the integral being characterised. The construction is shown **closed under
itself**: `d⟨ψ●M⟩ = ψ² d⟨M⟩`. And the price gets an **adapted** version — `Martingale` requires
adaptedness pointwise, while the `Lp`-valued `pricePath` supplies only its a.e. version, so the
pricing-measure theorems were conditioned on a hypothesis with no exhibited witness;
`exists_density_price_martingale` is that witness, the price-side counterpart of
`pricesGainsAtZero_self`. -/

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_simpleProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_simpleProcess

/-- info: 'MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_unique_of_riemannStieltjes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.itoIntegralAgainst_unique_of_riemannStieltjes

/-- info: 'MathFin.ItoIntegralAgainstMartingale.bracketMeasure_mulLI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralAgainstMartingale.bracketMeasure_mulLI

/-- info: 'MathFin.LpMulIsometry.sqWeight_sqWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LpMulIsometry.sqWeight_sqWeight

/-- info: 'MathFin.FilteredIto.CommonL2.uncurry_ae_eq_sum_rectTerm_of_ae_fst_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonL2.uncurry_ae_eq_sum_rectTerm_of_ae_fst_ne_zero

/-- info: 'MathFin.MarketCompletenessInPrice.exists_adapted_price_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MarketCompletenessInPrice.exists_adapted_price_martingale

/-- info: 'MathFin.PricingMeasureL2Density.exists_density_price_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricingMeasureL2Density.exists_density_price_martingale

/-! ### The contracts tower: pricing by composition, not by a third integral (2026-08-17)

`MathFin/Contracts/` (the language in `Core`, `Adapted` and `Pricing`; the instruments in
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

/-- info: 'MathFin.Contracts.cappedCall_payoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.cappedCall_payoff_eq

/-- info: 'MathFin.Contracts.BlackScholes.value_cappedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_cappedCall

/-- info: 'MathFin.Contracts.tendsto_binomial_value_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.tendsto_binomial_value_europeanCall

/-- info: 'MathFin.Contracts.Binomial.pathPV_eq_value_add_gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.pathPV_eq_value_add_gains

/-- info: 'MathFin.Contracts.value_europeanCall_sub_put_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_europeanCall_sub_put_of_martingale

/-- info: 'MathFin.Contracts.value_payerSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_payerSwap

/-- info: 'MathFin.Contracts.Binomial.valueAtRisk_hedged_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.valueAtRisk_hedged_eq_zero

/-! ### The bracket is conditional (2026-08-27)

`MathFin/Probability/Martingales/PointwiseBracket.lean` closes the rung above `norm_sq_increment_eq_bracket`:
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
increasing process; and no pathwise quadratic variation is constructed. -/

/-- info: 'MathFin.PointwiseBracket.condExp_band_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PointwiseBracket.condExp_band_second_moment

/-! ### The bracket is adapted, and compensates `M²` (2026-08-28)

`MathFin/Probability/Martingales/BracketCompensator.lean` supplies the adaptedness `PointwiseBracket`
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

/-- info: 'MathFin.BracketCompensator.bracketProcess_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BracketCompensator.bracketProcess_adapted

/-- info: 'MathFin.BracketCompensator.condExp_sq_sub_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BracketCompensator.condExp_sq_sub_bracket

/-! ### Glosten-Milgrom adverse selection (2026-09-01)

`MathFin/Markets/Microstructure/GlostenMilgrom.lean` derives the bid-ask spread from adverse selection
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

/-- info: 'MathFin.Execution.cond_buy_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.cond_buy_high

/-- info: 'MathFin.Execution.cond_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.cond_real_eq

/-- info: 'MathFin.Execution.spread_pos_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.spread_pos_of_model

/-- info: 'MathFin.Execution.spread_junk_at_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.spread_junk_at_corner

/-- info: 'MathFin.Execution.spread_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.spread_pos_witness

/-! ## American put option exercise-boundary geometry -/

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualAmericanPut_market

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_dividendPutSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_dividendPutSolution

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalMarketPrice_contDiffOn_one

/-- info: 'MathFin.BlackScholes.AmericanPut.Geometry.brownianUsualMarketExerciseBoundary_strictConvexOn_afterDeadline'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Geometry.brownianUsualMarketExerciseBoundary_strictConvexOn_afterDeadline

/-- info: 'MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_gaps_not_completelyMonotoneFrom'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualMarketExerciseBoundary_gaps_not_completelyMonotoneFrom

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualLogBoundary_convexOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualStockBoundary_strictConvexOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Hyper.brownianUsualExerciseBoundary_hypertranscendental

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.aeAmericanPutValue_eq

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.aeExerciseThreshold_eq

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_intrinsic_of_deep_in_the_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_intrinsic_of_deep_in_the_money

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_americanPutValue_of_lt_exerciseThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_americanPutValue_of_lt_exerciseThreshold

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.bsPutFormula_lt_brownianUsualAmericanPut_of_lt_exerciseThreshold

/-! ### The price with a drift (2026-09-29)

`gainsDrift_eq_setIntegral` identifies the drift part of `∫ψ dS` with the pathwise Lebesgue
integral of `ψb`. `gainsDrift_zero_drift` recovers the driftless integral at `b = 0`, a.e. rather
than definitionally, since `driftContinuousMod 0` is a `limUnder` along a chosen sequence. -/

/-- info: 'MathFin.PricePathDrift.gainsDrift_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricePathDrift.gainsDrift_eq_setIntegral

/-- info: 'MathFin.PricePathDrift.gainsDrift_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricePathDrift.gainsDrift_zero_drift

/-! ## Quantitative risk management: quantiles, VaR/ES for every law, copulas, EVT, IRB -/

/-- info: 'MathFin.hasLaw_quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.hasLaw_quantile

/-- info: 'MathFin.quantile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.quantile_le_iff

/-- info: 'MathFin.isLeast_rockafellarUryasev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isLeast_rockafellarUryasev

/-- info: 'MathFin.ConvexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.ConvexOrder

/-- info: 'MathFin.expectedShortfall_le_of_convexOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.expectedShortfall_le_of_convexOrder

/-- info: 'MathFin.CompletelyMixable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.CompletelyMixable

/-- info: 'MathFin.CompletelyMixable.exists_convexOrder_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.CompletelyMixable.exists_convexOrder_min

/-- info: 'MathFin.eventually_completelyMixable_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.eventually_completelyMixable_of_absolutelyContinuous

/-- info: 'MathFin.expectedShortfall_isCoherentRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.expectedShortfall_isCoherentRiskMeasure

/-- info: 'MathFin.expectedShortfall_isCoherentRiskMeasure_and_isLawInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedShortfall_isCoherentRiskMeasure_and_isLawInvariant

/-- info: 'MathFin.isGreatest_integral_mul_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isGreatest_integral_mul_expectedShortfall

/-- info: 'MathFin.isCoherentRiskMeasure_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isCoherentRiskMeasure_superhedgingPrice

/-- info: 'MathFin.le_superhedgingPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.le_superhedgingPrice

/-- info: 'MathFin.representingSet_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.representingSet_expectedShortfall

/-- info: 'MathFin.expectedShortfall_of_hasLaw_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.expectedShortfall_of_hasLaw_gaussianReal

/-- info: 'MathFin.valueAtRisk_sum_bernoulli_superadditive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.valueAtRisk_sum_bernoulli_superadditive_iff

/-- info: 'MathFin.valueAtRisk_add_gt_of_paretoHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.valueAtRisk_add_gt_of_paretoHalf

/-- info: 'MathFin.strictlyElicits_pinballLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.strictlyElicits_pinballLoss

/-- info: 'MathFin.not_isElicitable_expectedShortfall_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.not_isElicitable_expectedShortfall_integrable

/-- info: 'MathFin.strictlyElicits_fisslerZiegelExpScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.strictlyElicits_fisslerZiegelExpScore

/-- info: 'MathFin.isElicitable_quantile_lowerExpectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isElicitable_quantile_lowerExpectedShortfall

/-- info: 'MathFin.measureReal_le_eq_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.measureReal_le_eq_copulaOf

/-- info: 'MathFin.covariance_eq_integral_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.covariance_eq_integral_cdf

/-- info: 'MathFin.measureReal_poisson_max_gpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.measureReal_poisson_max_gpd

/-- info: 'MathFin.gpdCDF_inMDA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.gpdCDF_inMDA

/-- info: 'MathFin.tendsto_valueAtRisk_oneFactorLossFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.tendsto_valueAtRisk_oneFactorLossFraction

/-- info: 'MathFin.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isMinOn_valueAtRisk_iff_isMinOn_dotProduct_mulVec

/-- info: 'MathFin.valueAtRisk_gbm_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.valueAtRisk_gbm_loss

/-! ### The CIR loadings (2026-10-14)

`hasDerivAt_cirBondB`: for `κ² + 2σ² > 0`, the closed-form CIR rate loading solves
`B' = 1 − κB − ½σ²B²` at every `T`. `hasDerivAt_cirBondA`: for `σ ≠ 0`, the log-form level
loading solves `A' = −κθB`. The bond price itself is not derived. -/

/-- info: 'MathFin.hasDerivAt_cirBondB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_cirBondB

/-- info: 'MathFin.hasDerivAt_cirBondA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_cirBondA

/-! ### Schwartz one-factor commodity futures (2026-10-18)

`schwartzFuturesPrice_eq_integral`: for the log spot `ln S_T` in its Ornstein–Uhlenbeck Wiener
representation, `E[S_T] = exp(m_T + v_T/2)` with `m_T = vasicekSDEMean` and
`v_T = vasicekSDEVariance`, via `mgf_gaussianReal` at `1`: the Schwartz (1997) one-factor futures
price. That the representation solves the Schwartz SDE is cited, not proved. -/

/-- info: 'MathFin.schwartzFuturesPrice_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzFuturesPrice_eq_integral

/-! ### Schwartz–Smith two-factor commodity futures (2026-12-14)

`schwartzSmithMarket_isPricingMeasure` + `schwartzSmithFuturesPrice_eq_spotMean`: the law of
the log spot at `T` is a pricing measure of the one-date market `schwartzSmithMarket` (the
numéraire the unit account, so the rate is zero), and the futures price — defined as that
`Market.price` of the spot delivered at `T` — equals the spot mean closed form
`schwartzSmithSpotMean`, the zero-rate market corollary. -/

/-- info: 'MathFin.schwartzSmithMarket_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithMarket_isPricingMeasure

/-- info: 'MathFin.schwartzSmithFuturesPrice_eq_spotMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.schwartzSmithFuturesPrice_eq_spotMean

/-! ### Calendar-spread arbitrage

Gatheral–Jacquier 2014, Lemma 2.1: martingale calls rise with maturity; prices rise with
maturity iff total variance does; the raw-SVI family form. -/

/-- info: 'MathFin.integral_posPart_sub_mono_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_posPart_sub_mono_of_martingale

/-- info: 'MathFin.calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.calendar_free_iff

/-- info: 'MathFin.monotone_totalVariance_of_martingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.monotone_totalVariance_of_martingale

/-- info: 'MathFin.SVI.bsSmile_calendar_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.bsSmile_calendar_free_iff

/-! ### SABR: the ATM limit, the backbone law, the ATM Black-76 price (2026-10-22)

Hagan–Kumar–Lesniewski–Woodward 2002. `tendsto_sabrImpliedVol_atm`: the printed smile formula
(eq. 2.17a-c, `⋯` dropped) tends to the ATM formula (eq. 2.18) as `K → f`, `K ≠ f`, the `0/0`
of `z/x(z)` resolved by `x'(0) = 1`. `hasDerivAt_log_sabrBackbone`: along `α / f^(1-β)`,
`d log σ / df = (β − 1)/f`; `hasDerivAt_log_sabrBackbone_exp`: the log-log form
`d log σ / d log f = β − 1`. `sabrATMVol_black_futures_price`: Black-76 at eq. 2.18's vol, from
`black_futures_formula_atm`. The singular-perturbation derivation and any error bound against
the SABR model are not proved. -/

/-- info: 'MathFin.tendsto_sabrImpliedVol_atm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.tendsto_sabrImpliedVol_atm

/-- info: 'MathFin.hasDerivAt_log_sabrBackbone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_log_sabrBackbone

/-- info: 'MathFin.hasDerivAt_log_sabrBackbone_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_log_sabrBackbone_exp

/-- info: 'MathFin.sabrATMVol_black_futures_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_black_futures_price

/-! ### Dupire: the distributional headline and the pointwise Thm 9.5 (2026-10-25)

Bagaria ch. 9, zero rates, on the driftless Itô process `X = c + M` with `M` a hypothesized
version of `∫δ dB` (pinned to the CLM integral a.e. at each `t` by `hD.ae_eq`). `dupire_weak` (Thm
9.5 ∘
Thm 9.7 in distributional form): for every smooth compactly supported strike density `ψ`,
`d/dT ∫ ψ(K) C(T, K) dK = ½ · 𝔼[ψ(X_T) · b̂²(T, X_T)]` — together with `breedenLitzenberger_weak`
this is `∂_T C = ½ · b̂²(T, ·) · ∂²_K C` in `D'(ℝ_K)`, with no density, no Tanaka formula and no
regularity hypothesis on the call surface: the payoff `(x − K)⁺`, not `C²`, is smeared against
`ψ` first (Carr–Madan spanning). `dupire_pointwise` (Thm 9.5 proper): when `σloc(K)²·K²` is a
continuous version of `𝔼[δ_t² | X_t = K]` on a strike window, `σloc(K)² = 2·∂_T C / (K²·∂²_K C)`
at every strike with `C_KK > 0`, the regularity of the defined `callSurface` carried as
hypotheses, never derived. The weak forward equation consumed here
(`GyongyMimicry.marginal_flow_weak_equation_fn_constructed`) is pinned transitively through the
`dupire_weak` guard; the mimicry-existence direction (`GyongyMimicry.gyongy_mimicry_gated`) has
no guard in this audit. Nonzero rates and the lognormal flat-vol check are outside the
bounded-coefficient process class. -/

/-- info: 'MathFin.Dupire.dupire_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Dupire.dupire_weak

/-- info: 'MathFin.Dupire.dupire_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Dupire.dupire_pointwise

-- Blueprint nodes tagged 2026-11-06 (interest-rate parity, unilateral CVA): the covered and
-- uncovered parities agree, and CVA with Gaussian exposure under independence.

/-- info: 'MathFin.covered_eq_uncovered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covered_eq_uncovered_interest_parity

/-- info: 'MathFin.CVA.cva_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.cva_gaussian

/-- info: 'MathFin.numeraireMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.numeraireMeasure

/-- info: 'MathFin.snellEnvelope_le_supermartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellEnvelope_le_supermartingale

/-- info: 'MathFin.marshallOlkin_firstToDefault_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marshallOlkin_firstToDefault_survival

/-- info: 'MathFin.sum_deriv_keyRate_eq_deriv_bondPriceDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_deriv_keyRate_eq_deriv_bondPriceDisc

/-- info: 'MathFin.Btheta_isFilteredPreBrownian_predictable_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Btheta_isFilteredPreBrownian_predictable_of_bdd

/-- info: 'MathFin.Contracts.BlackScholes.value_europeanCall_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_europeanCall_physical

/-- info: 'MathFin.Contracts.BlackScholes.value_physical_eq_riskNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.value_physical_eq_riskNeutral

/-- info: 'MathFin.bs_delta_hedge_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bs_delta_hedge_replication

/-- info: 'MathFin.SDEExistence.picardMap_exists_unique_fixedPoint_any_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SDEExistence.picardMap_exists_unique_fixedPoint_any_horizon

/-- info: 'MathFin.StochasticFubini.stochFubini_ofCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticFubini.stochFubini_ofCLM

/-- info: 'MathFin.noArbitrage_iff_noArbitrageLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_iff_noArbitrageLocal

/-- info: 'MathFin.exists_isEMM_of_onePeriodDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_isEMM_of_onePeriodDensities

/-- info: 'MathFin.ItoFormulaAdapted.ito_product_rule_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_product_rule_process

/-- info: 'MathFin.Contracts.BlackScholes.europeanCall_selfFinancing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.europeanCall_selfFinancing

/-! ## Blueprint objects and area anchors -/

/-- info: 'MathFin.Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Phi

/-- info: 'MathFin.quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.quantile

/-- info: 'MathFin.valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.valueAtRisk

/-- info: 'MathFin.expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.expectedShortfall

/-- info: 'MathFin.IsConvexRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsConvexRiskMeasure

/-- info: 'MathFin.IsLawInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsLawInvariant

/-- info: 'MathFin.acceptableUnderUtility_exp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.acceptableUnderUtility_exp_iff

/-- info: 'MathFin.superhedgingPrice_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.superhedgingPrice_isLUB

/-- info: 'MathFin.IsCoherentRiskMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsCoherentRiskMeasure

/-- info: 'MathFin.IsEquivProbMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsEquivProbMeasure

/-- info: 'MathFin.IsEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsEMM

/-- info: 'MathFin.snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.snellEnvelope

/-- info: 'MathFin.Contracts.Contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Contract

/-- info: 'MathFin.Contracts.Contract.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Contract.value

/-- info: 'MathFin.Contracts.HasCashflows.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.HasCashflows.value

/-- info: 'MathFin.Market.IsPricingMeasure.monteCarlo_european' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Market.IsPricingMeasure.monteCarlo_european

/-- info: 'MathFin.Contracts.BlackScholes.monteCarlo_european_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.BlackScholes.monteCarlo_european_price

/-- info: 'MathFin.Contracts.BlackScholes.monteCarlo_call_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.BlackScholes.monteCarlo_call_price

/-- info: 'MathFin.Contracts.BlackScholes.monteCarlo_put_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.BlackScholes.monteCarlo_put_price

/-- info: 'MathFin.Market.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Market.price

/-- info: 'MathFin.zcbFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.zcbFormula

/-- info: 'MathFin.BinomialNoArb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.BinomialNoArb

/-- info: 'MathFin.SurvivalModel.survivalFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.SurvivalModel.survivalFunction

/-- info: 'MathFin.HJM.HJMModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.HJM.HJMModel

/-- info: 'MathFin.gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.gaussianFactorCopula

/-- info: 'MathFin.martingaleTransform_isMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.martingaleTransform_isMartingale

/-- info: 'MathFin.tendsto_empiricalCDF_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.tendsto_empiricalCDF_ae

/-- info: 'MathFin.tendstoUniformly_empiricalCDF_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.tendstoUniformly_empiricalCDF_ae

/-- info: 'MathFin.tendsto_quantile_of_tendstoInDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.tendsto_quantile_of_tendstoInDistribution

/-- info: 'MathFin.exists_isCopula_measureReal_le_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.exists_isCopula_measureReal_le_eq

/-- info: 'MathFin.MonteCarlo.sampleMean_tendsto_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.MonteCarlo.sampleMean_tendsto_ae

/-- info: 'MathFin.compoundPoisson_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.compoundPoisson_mgf

/-- info: 'MathFin.IsCompoundPoisson.integral_compoundSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsCompoundPoisson.integral_compoundSum

/-- info: 'MathFin.integral_itoLevyIntegralL2_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.integral_itoLevyIntegralL2_eq_zero

/-- info: 'MathFin.hasSum_mul_measureReal_compoundSum_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasSum_mul_measureReal_compoundSum_poisson

/-- info: 'MathFin.martingale_levyIntegralProcess_eLpNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_levyIntegralProcess_eLpNorm_le

/-- info: 'LinearMap.norm_extendOfNorm_eq_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.norm_extendOfNorm_eq_of_isometry

/-- info: 'MathFin.martingale_levyIntegralProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.martingale_levyIntegralProcess

/-- info: 'MathFin.dotProduct_mulVec_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.dotProduct_mulVec_le_of_lagrangian_FOC

/-- info: 'MathFin.isRiskParity_of_uniform_log_barrier_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isRiskParity_of_uniform_log_barrier_FOC

/-- info: 'MathFin.bondPortfolio_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.bondPortfolio_immunization_first_order

/-- info: 'MathFin.vasicekBondFormula_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.vasicekBondFormula_solves_pde

/-- info: 'MathFin.Heston.hestonProfile_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Heston.hestonProfile_pde

/-- info: 'MathFin.DeFi.impermanentLoss_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.DeFi.impermanentLoss_nonpos

/-- info: 'MathFin.DeFi.v3PositionValue_le_coveredCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.DeFi.v3PositionValue_le_coveredCall

/-- info: 'MathFin.Execution.condExp_payoff_eq_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Execution.condExp_payoff_eq_quote

/-- info: 'MathFin.prob_healthFactorV1_lt_one_eq_kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.prob_healthFactorV1_lt_one_eq_kmvPD

/-- info: 'MathFin.kellyFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.kellyFraction

/-- info: 'MathFin.sharpeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.sharpeRatio

/-- info: 'MathFin.beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.beta

/-- info: 'MathFin.minVarWeightTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.minVarWeightTwo

/-- info: 'MathFin.IsTangentPortfolioN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsTangentPortfolioN

/-- info: 'MathFin.trackingErrorSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.trackingErrorSq

/-- info: 'MathFin.isLeast_rockafellarUryasev_compoundPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isLeast_rockafellarUryasev_compoundPoisson

/-! ## Shared objects and bridges -/

/-- info: 'MathFin.gbmValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.gbmValue

/-- info: 'MathFin.FeynmanKacHeatEquation.feynmanU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.FeynmanKacHeatEquation.feynmanU

/-- info: 'MathFin.martingaleTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.martingaleTransform

/-- info: 'MathFin.pathCylinder' does not depend on any axioms -/
#guard_msgs in
#print axioms MathFin.pathCylinder

/-- info: 'MathFin.BSCallHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.BSCallHyp

/-- info: 'MathFin.LognormalHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.LognormalHyp

/-- info: 'MathFin.IsLundbergAdjustmentCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsLundbergAdjustmentCoefficient

/-- info: 'MathFin.numeraireMeasure_isEquivProbMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.numeraireMeasure_isEquivProbMeasure

/-- info: 'MathFin.StochasticFubini.stochFubini_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.StochasticFubini.stochFubini_ito

/-- info: 'MathFin.StochasticFubini.stochFubini_exists_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticFubini.stochFubini_exists_versions

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.tendsto_brownianUsualExerciseBoundary_expiry

/-- info: 'MathFin.JumpDiffusionHyp.call_eq_integral_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.JumpDiffusionHyp.call_eq_integral_bsCallFormula

/-- info: 'MathFin.Contracts.value_caplet_black76' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.value_caplet_black76

/-- info: 'MathFin.Contracts.pathPV_fixedFlows_zcbFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.pathPV_fixedFlows_zcbFormula

/-- info: 'MathFin.binomialPrice_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.binomialPrice_replication

/-- info: 'MathFin.valueAtRisk_portfolio_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.valueAtRisk_portfolio_gaussian

/-- info: 'MathFin.variance_le_of_lagrangian_FOC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.variance_le_of_lagrangian_FOC

/-- info: 'MathFin.tendsto_oneFactorLossFraction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.tendsto_oneFactorLossFraction_ae

/-- info: 'MathFin.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathFin.oneFactor_measureReal_iInter_default_eq_gaussianFactorCopula

/-- info: 'MathFin.integral_discounted_v3PositionValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.integral_discounted_v3PositionValue_le

/-- info: 'MathFin.CAPM_from_market_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.CAPM_from_market_equilibrium

/-- info: 'MathFin.isTangentPortfolioN_and_dotProduct_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isTangentPortfolioN_and_dotProduct_mulVec_le

/-- info: 'MathFin.dotProduct_mulVec_minVarWeightTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.dotProduct_mulVec_minVarWeightTwo_le

/-- info: 'MathFin.exists_pos_smul_eq_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_pos_smul_eq_of_stationary

/-- info: 'MathFin.exists_isEMM_of_isLocalMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.exists_isEMM_of_isLocalMaxOn

/-! ## Blueprint landmarks

The landmarks of `docs/blueprint.md` that no section above pins: one `#print axioms` each. -/

/-- info: 'MathFin.doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.doob_decomposition

/-- info: 'MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Submartingale.lintegral_iSup_le_rpow_le

/-- info: 'MeasureTheory.maximal_ineq_Lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.maximal_ineq_Lp

/-- info: 'MathFin.martingale_ae_tendsto_and_eLpNorm_two_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_ae_tendsto_and_eLpNorm_two_tendsto

/-- info: 'MathFin.LevyCharacterization.isBrownianReal_of_localMartingale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LevyCharacterization.isBrownianReal_of_localMartingale

/-- info: 'MathFin.quantile_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.quantile_gaussianReal

/-- info: 'MathFin.IsCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsCopula

/-- info: 'MathFin.IsCopula.measureReal_Iic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsCopula.measureReal_Iic_le

/-- info: 'MathFin.kkt_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kkt_sufficient

/-- info: 'MathFin.Market' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market

/-- info: 'MathFin.Market.IsPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure

/-- info: 'MathFin.forwardMeasure_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forwardMeasure_price

/-- info: 'MathFin.ftap_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ftap_two

/-- info: 'MathFin.noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM

/-- info: 'MathFin.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM

/-- info: 'MathFin.encard_support_map_le_of_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.encard_support_map_le_of_existsUnique_isEMM

/-- info: 'MathFin.exists_replicatingStrategy_of_existsUnique_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_replicatingStrategy_of_existsUnique_isEMM

/-- info: 'MathFin.IsEMM.exists_gain_of_isCompleteMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsEMM.exists_gain_of_isCompleteMarket

/-- info: 'MathFin.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noArbitrage_and_isCompleteMarket_iff_existsUnique_pricingLaw

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_terminalClaim_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_terminalClaim_onGrid

/-- info: 'MathFin.mem_extremePoints_iff_dense_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mem_extremePoints_iff_dense_tradingSpan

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

/-- info: 'MathFin.convex_localMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.convex_localMartingaleLaws

/-- info: 'MathFin.mem_extremePoints_localMartingaleLaws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mem_extremePoints_localMartingaleLaws_iff

/-- info: 'MathFin.isLeast_superhedge_sSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_superhedge_sSup

/-- info: 'MathFin.isGreatest_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isGreatest_iff_boundedReplication

/-- info: 'MathFin.localMartingaleValues_eq_Ioo_of_not_replicable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.localMartingaleValues_eq_Ioo_of_not_replicable

/-- info: 'MathFin.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noFreeLunchVanishingRisk_iff_exists_isPricingMeasure

/-- info: 'MathFin.Market.existsUnique_pricingLaw_iff_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.existsUnique_pricingLaw_iff_boundedReplication

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_terminalClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_terminalClaim

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_contract

/-- info: 'MathFin.Market.exists_priceAt_of_boundedReplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_priceAt_of_boundedReplication

/-- info: 'ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.noFreeLunchVanishingRisk_iff_constant_of_countable_paths

/-- info: 'MathFin.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one

/-- info: 'MathFin.exists_localMartingaleLaw_with_prices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_localMartingaleLaw_with_prices_iff

/-- info: 'MathFin.Market.exists_isPricingMeasure_with_prices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_isPricingMeasure_with_prices_iff

/-- info: 'MathFin.Market.isLeast_superhedge_sSup_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.isLeast_superhedge_sSup_price

/-- info: 'MathFin.Market.prices_eq_Ioo_of_not_replicable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.prices_eq_Ioo_of_not_replicable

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

/-- info: 'MathFin.boundedReplication_of_mem_closure_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.boundedReplication_of_mem_closure_tradingSpan

/-- info: 'MathFin.boundedReplication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.boundedReplication_iff_bounded_changes

/-- info: 'MathFin.existsUnique_trim_localMartingaleLaw_of_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_localMartingaleLaw_of_bounded_changes

/-- info: 'MathFin.existsUnique_localMartingaleLaw_iff_exists_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_localMartingaleLaw_iff_exists_extreme

/-- info: 'MathFin.Market.IsPricingMeasure.of_bounded_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.of_bounded_change

/-- info: 'MathFin.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes

/-- info: 'MathFin.Market.existsUnique_pricingLaw_iff_existsUnique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.existsUnique_pricingLaw_iff_existsUnique_localPricingLaw

/-- info: 'MathFin.Market.existsUnique_pricingLaw_iff_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.existsUnique_pricingLaw_iff_replication

/-- info: 'MathFin.Market.boundedReplication_iff_pricingMeasures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.boundedReplication_iff_pricingMeasures

/-- info: 'MathFin.Market.price_contract_eq_of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.price_contract_eq_of_trim_eq

/-- info: 'MathFin.Contracts.BlackScholes.noFreeLunchVanishingRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.noFreeLunchVanishingRisk

/-- info: 'MathFin.Contracts.BlackScholes.existsUnique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.existsUnique_localPricingLaw

/-- info: 'MathFin.Contracts.BlackScholes.existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.existsUnique_pricingLaw

/-- info: 'MathFin.Contracts.BlackScholes.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.trim_eq_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_eq_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.boundedReplication_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.boundedReplication_of_measurable

/-- info: 'MathFin.Contracts.BlackScholes.not_isCompleteMarket_onGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.not_isCompleteMarket_onGrid

/-- info: 'MathFin.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.existsUnique_localPricingLaw_of_withDensity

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

/-- info: 'MathFin.sum_mem_localMartingaleLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_mem_localMartingaleLaws

/-- info: 'MathFin.bddAbove_localMartingaleValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bddAbove_localMartingaleValues

/-- info: 'MathFin.isLeast_superhedge_sSup_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_superhedge_sSup_of_bddBelow

/-- info: 'MathFin.exists_superhedge_iff_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_superhedge_iff_integrable

/-- info: 'MathFin.Market.priceAt_contract_eq_of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.priceAt_contract_eq_of_trim_eq

/-- info: 'MathFin.Market.IsPricingMeasure.admissibleGain_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.admissibleGain_of_unique

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_contract_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_contract_of_bddBelow

/-- info: 'MathFin.Market.IsPricingMeasure.replicates_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.replicates_europeanCall

/-- info: 'MathFin.Bachelier.existsUnique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.existsUnique_localPricingLaw

/-- info: 'MathFin.Bachelier.existsUnique_pricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.existsUnique_pricingLaw

/-- info: 'MathFin.Bachelier.trim_eq_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.trim_eq_of_isPricingMeasure

/-- info: 'MathFin.Bachelier.price_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.price_europeanCall_of_isPricingMeasure

/-- info: 'MathFin.Bachelier.boundedReplication_of_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.boundedReplication_of_measurable

/-- info: 'MathFin.Bachelier.exists_admissibleGain_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bachelier.exists_admissibleGain_europeanCall

/-- info: 'MathFin.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.priceAt_europeanCall_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.priceAt_europeanPut_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.exists_admissibleGain_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.exists_admissibleGain_europeanCall

/-- info: 'MathFin.exists_localMartingaleLaws_of_notMem_closure_tradingSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_localMartingaleLaws_of_notMem_closure_tradingSpan

/-- info: 'MathFin.mem_closure_tradingSpan_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mem_closure_tradingSpan_iff_bounded_changes

/-- info: 'MathFin.mem_closure_tradingSpan_iff_maximal_valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mem_closure_tradingSpan_iff_maximal_valuation

/-- info: 'MathFin.exists_admissibleGain_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_admissibleGain_iff_bounded_changes

/-- info: 'MathFin.isLeast_localMartingaleValues_iff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_localMartingaleValues_iff_singleton

/-- info: 'MathFin.sSup_mem_localMartingaleValues_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sSup_mem_localMartingaleValues_iff

/-- info: 'MathFin.localMartingaleValues_eq_Ioo_or_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.localMartingaleValues_eq_Ioo_or_Ioc

/-- info: 'MathFin.trim_eq_of_martingales_of_continuous_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_martingales_of_continuous_versions

/-- info: 'MathFin.trim_eq_of_martingale_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_martingale_of_pricePath

/-- info: 'MathFin.pricesGainsAtZero_of_martingale_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pricesGainsAtZero_of_martingale_of_pricePath

/-- info: 'MathFin.martingale_iff_pricesGainsAtZero_of_pricePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_iff_pricesGainsAtZero_of_pricePath

/-- info: 'MathFin.Market.trim_eq_of_unique_localPricingLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.trim_eq_of_unique_localPricingLaw

/-- info: 'MathFin.pricesGainsAtZero_of_trim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pricesGainsAtZero_of_trim_eq

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_eq_bsPutPrice_of_isPricingMeasure

/-- info: 'MathFin.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment

/-- info: 'MathFin.trim_eq_of_density_kernel_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_density_kernel_eq_zero

/-- info: 'MathFin.trim_eq_of_martingales_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_martingales_withDensity

/-- info: 'MathFin.trim_eq_of_martingales_of_trivial_common_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_martingales_of_trivial_common_kernel

/-- info: 'MathFin.FilteredIto.CommonOptional.exists_integrand_optional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonOptional.exists_integrand_optional

/-- info: 'MathFin.FilteredIto.CommonOptional.exists_bounded_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonOptional.exists_bounded_integral

/-- info: 'MathFin.LpMulIsometry.exists_mulLI_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LpMulIsometry.exists_mulLI_eq_iff

/-- info: 'MathFin.LpMulIsometry.countable_cover_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LpMulIsometry.countable_cover_iff

/-- info: 'MathFin.LpMulIsometry.exists_hasSum_mulLI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LpMulIsometry.exists_hasSum_mulLI

/-- info: 'MathFin.integral_mul_eventIncrement_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_mul_eventIncrement_eq_zero

/-- info: 'MathFin.exists_martingale_laws_of_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_martingale_laws_of_not_covered

/-- info: 'MathFin.exists_replicating_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_replicating_portfolio

/-- info: 'MathFin.not_hasSum_of_ae_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_hasSum_of_ae_mul_eq_zero

/-- info: 'MathFin.exists_unhedgeable_claim_of_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_unhedgeable_claim_of_not_covered

/-- info: 'MathFin.existsUnique_trim_martingaleLaw_iff_countable_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_martingaleLaw_iff_countable_cover

/-- info: 'MathFin.existsUnique_trim_martingaleLaw_iff_replicating_portfolios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_martingaleLaw_iff_replicating_portfolios

/-- info: 'MathFin.existsUnique_trim_martingaleLaw_iff_nonzero_volatility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_trim_martingaleLaw_iff_nonzero_volatility

/-- info: 'MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MarketCompletenessInPrice.exists_replicating_strategy_in_price_iff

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

/-- info: 'MathFin.inner_lpConst_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.inner_lpConst_right

/-- info: 'MathFin.exists_itoIntegralCLM_eq_sub_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_itoIntegralCLM_eq_sub_mean

/-- info: 'MathFin.coeFn_indicatorLpTwoCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coeFn_indicatorLpTwoCLM

/-- info: 'MathFin.LpMulIsometry.exists_countable_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LpMulIsometry.exists_countable_projection

/-- info: 'MathFin.brownianPortfolioGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.brownianPortfolioGains

/-- info: 'MathFin.mem_brownianPortfolioGains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.mem_brownianPortfolioGains_iff

/-- info: 'MathFin.integral_portfolio_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_portfolio_eq_zero

/-- info: 'MathFin.exists_portfolio_of_ae_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_portfolio_of_ae_cover

/-- info: 'MathFin.inner_portfolio_eq_zero_of_ae_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.inner_portfolio_eq_zero_of_ae_mul_eq_zero

/-- info: 'MathFin.exists_bounded_orthogonal_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_bounded_orthogonal_integral

/-- info: 'MathFin.exists_brownian_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_brownian_decomposition

/-- info: 'MathFin.integral_sq_hedge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sq_hedge_error

/-- info: 'MathFin.brownian_hedge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.brownian_hedge_error

/-- info: 'MathFin.isVarianceOptimal_brownian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isVarianceOptimal_brownian_iff

/-- info: 'MathFin.exists_brownian_variance_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_brownian_variance_optimal

/-- info: 'MathFin.integral_eq_of_brownian_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_eq_of_brownian_replication

/-- info: 'MathFin.exists_martingale_laws_of_not_replicated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_martingale_laws_of_not_replicated

/-- info: 'MathFin.exists_brownian_replication_iff_bounded_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_brownian_replication_iff_bounded_changes

/-- info: 'MathFin.inner_portfolio_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.inner_portfolio_eq_zero

/-- info: 'MathFin.exists_countable_hedge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_countable_hedge_error

/-- info: 'MathFin.exists_brownian_price_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_brownian_price_shift

/-- info: 'MathFin.brownian_price_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.brownian_price_error_le

/-- info: 'MathFin.exists_varianceOptimal_isLeast_brownian_price_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_varianceOptimal_isLeast_brownian_price_bound

/-- info: 'MathFin.FilteredIto.CommonPredictable.trimMeasureT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonPredictable.trimMeasureT

/-- info: 'MathFin.PricesGainsAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PricesGainsAtZero

/-- info: 'ProbabilityTheory.IsAdmissibleGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsAdmissibleGain

/-- info: 'MathFin.Market.continuousGains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.continuousGains

/-- info: 'MathFin.bachelier_call_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bachelier_call_formula

/-- info: 'MathFin.Dupire.breedenLitzenberger_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Dupire.breedenLitzenberger_weak

/-- info: 'MathFin.kmvPD_eq_one_sub_survival_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kmvPD_eq_one_sub_survival_probability

/-- info: 'MathFin.Cox.cox_survival_timeVarying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_survival_timeVarying

/-- info: 'MathFin.Cox.cox_mixingSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_mixingSurvival_ge_meanIntensitySurvival

/-- info: 'MathFin.Cox.cox_mixingSurvival_gt_or_intensityConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_mixingSurvival_gt_or_intensityConst

/-- info: 'MathFin.Cox.cox_mixedSurvival_ge_meanIntensitySurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Cox.cox_mixedSurvival_ge_meanIntensitySurvival

/-- info: 'MathFin.sum_componentVaR_eq_valueAtRisk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sum_componentVaR_eq_valueAtRisk_sub

/-- info: 'MathFin.not_isElicitable_expectedShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_isElicitable_expectedShortfall

/-- info: 'MathFin.CVA.potentialFutureExposure_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.CVA.potentialFutureExposure_gaussian

/-- info: 'MathFin.prefersEU_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prefersEU_independence

/-- info: 'MathFin.vnm_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.vnm_representation

/-- info: 'ProbabilityTheory.IsBrownianReal.reflection_principle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.reflection_principle

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.strong_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.strong_markov

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianPerpetualPut_eq

/-- info: 'MathFin.measure_inter_hittingAfter_Ici_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measure_inter_hittingAfter_Ici_add_le

/-- info: 'ProbabilityTheory.IsBrownianReal.reflection_inter_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.reflection_inter_lt

/-- info: 'ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge

/-- info: 'MathFin.Contracts.BlackScholes.measure_exists_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.measure_exists_drift_le

/-- info: 'MathFin.Contracts.BlackScholes.measure_exists_drift_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.measure_exists_drift_lt

/-- info: 'MathFin.prob_exists_pathAssets_le_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_exists_pathAssets_le_eq_blackCoxPD

/-- info: 'MathFin.prob_exists_pathAssets_lt_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_exists_pathAssets_lt_eq_blackCoxPD

/-- info: 'MathFin.prob_exists_isLiquidatable_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_exists_isLiquidatable_eq_blackCoxPD

/-- info: 'MathFin.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_exists_healthFactorV1_lt_one_eq_blackCoxPD

/-- info: 'ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici

/-- info: 'MathFin.expectedUtility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility

/-- info: 'MathFin.kelly_n_periods_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kelly_n_periods_deriv_at_kelly

/-- info: 'MathFin.not_exists_isCoherentRiskMeasure_log_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.not_exists_isCoherentRiskMeasure_log_acceptance

/-- info: 'MathFin.isCoherentRiskMeasure_distortionRisk_wangTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCoherentRiskMeasure_distortionRisk_wangTransform

/-- info: 'MathFin.certaintyEquivalent_caraUtility_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.certaintyEquivalent_caraUtility_gaussianReal

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualCanonicalContactRule_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianUsualCanonicalContactRule_optimal

/-- info: 'MathFin.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite

/-- info: 'MathFin.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFin.trim_eq_of_martingale_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.trim_eq_of_martingale_withDensity

/-- info: 'MathFin.Contracts.BlackScholes.trim_eq_of_isPricingMeasure_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.trim_eq_of_isPricingMeasure_withDensity

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_zero

/-- info: 'MathFin.hasDerivAt_deriv_marketPrice_S' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_deriv_marketPrice_S

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_withDensity

/-- info: 'MathFin.bsCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.bsCallPrice

/-- info: 'MathFin.hasDerivAt_bsCallPrice_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_bsCallPrice_S

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_eq_superReplication_and_deltaHedge

/-- info: 'MathFin.exists_rectIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_rectIntegrand

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_of_isPricingMeasure_bdd

/-- info: 'MathFin.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure

/-- info: 'MathFin.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFin.Market.isPricingMeasure_oneDate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.isPricingMeasure_oneDate

/-- info: 'MathFin.JumpDiffusion.isPricingMeasure_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusion.isPricingMeasure_esscher

/-- info: 'MathFin.JumpDiffusion.price_europeanCall_esscher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusion.price_europeanCall_esscher

/-- info: 'MathFin.JumpDiffusion.exists_isPricingMeasure_price_call_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.JumpDiffusion.exists_isPricingMeasure_price_call_ne

/-- info: 'MathFin.lifeAnnuityDue_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lifeAnnuityDue_eq_value

/-- info: 'MathFin.wholeLife_epv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.wholeLife_epv_eq

/-- info: 'MathFin.hasDerivAt_thieleReserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_thieleReserve

/-- info: 'MathFin.esscherPremium_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.esscherPremium_eq_price

/-- info: 'MathFin.isPricingMeasure_insuredMarket_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isPricingMeasure_insuredMarket_tilted


/-- info: 'MathFin.Execution.isPricingMeasure_toMarket_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.isPricingMeasure_toMarket_condExp

/-- info: 'MathFin.isCopula_gaussianFactorCopula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isCopula_gaussianFactorCopula

/-- info: 'MathFin.DeFi.sqrtObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.sqrtObs

/-- info: 'MathFin.DeFi.constantProductPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.constantProductPayoff

/-- info: 'MathFin.DeFi.lpPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.lpPayoff

/-- info: 'MathFin.Contracts.trancheLossPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.trancheLossPayoff

/-- info: 'MathFin.Contracts.trancheLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.trancheLeg

/-- info: 'MathFin.capm_of_affine_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.capm_of_affine_discountFactor

/-- info: 'MathFin.abs_sharpeRatio_le_of_discountFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.abs_sharpeRatio_le_of_discountFactor

/-- info: 'MathFin.Market.IsPricingMeasure.abs_sharpeRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.abs_sharpeRatio_le

/-- info: 'MathFin.Market.IsPricingMeasure.capm_of_affine_sdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.capm_of_affine_sdf

/-- info: 'MathFin.exists_premia_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_premia_of_isPricingMeasure

/-- info: 'MathFin.exists_premia_of_exactFactorNoArbitrage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_premia_of_exactFactorNoArbitrage

/-- info: 'MathFin.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.exists_deriv_eq_mul_sdf_of_stationary

/-- info: 'MathFin.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.sdf_eq_div_of_logOptimal

/-- info: 'MathFin.expectedUtility_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expectedUtility_eq_integral

/-- info: 'MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT

/-- info: 'MathFin.FilteredIto.CommonIntegral.isStochasticIntegral_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIntegral.isStochasticIntegral_stopped

/-- info: 'MathFin.Heston.exists_cir_strong_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.exists_cir_strong_solution

/-- info: 'MathFin.FilteredIto.CommonIto.ito_formula_stochasticIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonIto.ito_formula_stochasticIntegral

/-- info: 'MathFin.Heston.globalAffineTransform_eq_hestonTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.globalAffineTransform_eq_hestonTransform

/-- info: 'MathFin.Heston.CommonAffineTransform.exists_hestonState_charFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.exists_hestonState_charFun

/-- info: 'MathFin.Heston.CommonAffineTransform.exists_hestonState_charFun_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.exists_hestonState_charFun_trap

/-- info: 'MathFin.Bates.exp_compensatedJumpLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Bates.exp_compensatedJumpLaw

/-- info: 'MathFin.Heston.CommonAffineTransform.IsHestonState.charFun_bates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.IsHestonState.charFun_bates

/-- info: 'MathFin.Heston.CommonAffineTransform.IsHestonState.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.IsHestonState.restrict

/-- info: 'MathFin.Heston.CommonAffineTransform.IsHestonState.hasDerivWithinAt_charFun_logAsset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.CommonAffineTransform.IsHestonState.hasDerivWithinAt_charFun_logAsset

/-- info: 'MathFin.StochasticIntegralCharacterisation.General.isStochasticIntegral_of_predictable_versions' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.StochasticIntegralCharacterisation.General.isStochasticIntegral_of_predictable_versions

end MathFin.AxiomAudit

/-- info: 'MathFin.DeFi.price_lpPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.DeFi.price_lpPayoff

/-- info: 'MathFin.Contracts.value_trancheLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.value_trancheLeg

/-- info: 'MathFin.Contracts.map_eq_of_trancheLeg_values_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.map_eq_of_trancheLeg_values_eq

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_le_americanPutValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_le_americanPutValue

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_lt_americanPutValue_of_deep_in_the_money

/-- info: 'MathFin.americanPrice_eq_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.americanPrice_eq_snellEnvelope

/-- info: 'MathFin.binomialPrice_lt_americanPrice_put_of_deep_in_the_money' depends on axioms: [propext,
  Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_lt_americanPrice_put_of_deep_in_the_money

/-- info: 'MathFin.binomialPrice_lt_americanPrice_put_of_immediate_exercise_gt_continuation' depends on axioms: [propext,
  Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomialPrice_lt_americanPrice_put_of_immediate_exercise_gt_continuation

/-- info: 'MathFin.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation' depends on axioms: [propext,
  Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.price_europeanPut_lt_americanPrice_of_immediate_exercise_gt_continuation

/-- info: 'MathFin.Rates.isPricingMeasure_deterministicMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Rates.isPricingMeasure_deterministicMarket

/-- info: 'MathFin.Rates.isPricingMeasure_vasicekMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Rates.isPricingMeasure_vasicekMarket

/-- info: 'MathFin.Rates.bondPortfolioValue_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Rates.bondPortfolioValue_eq_price

/-- info: 'MathFin.Contracts.Merton.merton_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Merton.merton_market

/-- info: 'MathFin.Bachelier.price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Bachelier.price_europeanCall

/-- info: 'MathFin.Bachelier.superReplicationPrice_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Bachelier.superReplicationPrice_europeanCall

/-- info: 'MathFin.Contracts.BlackScholes.pathAssets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.BlackScholes.pathAssets

/-- info: 'MathFin.Market.superReplicationPrice_eq_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Market.superReplicationPrice_eq_price

/-- info: 'MathFin.Market.IsPricingMeasure.isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Market.IsPricingMeasure.isNormalizedCallPrice

/-- info: 'MathFin.exists_market_of_isNormalizedCallPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.exists_market_of_isNormalizedCallPrice

/-- info: 'MathFin.exists_market_of_isArbitrageFreeQuotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.exists_market_of_isArbitrageFreeQuotes

/-- info: 'MathFin.CubicSpline.exists_unique_natural_spline_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.CubicSpline.exists_unique_natural_spline_moments

/-- info: 'MathFin.sabrATMVol_bsCallFormula_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.sabrATMVol_bsCallFormula_delta_chainRule

/-- info: 'MathFin.sabrATMVol_bsCallFormula_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.sabrATMVol_bsCallFormula_vega_chainRule

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula

/-- info: 'MathFin.sabrATMVol_marketPrice_delta_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_marketPrice_delta_chainRule

/-- info: 'MathFin.sabrATMVol_marketPrice_vega_chainRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.sabrATMVol_marketPrice_vega_chainRule

/-- info: 'MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk_contractValue

/-- info: 'MathFin.SVI.butterflyFreeFormula_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.SVI.butterflyFreeFormula_of_isPricingMeasure

/-- info: 'MathFin.SVI.exists_market_of_butterflyFreeFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.SVI.exists_market_of_butterflyFreeFormula

/-! ### The market FTAP and finite-grid superhedging -/

/-- info: 'MathFin.Market.superhedgingPrice_isLUB_price_onGrid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.superhedgingPrice_isLUB_price_onGrid

/-- info: 'MathFin.Market.IsPricingMeasure.price_pay_eq_superhedgingPrice' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.price_pay_eq_superhedgingPrice

/-- info: 'MathFin.Market.noArbitrage_iff_exists_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Market.noArbitrage_iff_exists_isPricingMeasure

/-! ### Lattice, put-by-parity, VaR and spectral bridges (the lattice review, 2026-11-12) -/

/-- info: 'MathFin.isPricingMeasure_trinomialLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.isPricingMeasure_trinomialLaw

/-- info: 'MathFin.trinomial_exp_moment_of_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.trinomial_exp_moment_of_isPricingMeasure

/-- info: 'MathFin.integral_trinomialNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.integral_trinomialNodes

/-- info: 'MathFin.willowScaled_secondMoment_eq_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.willowScaled_secondMoment_eq_integral_sq

/-- info: 'MathFin.willowScaled_crossMoment_eq_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.willowScaled_crossMoment_eq_integral_mul

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure

/-- info: 'MathFin.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_forwardStartCall_constGirsanovMeasure

/-- info: 'MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.DeFi.clHistoricalVaR_eq_valueAtRisk

/-- info: 'MathFin.sum_eigenvalues_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.sum_eigenvalues_eq_card

/-- info: 'MathFin.average_eigenvalue_mem_Icc_mpEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.average_eigenvalue_mem_Icc_mpEdges

/-- info: 'MathFin.snellEnvelope_optimalStopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellEnvelope_optimalStopping

/-- info: 'MathFin.binomial_upAndIn_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.binomial_upAndIn_reflection

/-- info: 'MathFin.Market.americanPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.americanPrice

/-- info: 'MathFin.Contracts.Binomial.americanPrice_market_europeanPutPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.americanPrice_market_europeanPutPayoff

/-- info: 'MathFin.Contracts.Binomial.price_upAndIn_market' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Binomial.price_upAndIn_market

/-- info: 'MathFin.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.americanPrice_market_europeanPutPayoff_eq_canonicalPrice

/-- info: 'MathFin.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_deriv_deriv_mul_price_europeanCall

/-- info: 'MathFin.Rates.vasicekMarket_price_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.vasicekMarket_price_solves_pde

/-- info: 'MathFin.Rates.price_immunization_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.price_immunization_first_order

/-- info: 'MathFin.Rates.sum_deriv_keyRate_eq_deriv_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.sum_deriv_keyRate_eq_deriv_price

/-- info: 'MathFin.kellyGrowth_deriv_at_kelly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyGrowth_deriv_at_kelly

/-- info: 'MathFin.kellyMarket_numeraire_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kellyMarket_numeraire_portfolio

/-- info: 'MathFin.Execution.gmQuote_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.gmQuote_isPricingMeasure

/-- info: 'MathFin.condDefault_eq_oneFactorPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condDefault_eq_oneFactorPD

/-- info: 'MathFin.kmvPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kmvPD

/-- info: 'MathFin.Heston.hestonTransform_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTransform_pde

/-- info: 'MathFin.Market.IsPricingMeasure.integral_eq_carrMadan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_eq_carrMadan

/-- info: 'MathFin.Market.dupire_price_europeanCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.dupire_price_europeanCall

/-- info: 'MathFin.riskContribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.riskContribution

/-- info: 'MathFin.hazardSurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hazardSurvival

/-- info: 'MathFin.DeFi.v3PositionValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.v3PositionValue

/-- info: 'MathFin.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure

/-- info: 'MathFin.marshallOlkin_firstToDefault_survivalFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.marshallOlkin_firstToDefault_survivalFunction

/-- info: 'MathFin.covariance_eq_integral_copulaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.covariance_eq_integral_copulaOf

/-- info: 'MathFin.snellEnvelope_doob_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.snellEnvelope_doob_decomposition

/-- info: 'MathFin.condExp_stoppedValue_le_snellEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_stoppedValue_le_snellEnvelope

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le

/-- info: 'ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.IsFilteredPreBrownian.lintegral_iSup_le_sq_le_grid

/-- info: 'MathFin.coinFlipMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coinFlipMeasure

/-- info: 'MathFin.coinFlipMeasure_eq_markovPathMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.coinFlipMeasure_eq_markovPathMeasure

/-- info: 'MathFin.IsL2SolutionPair.uniqueness_ito' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsL2SolutionPair.uniqueness_ito

/-- info: 'MathFin.market_covered_interest_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.market_covered_interest_parity

/-- info: 'MathFin.Heston.hestonTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonTransform

/-- info: 'MathFin.Heston.tendsto_hestonTransform_smallVolOfVol_marketPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.tendsto_hestonTransform_smallVolOfVol_marketPrice

/-- info: 'MathFin.DeFi.price_constantProductPayoff_le_hodl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.price_constantProductPayoff_le_hodl

/-- info: 'MathFin.Execution.gmQuote_one_ae_eq_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Execution.gmQuote_one_ae_eq_quote

/-- info: 'MathFin.kyleMarket_isPricingMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleMarket_isPricingMeasure

/-- info: 'MathFin.kyleMarketEfficiency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleMarketEfficiency

/-- info: 'MathFin.existsKyleEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsKyleEquilibrium

/-- info: 'MathFin.kyleEquilibrium_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_exists

/-- info: 'MathFin.kyleEquilibrium_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_unique

/-- info: 'MathFin.kyleEquilibrium_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_iff

/-- info: 'MathFin.kyleEquilibriumCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibriumCoefficients

/-- info: 'MathFin.kylePrice_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kylePrice_adapted

/-- info: 'MathFin.kyleFlow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleFlow_apply

/-- info: 'MathFin.kyleMaxCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleMaxCoefficients

/-- info: 'MathFin.measurable_kyleFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measurable_kyleFlow

/-- info: 'MathFin.kyleProfit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleProfit_integral

/-- info: 'MathFin.kyleEquilibriumCoefficients_of_profit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibriumCoefficients_of_profit

/-- info: 'MathFin.buhlmann_mse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.buhlmann_mse_le

/-- info: 'MathFin.IsMackRow.isEMM_chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsMackRow.isEMM_chainPrediction

/-- info: 'MathFin.chainPrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.chainPrediction

/-! ### Martingale duality of the Snell envelope (2026-12-02) -/

/-- info: 'MathFin.stoppingValue_le_integral_sup_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.stoppingValue_le_integral_sup_sub

/-- info: 'MathFin.isLeast_integral_sup_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isLeast_integral_sup_sub

/-! ## The Ho–Lee bond price, continued — the zero-drift identification and the bridge

`HoLeeBondPrice.lean`: at zero drift the Ho–Lee price is the driftless price of
`VasicekZeroMeanReversionLimit.lean`; and the Vasicek closed form at long-run level `θ/κ`
tends to the constant-drift Ho–Lee price as `κ → 0⁺` (the drift survives vanishing mean
reversion; substituting `κ = 0` in the level-rescaled form gives the junk value `1`, not the
limit). -/

/-- info: 'MathFin.HoLee.bondPrice_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HoLee.bondPrice_zero_drift

/-- info: 'MathFin.HoLee.tendsto_vasicekBondPrice_hoLee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.HoLee.tendsto_vasicekBondPrice_hoLee

/-! ### Contango, backwardation and basis convergence (2026-11-23)

The commodity reading of the covered-parity forward `fxForward S r δ T = S·e^{(r−δ)T}`
(convenience yield in the foreign-rate slot) for spot `S > 0` and maturity `T > 0`: the sign
structure of the carry differential — contango iff `δ < r`, backwardation iff `r < δ`, the
forward meets the spot iff `r = δ` — the term-structure trichotomy (strictly increasing iff
`δ < r`, strictly decreasing iff `r < δ`, flat iff `r = δ`), and the spot-minus-forward basis
`S − F(T)` vanishing at `T = 0` and converging to `0` as `T → 0⁺`. Pure `Real.exp`
monotonicity on the forward curve that `covered_interest_parity` derives from no-arbitrage
and `uncovered_interest_parity` from the risk-neutral expectation. -/

/-- info: 'MathFin.fxForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward

/-- info: 'MathFin.fxForward_eq_spot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_eq_spot_iff

/-- info: 'MathFin.fxForward_contango_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_contango_iff

/-- info: 'MathFin.fxForward_backwardation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_backwardation_iff

/-- info: 'MathFin.fxForward_strictMono_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_strictMono_iff

/-- info: 'MathFin.fxForward_strictAnti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_strictAnti_iff

/-- info: 'MathFin.fxForward_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_const_iff

/-- info: 'MathFin.fxForward_basis_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_basis_zero

/-- info: 'MathFin.fxForward_basis_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.fxForward_basis_tendsto_zero

/-! ### Constant-mean AMM: the Balancer invariant and spot price (2026-11-23) -/

/-- info: 'MathFin.DeFi.swap_preserves_constantMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.swap_preserves_constantMean

/-- info: 'MathFin.DeFi.hasDerivAt_swapOut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.hasDerivAt_swapOut_zero

/-- info: 'MathFin.DeFi.constantMeanInvariant_two_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.constantMeanInvariant_two_sq_eq

/-- info: 'MathFin.DeFi.spotPrice_two_eq_internalPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.spotPrice_two_eq_internalPrice

/-- info: 'MathFin.DeFi.swapOut_two_eq_swapOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.swapOut_two_eq_swapOutput

/-- info: 'MathFin.DeFi.swapOut_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.swapOut_pos

/-- info: 'MathFin.DeFi.swapOut_lt_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.swapOut_lt_reserve

/-! ### Constant-mean LP position, priced (2026-11-25) -/

/-- info: 'MathFin.DeFi.eval_constantMeanPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.eval_constantMeanPayoff

/-- info: 'MathFin.DeFi.eval_constantMeanPayoff_eq_reserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.eval_constantMeanPayoff_eq_reserves

/-- info: 'MathFin.DeFi.price_constantMeanPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.price_constantMeanPayoff

/-- info: 'MathFin.DeFi.price_constantMeanPayoff_eq_hodl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.price_constantMeanPayoff_eq_hodl

/-- info: 'MathFin.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.constantMeanPayoff_one_half_eq_constantProductPayoff

/-! ### Implied volatility at large strikes and Piterbarg's conjecture (2026-11-26) -/

/-- info: 'MathFin.expMomentIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.expMomentIndex

/-- info: 'MathFin.Market.limsup_impliedVol_eq_piterbargValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.limsup_impliedVol_eq_piterbargValue

/-- info: 'MathFin.Market.piterbargFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.piterbargFormula_iff

/-- info: 'MathFin.Market.piterbargFormula_of_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.piterbargFormula_of_hasNoSharpRises

/-- info: 'MathFin.forall_piterbargFormula_iff_hasNoSharpRises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forall_piterbargFormula_iff_hasNoSharpRises

/-- info: 'MathFin.exists_not_piterbargFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_not_piterbargFormula

/-- info: 'MathFin.Market.isPricingMeasure_revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.isPricingMeasure_revealed

/-- info: 'MathFin.Market.exists_isStockPriceModel_map_asset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.exists_isStockPriceModel_map_asset_eq

/-- info: 'MathFin.Market.IsStockPriceModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsStockPriceModel

/-! ### Loss-versus-rebalancing (2026-11-27) -/

/-- info: 'MathFin.DeFi.poolValue_eq_rebalancingValue_add_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.poolValue_eq_rebalancingValue_add_correction

/-- info: 'MathFin.DeFi.rebalancingValue_sub_poolValue_eq_lvr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.rebalancingValue_sub_poolValue_eq_lvr

/-- info: 'MathFin.DeFi.lvr_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.lvr_nonneg

/-- info: 'MathFin.DeFi.lvr_constantProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.lvr_constantProduct

/-- info: 'MathFin.DeFi.lvr_constantProduct_eq_sigma_sq_over_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.lvr_constantProduct_eq_sigma_sq_over_eight

/-- info: 'MathFin.DeFi.losses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.losses_nonneg

/-- info: 'MathFin.DeFi.cpPoolValue_eq_lpPortfolioValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.cpPoolValue_eq_lpPortfolioValue

/-- info: 'MathFin.DeFi.cpPoolHedge_eq_reservesX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DeFi.cpPoolHedge_eq_reservesX

/-- info: 'MathFin.FiniteMarkov.IsStationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.IsStationary

/-- info: 'MathFin.FiniteMarkov.tendsto_chainLaw_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.tendsto_chainLaw_visit

/-- info: 'MathFin.contDoleansExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.contDoleansExp

/-- info: 'MathFin.Heston.hestonA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Heston.hestonA

/-! ## Recovery conventions: market value and treasury -/

/-- info: 'MathFin.hazardSurvival_lossHazard_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hazardSurvival_lossHazard_split

/-- info: 'MathFin.Contracts.value_treasuryRecoveryBond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_treasuryRecoveryBond

/-- info: 'MathFin.hazardSurvival_const_lossHazard' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hazardSurvival_const_lossHazard

/-- info: 'MathFin.Contracts.value_treasuryRecoveryAtDefault' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_treasuryRecoveryAtDefault

/-- info: 'MathFin.Contracts.value_treasuryRecoveryBond_coxDefaultTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_treasuryRecoveryBond_coxDefaultTime

/-! ### The quanto option on the quanto forward (2026-11-29) -/

/-- info: 'MathFin.quantoOption_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.quantoOption_of_gaussian

/-- info: 'MathFin.quantoOption_eq_blackOnQuantoForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.quantoOption_eq_blackOnQuantoForward

/-! ### Monte Carlo variance reduction: control variates and antithetic payoffs
(2026-11-30) -/

/-- info: 'MathFin.MonteCarlo.cv_consistency' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_consistency

/-- info: 'MathFin.MonteCarlo.cv_variance_min' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance_min

/-- info: 'MathFin.MonteCarlo.cv_variance_optimal_one_minus_rho_sq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance_optimal_one_minus_rho_sq

/-- info: 'MathFin.MonteCarlo.cv_variance_minimal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.cv_variance_minimal

/-- info: 'MathFin.MonteCarlo.antithetic_consistency' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.antithetic_consistency

/-- info: 'MathFin.MonteCarlo.antithetic_variance_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.antithetic_variance_le

/-- info: 'MathFin.MonteCarlo.bs_cv_consistency' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.bs_cv_consistency

/-- info: 'MathFin.MonteCarlo.bs_antithetic_consistency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.bs_antithetic_consistency

/-- info: 'MathFin.MonteCarlo.bs_antithetic_variance_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.bs_antithetic_variance_le

/-- info: 'MathFin.MonteCarlo.bsPutFormula_eq_marketPrice_put' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.MonteCarlo.bsPutFormula_eq_marketPrice_put

/-! ### Hazard curve: recovery is not identifiable, the piecewise-constant bootstrap (2026-12-01) -/

/-- info: 'MathFin.cdsFairSpreadTV_flat_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cdsFairSpreadTV_flat_eq_iff

/-- info: 'MathFin.exists_cdsFlatPair_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exists_cdsFlatPair_distinct

/-- info: 'MathFin.cumHazard_piecewise_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cumHazard_piecewise_const

/-! ### The pricing-kernel gap (2026-12-02) -/

/-- info: 'MathFin.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.KernelGap.forwardMeasure_mean_eq_add_kernelGap

/-! ## The OU semigroup: the heat flow in moving coordinates -/

/-- info: 'MathFin.OUSemigroup.ouSemigroup_eq_expectation_of_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.ouSemigroup_eq_expectation_of_hasLaw

/-- info: 'MathFin.OUSemigroup.ouSemigroup_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.ouSemigroup_comp

/-- info: 'MathFin.OUSemigroup.ouSemigroup_backward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.ouSemigroup_backward_eq

/-- info: 'MathFin.OUSemigroup.ouSemigroup_deriv_eq_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.ouSemigroup_deriv_eq_generator

/-- info: 'MathFin.OUSemigroup.ouSemigroup_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.ouSemigroup_commute

/-- info: 'MathFin.OUSemigroup.ouSemigroup_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.ouSemigroup_tendsto_zero

/-- info: 'MathFin.OUSemigroup.eval_ouGen_X_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.OUSemigroup.eval_ouGen_X_pow

/-! ## CDS accrual convention: the risky annuity, CS01 and jump to default -/

/-- info: 'MathFin.Contracts.value_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyerAccrual

/-- info: 'MathFin.Contracts.value_cdsPremiumLegAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsPremiumLegAccrual

/-- info: 'MathFin.Contracts.value_cdsBuyerAccrual_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyerAccrual_sub

/-- info: 'MathFin.Contracts.hasDerivAt_value_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.hasDerivAt_value_cdsBuyerAccrual

/-- info: 'MathFin.Contracts.value_cdsBuyerAccrual_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyerAccrual_mark

/-- info: 'MathFin.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual

/-- info: 'MathFin.Contracts.value_cdsBuyerAccrual_coxDefaultTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.value_cdsBuyerAccrual_coxDefaultTime

/-! ### The continuous-funding limit (2026-11-30) -/

/-- info: 'MathFin.Funding.stream_eq_riskyAnnuityWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Funding.stream_eq_riskyAnnuityWeighted

/-- info: 'MathFin.Funding.unitStream_eq_cdsAnnuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Funding.unitStream_eq_cdsAnnuity

/-- info: 'MathFin.Funding.unitStream_const_eq_cdsAnnuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Funding.unitStream_const_eq_cdsAnnuity

/-! ### The Gaussian short-rate and bond-price SDEs (2026-11-30) -/

/-- info: 'MathFin.Rates.gaussRatePath_solves_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.gaussRatePath_solves_sde

/-- info: 'MathFin.Rates.vasicekBondPrice_sde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.vasicekBondPrice_sde

/-- info: 'MathFin.Rates.contracts_bondPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Rates.contracts_bondPrice_eq

/-! ### Jarrow–Yildirim: the identification and the real-rate drift shift (2026-12-02) -/

/-- info: 'MathFin.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.JarrowYildirim.realRate_hasLaw_realMeasure

/-- info: 'MathFin.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Inflation.JarrowYildirim.indexLinkedBond_realCurve_price

/-! ## The backtest: the binomial count of exceptions and their independence; the futures hedge ratio -/

/-- info: 'MathFin.probability_of_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.probability_of_exception

/-- info: 'MathFin.exceptionCount_binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.exceptionCount_binomial

/-- info: 'MathFin.finiteES_two_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.finiteES_two_halves

/-- info: 'MathFin.finiteES_two_halves_lt_one_bond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.finiteES_two_halves_lt_one_bond

/-- info: 'MathFin.markovPathMeasure_cylinders_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.markovPathMeasure_cylinders_eq_iff

/-- info: 'MathFin.clusterLikelihoodRatio_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.clusterLikelihoodRatio_eq_prod

/-- info: 'MathFin.clusterLikelihoodRatio_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.clusterLikelihoodRatio_eq_one_iff

/-- info: 'MathFin.dotProduct_mulVec_covTwo_hedged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covTwo_hedged

/-- info: 'MathFin.dotProduct_mulVec_covTwo_hedge_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covTwo_hedge_min

/-- info: 'MathFin.dotProduct_mulVec_covTwo_hedge_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.dotProduct_mulVec_covTwo_hedge_min_eq

/-- info: 'MathFin.hedgeWeight_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hedgeWeight_eq_beta

/-- info: 'MathFin.variance_hedged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_hedged

/-- info: 'MathFin.variance_hedged_min_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_hedged_min_eq_beta

/-- info: 'MathFin.variance_hedged_min_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_hedged_min_eq

/-! ### Currency and equity swaps at inception (2026-12-02)

The fixed-for-fixed currency swap value `S·B_f − S·B_d` on unit foreign principal and domestic
principal at spot: the zero-value iff (`currencySwapValue_eq_zero_iff`, its `zcbFormula` instance), the
par-coupons corollary (`currencySwapValue_par_eq_zero`), the forward-route/bond-route agreement
on the covered-interest-parity forwards (`currencySwapForwardRoute_eq_bondRoute`), the market
schedule of parity forwards worth zero by `market_covered_interest_parity` at each date, and
the single-period total-return equity swap worth zero at reset. -/

/-- info: 'MathFin.currencySwapValue_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.currencySwapValue_eq_zero_iff

/-- info: 'MathFin.currencySwapValue_zcb_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.currencySwapValue_zcb_eq_zero_iff

/-- info: 'MathFin.currencySwapValue_par_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.currencySwapValue_par_eq_zero

/-- info: 'MathFin.currencySwapForwardRoute_eq_bondRoute' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.currencySwapForwardRoute_eq_bondRoute

/-- info: 'MathFin.market_currencySwapForwards_price_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.market_currencySwapForwards_price_zero

/-- info: 'MathFin.market_equitySwap_zero_at_reset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.market_equitySwap_zero_at_reset

/-! ### The ends of the one-factor family and the risk-neutral probability shift (2026-11-27) -/

/-! ### Change-of-numeraire drift rule, one Wiener direction (2026-12-01) -/

/-! ### The aggregate claims' mean and variance (2026-12-02, issue #127)

The first two Lundberg moments of the compound-Poisson aggregate claims
(`Insurance/AggregateClaims.lean`). -/
/-- info: 'MathFin.integral_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_compoundSum_of_poissonCount

/-- info: 'MathFin.variance_compoundSum_of_poissonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.variance_compoundSum_of_poissonCount

/-! ### The two-equation Merton calibration (2026-12-01) -/

/-- info: 'MathFin.Contracts.Merton.calibration_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Merton.calibration_exists

/-- info: 'MathFin.Contracts.Merton.calibration_exists_market' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Merton.calibration_exists_market

/-- info: 'MathFin.Contracts.Merton.calibration_of_residual_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Merton.calibration_of_residual_eq_zero

/-- info: 'MathFin.Contracts.Merton.calibration_curve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.Contracts.Merton.calibration_curve

/-! ### Merton calibration: uniqueness and derived equity dynamics (2026-12-10) -/

/-- info: 'MathFin.integral_sq_mul_gaussianPDFReal_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.integral_sq_mul_gaussianPDFReal_Ioi

/-- info: 'MathFin.gaussianPDFReal_sq_add_mul_Phi_lt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianPDFReal_sq_add_mul_Phi_lt

/-- info: 'MathFin.Contracts.Merton.calibrationResidual_eq_zero_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.calibrationResidual_eq_zero_unique

/-- info: 'MathFin.Contracts.Merton.calibration_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.calibration_unique

/-- info: 'MathFin.Contracts.Merton.calibration_existsUnique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.calibration_existsUnique

/-- info: 'MathFin.Contracts.Merton.calibration_existsUnique_market' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.calibration_existsUnique_market

/-- info: 'MathFin.Contracts.Merton.calibration_existsUnique_market_equityVolatility' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.calibration_existsUnique_market_equityVolatility

/-- info: 'MathFin.Contracts.Merton.equityVolatility_mul_market_price' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.equityVolatility_mul_market_price

/-- info: 'MathFin.Contracts.Merton.equity_dynamics_constGirsanovMeasure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.equity_dynamics_constGirsanovMeasure

/-- info: 'MathFin.Contracts.Merton.equity_dynamics_physical' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.equity_dynamics_physical

/-- info: 'MathFin.ItoIntegralL2.natFiltration' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralL2.natFiltration

/-- info: 'MathFin.WienerIntegralL2.wienerIntegralLp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.WienerIntegralL2.wienerIntegralLp

/-- info: 'MathFin.statePricePricing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.statePricePricing

/-- info: 'MathFin.crrUpProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.crrUpProb

/-- info: 'MathFin.jumpDiffusionLogReturn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionLogReturn

/-- info: 'MathFin.gaussianVaR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianVaR

/-- info: 'MathFin.gaussianCVaR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.gaussianCVaR

/-- info: 'MathFin.Contracts.Contract.value_eq_of_equiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Contract.value_eq_of_equiv

/-- info: 'MathFin.jumpDiffusionIncrementLaw_conv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.jumpDiffusionIncrementLaw_conv

/-- info: 'MathFin.martingale_compensated_claims' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.martingale_compensated_claims

/-- info: 'MathFin.cramerLundberg_ruin_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cramerLundberg_ruin_le

/-- info: 'MathFin.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation

/-- info: 'MathFin.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.americanPutValue' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.americanPutValue

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.value_convexOn_spot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.value_convexOn_spot

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.value_eq_of_contact_martingale' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.value_eq_of_contact_martingale

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownian_price_identification' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownian_price_identification

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.exists_pricing_dirichlet_solution' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.exists_pricing_dirichlet_solution

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.gridValue_tendsto_americanValue' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.gridValue_tendsto_americanValue

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.gridValue_eq_integral_snellEnvelope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.gridValue_eq_integral_snellEnvelope

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.brownianAmericanPut_wait_integral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.brownianAmericanPut_wait_integral

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalDiscountedPrice_usual_supermartingale'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalDiscountedPrice_usual_supermartingale

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuation_pde' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuation_pde

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_differentiableAt_spatial'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_differentiableAt_spatial

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalLogBoundary_continuousOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalLogBoundary_continuousOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuousBoundaryPutSolution'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Stopping.canonicalPrice_continuousBoundaryPutSolution

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.ContinuousBoundaryPutSolution' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.ContinuousBoundaryPutSolution

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.obstacle_comparison'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.obstacle_comparison

/-- info:
'MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_ratio_tendsto_atBot' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_ratio_tendsto_atBot

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.price_monotoneOn' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.price_monotoneOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.MonotonePutSolution.boundary_antitoneOn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.MonotonePutSolution.boundary_antitoneOn

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.Comparison.dividend_log_curvature' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.Comparison.dividend_log_curvature

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_deriv_neg' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.DividendPutSolution.boundary_deriv_neg

/-- info: 'MathFin.BlackScholes.AmericanPut.Boundary.dividend_stock_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.BlackScholes.AmericanPut.Boundary.dividend_stock_curvature

/-- info: 'MathFin.SVI.variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.variance

/-- info: 'MathFin.SVI.durrleman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.durrleman

/-- info: 'MathFin.SVI.varianceGate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.varianceGate_iff

/-- info: 'MathFin.SVI.fullCertificateFormula_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.fullCertificateFormula_iff

/-- info: 'MathFin.SVI.blackCall_convex_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.blackCall_convex_iff

/-- info: 'MathFin.SVI.fullCertificateFormula_iff_bsSmile_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.fullCertificateFormula_iff_bsSmile_convex

/-- info: 'MathFin.SVI.extendedCertificateFormula_iff_bsSmile_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.extendedCertificateFormula_iff_bsSmile_convex

/-- info: 'MathFin.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.butterflyFreeFormula_iff_isNormalizedCallPrice

/-- info: 'MathFin.SVI.ssviVariance_eq_variance' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SVI.ssviVariance_eq_variance

/-- info: 'MathFin.ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero

/-! ### Strong SDE solutions on every horizon; the Itô integral process as a martingale (#312, #186)

`exists_continuous_lipschitz_sde` is a continuous strong solution of a Lipschitz SDE on every
horizon, with every strong solution indistinguishable from it; `itoProcess_isMartingale` is the
Itô integral process of a general integrand as a bundled `Martingale`, through which
`pricesGainsAtZero_self` is now derived. -/

/-- info: 'MathFin.FilteredIto.exists_continuous_lipschitz_sde' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.exists_continuous_lipschitz_sde

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcess_isMartingale' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcess_isMartingale

/-- info: 'MathFin.pricesGainsAtZero_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.pricesGainsAtZero_self

/-- info: 'MathFin.ItoIntegralProcessGeneral.itoProcess_ae_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoIntegralProcessGeneral.itoProcess_ae_eq

/-! ### Girsanov under Novikov's condition; the EMM of a predictable θ (#311, #40)

`girsanov_of_novikov` is Girsanov's theorem for a predictable θ under Novikov's condition at the
horizon; `discounted_isEMM_of_novikov` is the equivalent martingale measure it gives. -/

/-- info: 'MathFin.girsanov_of_novikov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.girsanov_of_novikov

/-- info: 'MathFin.discounted_isEMM_of_novikov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.discounted_isEMM_of_novikov

/-- info: 'MathFin.hasDerivAt_cirBond_riccati' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_cirBond_riccati

/-- info: 'MathFin.cirBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.cirBondPrice_solves_pde

/-- info: 'MathFin.affineBondPrice_solves_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.affineBondPrice_solves_pde

/-- info: 'MathFin.hasDerivAt_neg_log_cirBondPrice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.hasDerivAt_neg_log_cirBondPrice

/-- info: 'MathFin.Contracts.SwapModel.cms_adjustment_linear' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.SwapModel.cms_adjustment_linear

/-- info: 'MathFin.Contracts.Merton.creditSpread_defaultableZCB' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Contracts.Merton.creditSpread_defaultableZCB

/-- info: 'MathFin.measureReal_oneFactorPD_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_oneFactorPD_le

/-! ### The Brownian family; the two-process Itô formula (#702, #48)

`IsBrownianFamily` is a family of Brownian motions on one filtration, independent with jointly
independent future increments; `ito_formula_adapted_two_factor_process` is Itô's formula for
`f(t, X_t, Y_t)` along two Itô processes driven by one Brownian motion. -/

/-- info: 'MathFin.FilteredIto.CommonNoise.IsBrownianFamily' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FilteredIto.CommonNoise.IsBrownianFamily

/-- info: 'MathFin.ItoFormulaAdapted.ito_formula_adapted_two_factor_process' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_two_factor_process

/-- info: 'MathFin.oneFactor_measureReal_iInter_default_of_thresholds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.oneFactor_measureReal_iInter_default_of_thresholds

/-! ### The survival model; Panjer's recursion for the aggregate loss (#116, #86)

`survive_eq_exp_neg_integral_force` writes the survival probability as the exponential of the
integrated force of mortality; `measureReal_compoundSum_panjer` is Panjer's recursion for the law
of the aggregate loss of an `(a, b, 0)` claim count with positive integer claims. -/

/-- info: 'MathFin.survive_eq_exp_neg_integral_force' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.survive_eq_exp_neg_integral_force

/-- info: 'MathFin.measureReal_compoundSum_panjer' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.measureReal_compoundSum_panjer

/-! ### Ergodicity of a finite chain, the reflected OU law, the error function, the
multi-asset FTAP, the model-free variance strip and Lee's moment formula
(#21, #702, #18, #313, #103, #17) -/

/-- info: 'MathFin.FiniteMarkov.finite_chain_ergodicity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.FiniteMarkov.finite_chain_ergodicity

/-- info: 'MathFin.ReflectedOU.reflectedOUSolution_hasLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.ReflectedOU.reflectedOUSolution_hasLaw

/-- info: 'MathFin.erf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.erf

/-- info: 'MathFin.noArbitrage_iff_exists_isEMM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.noArbitrage_iff_exists_isEMM

/-- info: 'MathFin.Market.IsPricingMeasure.integral_log_eq_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.integral_log_eq_strip

/-- info: 'MathFin.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Market.IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope

/-- info: 'MathFin.lagrangian_FOC_of_isMin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lagrangian_FOC_of_isMin

/-- info: 'MathFin.existsUnique_isRiskParity_budget' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.existsUnique_isRiskParity_budget

/-- info: 'MathFin.indep_iSup_of_purged' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.indep_iSup_of_purged

/-- info: 'MathFin.prob_healthFactorV2_lt_one_le_kmvPD' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.prob_healthFactorV2_lt_one_le_kmvPD

/-- info: 'MathFin.Propagator.noPriceManipulation_iff_posSemidef' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.Propagator.noPriceManipulation_iff_posSemidef

/-- info: 'MathFin.lagrangian_FOC_of_variance_isMin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.lagrangian_FOC_of_variance_isMin

/-- info: 'MathFin.isTangentPortfolioN_covariance_and_variance_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.isTangentPortfolioN_covariance_and_variance_le

/-- info: 'MathFin.capm_from_market_equilibrium_covariance' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.capm_from_market_equilibrium_covariance

/-- info: 'MathFin.kyleEquilibrium_noPriceManipulation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.kyleEquilibrium_noPriceManipulation

/-- info: 'MathFin.IsPoissonProcess.interarrival_iid' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsPoissonProcess.interarrival_iid

/-- info: 'MathFin.IsPoissonProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.IsPoissonProcess

/-! ### Shared definitions tagged in the 2026-12-10 run -/

/-- info: 'MathFin.constantRateFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.constantRateFactor

/-- info: 'MathFin.PoissonRandomMeasure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.PoissonRandomMeasure

/-- info: 'MathFin.SurvivalModel.survive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SurvivalModel.survive

/-- info: 'MathFin.IsPoissonProcess.integral_compoundSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.IsPoissonProcess.integral_compoundSum

/-! ### Population Longstaff-Schwartz (2026-12-10) -/

/-- info: 'MathFin.LongstaffSchwartz.regression_future_payoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LongstaffSchwartz.regression_future_payoff

/-- info: 'MathFin.LongstaffSchwartz.valueAux_tendsto_of_mem_closure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LongstaffSchwartz.valueAux_tendsto_of_mem_closure

/-- info: 'MathFin.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure

/-- info: 'MathFin.LongstaffSchwartz.integral_rule_payoff_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.LongstaffSchwartz.integral_rule_payoff_tendsto

/-! ### Calibrated semistatic trading -/

/-- info: 'MathFin.calibratedMartingaleMeasures' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.calibratedMartingaleMeasures

/-- info: 'MathFin.SemistaticStrategy.Admissible' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.SemistaticStrategy.Admissible

/-- info: 'MathFin.noSemistaticArbitrage_of_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.noSemistaticArbitrage_of_calibrated

/-! ### Finite-horizon DCF FTAP and deflated transversality -/

/-- info: 'MathFin.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral

/-- info: 'MathFin.riskNeutral_value_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.riskNeutral_value_unique

/-- info: 'MathFin.DCF.valuationWithContinuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuationWithContinuation

/-- info: 'MathFin.DCF.valuationWithContinuation_of_isEMM' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuationWithContinuation_of_isEMM

/-! ### Discrete dividends: the forward, the strike map, the escrowed forward (2026-12-11) -/

/-- info: 'MathFin.forward_price_discreteDividends' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.forward_price_discreteDividends

/-- info: 'MathFin.price_cumDividendCall_eq_bsShiftedStrike' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.price_cumDividendCall_eq_bsShiftedStrike

/-- info: 'MathFin.escrowedTerminal_forward_eq_dividendAdjusted' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.escrowedTerminal_forward_eq_dividendAdjusted

/-! ### The GARCH(1,1) and EWMA variance recursions (2026-12-11) -/

/-- info: 'MathFin.GarchEwma.ewmaVar_valueAtRisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.GarchEwma.ewmaVar_valueAtRisk

/-- info: 'MathFin.GarchEwma.garchVar_valueAtRisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.GarchEwma.garchVar_valueAtRisk

/-- info: 'MathFin.GarchEwma.garchForecast_valueAtRisk_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.GarchEwma.garchForecast_valueAtRisk_tendsto

/-- info: 'MathFin.DCF.costOfCapital' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.costOfCapital

/-- info: 'MathFin.DCF.debtInterest_eq_of_isEMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.DCF.debtInterest_eq_of_isEMM

/-- info: 'MathFin.DCF.milesEzzell_from_unlevered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathFin.DCF.milesEzzell_from_unlevered

/-- info: 'MathFin.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.noArbitrage_discountedGains_iff_exists_riskNeutral_of_integrable

/-- info: 'MathFin.DCF.priceAt_eq_of_discountedGains' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.priceAt_eq_of_discountedGains

/-- info: 'MathFin.DCF.isEMM_discountedGains_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.isEMM_discountedGains_iff

/-- info: 'MathFin.DCF.valuation_under_subjective_measure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuation_under_subjective_measure

/-- info: 'MathFin.DCF.gordon_growth_iff_transversality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.gordon_growth_iff_transversality

/-- info: 'MathFin.DCF.valuation_equivalence_perpetual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.valuation_equivalence_perpetual

/-- info: 'MathFin.condExp_infinitePi_varying_flipFiltration_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.condExp_infinitePi_varying_flipFiltration_succ

/-- info: 'MathFin.RiskNeutralTransversality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.RiskNeutralTransversality

/-- info: 'MathFin.DCF.ConstantCostCounterexample.riskNeutral_transversal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.ConstantCostCounterexample.riskNeutral_transversal

/-- info: 'MathFin.DCF.TrinomialExample.recombining_cashFlow_martingale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.TrinomialExample.recombining_cashFlow_martingale

/-- info: 'MathFin.DCF.TrinomialExample.solution_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathFin.DCF.TrinomialExample.solution_exists
