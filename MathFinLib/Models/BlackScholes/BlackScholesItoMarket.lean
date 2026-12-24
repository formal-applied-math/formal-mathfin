/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesStockHedge
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Pricing.ContinuousSelfFinancing

/-!
# Trading in the Black–Scholes market

The existing Black–Scholes market has Itô dynamics under its Brownian law. Its stock has drift
`mS` and diffusion `σS`. The bank account has rate of change `r e^{rt}`. The stock equation
is the integral equation of the strong solution (`pathAssets_strong_solution`), with the
square-integrability of the lognormal diffusion.

## Main definitions

* `BlackScholes.itoMarket`: the stock and bank dynamics of `BlackScholes.market` for any drift
  `m` and rate `r`.

## Main results

* `BlackScholes.physical_longStock_selfFinancing`: holding one share of the physical stock is
  self-financing and admissible. Its discounted gains include the physical excess drift.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

Black–Scholes model, geometric Brownian motion, self-financing strategy, discounting, MSC 91G20,
MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralLocalised
  MathFinLib.ItoFormulaAdapted
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- The existing Black–Scholes market with its stock and bank Itô dynamics. The drift `m`
may differ from the bank rate `r`. -/
noncomputable def itoMarket (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (T : ℝ≥0) (S_0 m r σ : ℝ) :
    @ItoMarket Ω mΩ (market μ hWmeas S_0 m r σ) W T ‹IsProbabilityMeasure μ› := by
  letI : IsProbabilityMeasure (market μ hWmeas S_0 m r σ).P := ‹IsProbabilityMeasure μ›
  exact
    { driver := hW.isFilteredPreBrownian hWmeas
      driver_measurable := hWmeas
      driver_continuous := hWcont
      stockDrift t ω := m * pathAssets S_0 m σ W () t ω
      stockVol t ω := σ * pathAssets S_0 m σ W () t ω
      bankRate t _ := r * Real.exp (r * t)
      stockDrift_predictable :=
        stronglyMeasurable_const.mul (isStronglyPredictable_pathAssets hWmeas hWcont S_0 m σ)
      stockVol_predictable := isStronglyPredictable_diffusion_pathAssets hWmeas hWcont S_0 m σ
      bankRate_predictable := isStronglyPredictable_deterministic hWmeas (by fun_prop)
      stockDrift_integrable := ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn
        (continuous_const.mul (continuous_pathAssets hWcont S_0 m σ ω)).continuousOn
      bankRate_integrable := ae_of_all _ fun _ ↦ integrableOn_Ioc_of_continuousOn
        (show Continuous fun t : ℝ≥0 ↦ r * Real.exp (r * t) by fun_prop).continuousOn
      stockVol_memLp := memLp_two_diffusion_pathAssets hW hWmeas hWcont T S_0 m σ
      asset_eq := by
        have hF := hW.isFilteredPreBrownian hWmeas
        exact (hasItoDifferential_iff_itoContinuousMod
          (a := fun t ω ↦ m * pathAssets S_0 m σ W () t ω) hF hWcont
          ((isStronglyPredictable_pathAssets hWmeas hWcont S_0 m σ).stronglyAdapted 0).measurable
          (stronglyMeasurable_const.mul (isStronglyPredictable_pathAssets hWmeas hWcont S_0 m σ))
          (ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn
            (continuous_const.mul (continuous_pathAssets hWcont S_0 m σ ω)).continuousOn)
          (memLp_two_diffusion_pathAssets hW hWmeas hWcont T S_0 m σ)).1
          (((pathAssets_strong_solution hF hWcont T S_0 m σ).1.hasItoDifferential (fun _ ↦ hWcont)
            (by fun_prop)).nullAugmentation fun _ ↦ hWcont)
      numeraire_eq := ae_of_all _ fun ω t _ ↦ by
        change Real.exp (r * t) = Real.exp (r * (0 : ℝ≥0)) + _
        simpa using exp_eq_one_add_driftPath r t }

/-- Buying one unit of the physical stock and holding it is an admissible self-financing
strategy. Its discounted wealth earns the drift premium `(m − r) S/N` under the physical law. -/
theorem physical_longStock_selfFinancing (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (T : ℝ≥0) {S_0 : ℝ} (hS₀ : 0 ≤ S_0) (m r σ : ℝ) :
    let M := market μ hWmeas S_0 m r σ
    letI : IsProbabilityMeasure M.P := ‹IsProbabilityMeasure μ›
    IsSelfFinancing (itoMarket hW hWmeas hWcont T S_0 m r σ) (fun _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      Admissible M T (fun _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T,
        M.deflated () t ω = S_0 + (∫ s in Ioc 0 t, (m - r) * M.deflated () s ω ∂timeMeasure)
          + predItoIntegral (μ := μ) T hWmeas
              (isStronglyPredictable_discountedDiffusion hWmeas hWcont S_0 m r σ) t ω := by
  let : IsProbabilityMeasure (market μ hWmeas S_0 m r σ).P := ‹IsProbabilityMeasure μ›
  dsimp only
  refine ⟨(itoMarket hW hWmeas hWcont T S_0 m r σ).isSelfFinancing_const 1 0, ?_, ?_⟩
  · refine ⟨0, ae_of_all _ fun ω t _ ↦ ?_⟩
    simpa [portfolioValue, market] using
      div_nonneg (pathAssets_nonneg W hS₀ m σ t ω) (Real.exp_pos (r * t)).le
  · have hdef (t : ℝ≥0) (ω : Ω) :
        (market μ hWmeas S_0 m r σ).deflated () t ω =
          Real.exp (-r * t) * pathAssets S_0 m σ W () t ω := by
        change pathAssets S_0 m σ W () t ω / Real.exp (r * t) = _
        rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg, neg_mul]
    filter_upwards [discount_pathAssets_solves_sde hW hWmeas hWcont T S_0 m r σ] with ω hω t ht
    simp only [hdef]
    exact hω t ⟨zero_le, ht⟩

end MathFinLib.Contracts.BlackScholes
