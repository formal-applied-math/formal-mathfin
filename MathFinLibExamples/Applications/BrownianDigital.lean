/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Hedging a digital in the Bachelier market

The stock starts at 100 and follows `100 + W`, with the canonical Brownian motion `W`
under `gaussianLimit`. The numéraire is constant at 1. A one-year digital pays one unit
if the stock finishes at or above 100. The centered Gaussian law gives a price of 1/2.
Every pricing measure agrees on the terminal Brownian
information, so the price test gives a stock holding that delivers the digital. The
Brownian representation theorem also gives a unique square-integrable driver holding.

The model parameters are illustrative. Each holding is in the `L²` space for its integral.
The stock holding uses the stock's bracket measure. The driver holding uses the predictable
time and probability measure.
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)

namespace MathFinLib.Examples.BrownianDigital

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.ItoIntegralAgainstMartingale (bracketMeasure itoIntegralAgainstCLM)
open scoped NNReal ENNReal

local notation "hW" => isBrownianReal_brownian.toIsPreBrownianReal

/-- A unit-volatility Bachelier stock quoted at 100, with zero interest. -/
noncomputable def digitalMarket : Market Unit (ℝ≥0 → ℝ) :=
  Bachelier.market gaussianLimit measurable_brownian 100 1

/-- The terminal stock price is at or above the digital's strike of 100. -/
def exerciseEvent : Set (ℝ≥0 → ℝ) := {ω | 100 ≤ digitalMarket.asset () 1 ω}

private theorem exerciseEvent_eq : exerciseEvent = {ω | 0 ≤ brownian 1 ω} := by
  ext ω
  change (100 : ℝ) ≤ 100 + 1 * brownian 1 ω ↔ 0 ≤ brownian 1 ω
  simp only [one_mul, le_add_iff_nonneg_right]

/-- Pays one when the terminal stock is at or above its initial quote of 100. -/
noncomputable def digitalPayoff : (ℝ≥0 → ℝ) → ℝ := exerciseEvent.indicator 1

private theorem exerciseEvent_measurable :
    MeasurableSet[natFiltration measurable_brownian 1] exerciseEvent :=
  (digitalMarket.asset_adapted () 1).measurable measurableSet_Ici

private theorem digitalPayoff_measurable :
    Measurable[natFiltration measurable_brownian 1] digitalPayoff :=
  measurable_const.indicator exerciseEvent_measurable

private theorem digitalPayoff_memLp : MemLp digitalPayoff 2 gaussianLimit :=
  (memLp_const (1 : ℝ)).indicator
    ((natFiltration measurable_brownian).le 1 _ exerciseEvent_measurable).nullMeasurableSet

private noncomputable def digitalLp : Lp ℝ 2 gaussianLimit := digitalPayoff_memLp.toLp digitalPayoff

private theorem digitalLp_ae : ⇑digitalLp =ᵐ[gaussianLimit] digitalPayoff :=
  digitalPayoff_memLp.coeFn_toLp

private theorem digitalLp_terminal :
    AEStronglyMeasurable[natFiltration measurable_brownian 1] (⇑digitalLp) gaussianLimit :=
  digitalPayoff_measurable.stronglyMeasurable.aestronglyMeasurable.congr
    digitalLp_ae.symm

private theorem digitalPayoff_price : (∫ ω, digitalPayoff ω ∂gaussianLimit) = 1 / 2 := by
  rw [digitalPayoff, integral_indicator_one
    ((natFiltration measurable_brownian).le 1 _ exerciseEvent_measurable), measureReal_def,
    exerciseEvent_eq, show gaussianLimit {ω | 0 ≤ brownian 1 ω} = gaussianReal 0 1 (Ici 0) from
      (isBrownianReal_brownian.hasLaw_eval 1).measure_eq (p := fun x ↦ 0 ≤ x) measurableSet_Ici,
    gaussianReal_Ici_eq_ofReal_Phi one_ne_zero, sub_self, zero_div, Phi_zero,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Every pricing measure prices the digital at one half. The terminal event depends only on the
stock information through expiry. -/
theorem digital_price (R : Measure (ℝ≥0 → ℝ)) (hR : digitalMarket.IsPricingMeasure 1 R) :
    (∫ ω, digitalPayoff ω ∂R) = 1 / 2 := by
  have htrim := Bachelier.trim_eq_of_isPricingMeasure hW measurable_brownian
    continuous_brownian one_ne_zero hR
  rw [digitalPayoff_measurable.stronglyMeasurable.integral_eq_of_trim_eq htrim, digitalPayoff_price]

/-- The stock has unit Itô kernel. An `L²` holding against it delivers the digital from
initial capital 1/2. -/
theorem digital_stock_hedge :
    ∃ σ : Lp ℝ 2 (trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian)),
      (⇑σ =ᵐ[trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian)] fun _ ↦ 1) ∧
      (fun ω ↦ digitalMarket.deflated () 1 ω - digitalMarket.deflated () 0 ω)
        =ᵐ[gaussianLimit] itoIntegralCLM ((hW).isFilteredPreBrownian measurable_brownian) 1 σ ∧
      ∃ θ : Lp ℝ 2 (bracketMeasure 1 σ),
        digitalPayoff =ᵐ[gaussianLimit] fun ω ↦
          1 / 2 + itoIntegralAgainstCLM ((hW).isFilteredPreBrownian measurable_brownian) 1 σ θ ω := by
  have hfiltered : IsFilteredPreBrownian brownian (natFiltration measurable_brownian)
      gaussianLimit := IsPreBrownianReal.isFilteredPreBrownian hW measurable_brownian
  have hstock (j : Unit) : Martingale (digitalMarket.deflated j)
      (natFiltration measurable_brownian) gaussianLimit := by
    cases j
    have he : digitalMarket.deflated () = (fun _ _ ↦ (100 : ℝ)) + brownian := by
      funext t ω
      simp only [digitalMarket, Bachelier.deflated_market, one_mul, Pi.add_apply]
    rw [he]
    exact (martingale_const (natFiltration measurable_brownian) gaussianLimit (100 : ℝ)).add
      (IsPreBrownianReal.isMartingale brownian (natFiltration measurable_brownian) gaussianLimit)
  set σ := Lp.const 2 (trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian))
    (1 : ℝ)
  have hσ : ⇑σ =ᵐ[trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian)]
      fun _ ↦ 1 :=
    Lp.coeFn_const 2 _ 1
  have hint : (fun ω ↦ brownian 1 ω - brownian 0 ω)
      =ᵐ[gaussianLimit] itoIntegralCLM ((hW).isFilteredPreBrownian measurable_brownian) 1 σ := by
    have h1 : brownian 1 =ᵐ[gaussianLimit] itoIntegralCLM
        ((hW).isFilteredPreBrownian measurable_brownian) 1 σ :=
      itoIntegralCLM_const_one hfiltered 1
    filter_upwards [h1, (hW).eval_zero_ae_eq_zero] with ω h1 h0
    rw [h0, sub_zero]
    exact h1
  have hkernel (j : Unit) :
      (fun ω ↦ digitalMarket.deflated j 1 ω - digitalMarket.deflated j 0 ω)
        =ᵐ[gaussianLimit] itoIntegralCLM ((hW).isFilteredPreBrownian measurable_brownian) 1 σ := by
    cases j
    simpa only [digitalMarket, Bachelier.deflated_market, one_mul, add_sub_add_left_eq_sub]
      using hint
  have htest := exists_brownian_replication_iff_bounded_changes hW measurable_brownian hstock
    (fun _ ↦ σ) hkernel continuous_brownian digitalLp_terminal (1 / 2)
  obtain ⟨θ, hθ⟩ := htest.2 fun R hR _ hm ↦ by
    rw [integral_congr_ae (hR.ac.ae_eq digitalLp_ae)]
    exact digital_price R (.of_isEquivProbMeasure hR hm)
  have hg : itoIntegralAgainstCLM ((hW).isFilteredPreBrownian measurable_brownian) 1 σ (θ ()) =
      digitalLp - Lp.const 2 gaussianLimit (1 / 2 : ℝ) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hθ.tsum_eq
  refine ⟨σ, hσ, hkernel (), θ (), ?_⟩
  rw [hg]
  filter_upwards [digitalLp_ae, Lp.coeFn_sub digitalLp (Lp.const 2 gaussianLimit (1 / 2 : ℝ)),
    Lp.coeFn_const 2 gaussianLimit (1 / 2 : ℝ)] with ω hval hsub hcash
  simp only [hsub, Pi.sub_apply, hval, hcash, Function.const_apply, add_sub_cancel]

/-- The same digital has a unique `L²` Brownian driver holding at capital 1/2. -/
theorem digital_unique_driver_hedge :
    ∃! θ : Lp ℝ 2 (trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian)),
      Replicates hW 1 measurable_brownian (1 / 2) θ digitalPayoff := by
  have hrep := exists_replicating_strategy hW measurable_brownian continuous_brownian 1
    digitalLp digitalLp_terminal
  rw [integral_congr_ae digitalLp_ae, digitalPayoff_price] at hrep
  obtain ⟨θ, hθ, hu⟩ := hrep
  exact ⟨θ, digitalLp_ae.symm.trans hθ, fun φ hφ ↦ hu φ (digitalLp_ae.trans hφ)⟩

end MathFinLib.Examples.BrownianDigital
