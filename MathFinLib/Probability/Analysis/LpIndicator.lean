/-
Copyright (c) 2026 Raphael Coelho and Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import MathFinLib.Probability.Analysis.LpMulIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Restricting squared energy to a measurable set

The time-indexed Itô isometries for the natural and supplied filtrations both use the
continuous linear map that multiplies an L² function by the indicator of a measurable set.

## Main definitions

* `indicatorLpTwoCLM` restricts a real L² function to a measurable set by zero extension.

## Main results

* `coeFn_indicatorLpTwoCLM` identifies the pointwise restriction almost everywhere.
* `indicatorLpTwoCLM_norm_sq` expresses the squared norm as the integral of the square
  over that set.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.2

## Tags

indicator, L², continuous linear map, Itô isometry, MSC 46E30
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Multiplication by a set indicator as a contraction on real L². -/
noncomputable def indicatorLpTwoCLM (hs : MeasurableSet s) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun φ ↦ ((Lp.memLp φ).indicator hs.nullMeasurableSet).toLp
        (s.indicator (φ : α → ℝ))
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (φ + ψ)).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp φ).indicator hs.nullMeasurableSet).toLp _)
            (((Lp.memLp ψ).indicator hs.nullMeasurableSet).toLp _),
          ((Lp.memLp φ).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp ψ).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add φ ψ] with z e_sum e_radd e_φ e_ψ h_φψ
        rw [e_sum, e_radd, Pi.add_apply, e_φ, e_ψ]
        by_cases hz : z ∈ s
        · simpa only [Set.indicator_of_mem hz, Pi.add_apply] using h_φψ
        · simp only [Set.indicator_of_notMem hz, add_zero]
      map_smul' := fun c φ ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • φ)).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp φ).indicator hs.nullMeasurableSet).toLp _),
          ((Lp.memLp φ).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c φ] with z e_sm e_rsmul e_φ h_φ
        rw [e_sm, RingHom.id_apply, e_rsmul, Pi.smul_apply, e_φ]
        by_cases hz : z ∈ s <;> simp [hz, h_φ] }
    1 (fun φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ)
        (eLpNorm_indicator_le _ hs.nullMeasurableSet))

/-- The continuous restriction agrees almost everywhere with the pointwise indicator. -/
theorem coeFn_indicatorLpTwoCLM (hs : MeasurableSet s) (φ : Lp ℝ 2 μ) :
    ⇑(indicatorLpTwoCLM hs φ) =ᵐ[μ] s.indicator ⇑φ :=
  ((Lp.memLp φ).indicator hs.nullMeasurableSet).coeFn_toLp

/-- The squared norm of a restricted function is the integral of its square over the set. -/
theorem indicatorLpTwoCLM_norm_sq (hs : MeasurableSet s) (φ : Lp ℝ 2 μ) :
    ‖indicatorLpTwoCLM hs φ‖ ^ 2 = ∫ z in s, (φ z) ^ 2 ∂μ := by
  rw [MathFinLib.lp_two_norm_sq, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorLpTwoCLM hs φ] with z hz
  rw [hz]
  by_cases hzm : z ∈ s
  · rw [Set.indicator_of_mem hzm, Set.indicator_of_mem hzm]
  · rw [Set.indicator_of_notMem hzm, Set.indicator_of_notMem hzm]; norm_num

end MathFinLib
