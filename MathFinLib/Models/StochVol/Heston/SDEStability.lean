/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.CIRYamada

/-!
# `L²` stability of Itô processes

`norm_sq_l2ItoProcessLp_sub_le`: if two `L²` Itô processes with the same initial value have drift
difference `c · (X - X')`, then `‖X - X'‖² ≤ 2T ‖γ - γ'‖² e^{2Tc²T}` — the band energy of the
difference satisfies Gronwall's inequality (`Volterra.gronwall_timeMeasure`).

## Main results

* `bandEnergy_smul`
* `l2ItoProcessLp_sub`
* `norm_sq_l2ItoProcessLp_sub_le`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
set_option linter.unusedSectionVars false

noncomputable section
namespace MathFinLib.Heston
open MathFinLib.FilteredIto MathFinLib.SDEExistence
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFinLib MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM
    MathFinLib.ItoIntegralProcessGeneral
open MathFinLib.ItoIntegralProcessContinuousModification MathFinLib.ItoFormulaAdapted
open MathFinLib.AdaptedDrift MathFinLib.ItoIntegralAgainstMartingale

/-! ## `L²` stability -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

section Stability
variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)

omit [IsProbabilityMeasure μ] in
theorem bandEnergy_smul (c : ℝ) (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (t : ℝ≥0) :
    bandEnergy T t hBmeas (c • Z) = c ^ 2 * bandEnergy T t hBmeas Z := by
  unfold bandEnergy
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c Z)] with z hz
  rw [hz, Pi.smul_apply, smul_eq_mul, mul_pow]

theorem l2ItoProcessLp_sub (x₀ : ℝ) (β γ β' γ' : Lp ℝ 2
    (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    l2ItoProcessLp hB T hBmeas hBcont x₀ β γ - l2ItoProcessLp hB T hBmeas hBcont x₀ β' γ'
      = driftProcessAssembled (μ := μ) T hBmeas (β - β')
        + itoProcessAssembled hB T hBmeas hBcont (γ - γ') := by
  simp only [l2ItoProcessLp, map_sub, itoProcessAssembled_sub]
  abel

/-- **`L²` stability** of Itô processes whose drift difference is linear in the difference. -/
theorem norm_sq_l2ItoProcessLp_sub_le (x₀ : ℝ)
    (β γ β' γ' : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (c : ℝ)
    (hβ : β - β' = c • (l2ItoProcessLp hB T hBmeas hBcont x₀ β γ
      - l2ItoProcessLp hB T hBmeas hBcont x₀ β' γ')) :
    ‖l2ItoProcessLp hB T hBmeas hBcont x₀ β γ - l2ItoProcessLp hB T hBmeas hBcont x₀ β' γ'‖ ^ 2
      ≤ 2 * T * ‖γ - γ'‖ ^ 2 * Real.exp (2 * T * c ^ 2 * T) := by
  set Δ := l2ItoProcessLp hB T hBmeas hBcont x₀ β γ - l2ItoProcessLp hB T hBmeas hBcont x₀ β' γ'
    with hΔ
  have hdecomp := l2ItoProcessLp_sub hB T hBmeas hBcont x₀ β γ β' γ'
  rw [← hΔ] at hdecomp
  have hu : ∀ t ≤ T, bandEnergy T t hBmeas Δ
      ≤ 2 * T * ‖γ - γ'‖ ^ 2 + 2 * T * c ^ 2 * ∫ s in Set.Ioc 0 t, bandEnergy T s hBmeas Δ
        ∂timeMeasure := by
    intro t ht
    have h1 := bandEnergy_add_le T t hBmeas (driftProcessAssembled (μ := μ) T hBmeas (β - β'))
      (itoProcessAssembled hB T hBmeas hBcont (γ - γ'))
    have h2 := bandEnergy_driftProcessAssembled_le hB T hBmeas hBcont ht (β - β')
    rw [bandEnergy_itoProcessAssembled hB T hBmeas hBcont _ ht] at h2
    have h2T := h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t : ℝ) ≤ T)
      (integral_nonneg fun s ↦ bandEnergy_nonneg T s hBmeas (β - β')))
    have h3 := bandEnergy_itoProcessAssembled hB T hBmeas hBcont (γ - γ') ht
    have h4 : ∫ s in Set.Ioc 0 t, bandEnergy T s hBmeas (γ - γ') ∂timeMeasure
        ≤ ‖γ - γ'‖ ^ 2 * t :=
      setIntegral_le_of_ae_le_const (sq_nonneg _)
        (ae_of_all _ fun s => bandEnergy_le_norm_sq T s hBmeas _)
    have h5 : ∀ s, bandEnergy T s hBmeas (β - β') = c ^ 2 * bandEnergy T s hBmeas Δ := by
      intro s; rw [hβ, bandEnergy_smul]
    simp only [h5, integral_const_mul] at h2T
    have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    have hI0 : 0 ≤ ∫ s in Set.Ioc 0 t, bandEnergy T s hBmeas Δ ∂timeMeasure :=
      setIntegral_nonneg measurableSet_Ioc fun s _ => bandEnergy_nonneg T s hBmeas Δ
    have hg0 : 0 ≤ ‖γ - γ'‖ ^ 2 := sq_nonneg _
    calc bandEnergy T t hBmeas Δ
        = bandEnergy T t hBmeas (driftProcessAssembled (μ := μ) T hBmeas (β - β')
          + itoProcessAssembled hB T hBmeas hBcont (γ - γ')) := by rw [hdecomp]
      _ ≤ 2 * bandEnergy T t hBmeas (driftProcessAssembled (μ := μ) T hBmeas (β - β'))
          + 2 * bandEnergy T t hBmeas (itoProcessAssembled hB T hBmeas hBcont (γ - γ')) := h1
      _ ≤ 2 * (T * (c ^ 2 * ∫ s in Set.Ioc 0 t, bandEnergy T s hBmeas Δ ∂timeMeasure))
          + 2 * (‖γ - γ'‖ ^ 2 * t) := by
          rw [h3]; linarith
      _ ≤ 2 * T * ‖γ - γ'‖ ^ 2 + 2 * T * c ^ 2 * ∫ s in Set.Ioc 0 t, bandEnergy T s hBmeas Δ
          ∂timeMeasure := by
          have : ‖γ - γ'‖ ^ 2 * t ≤ ‖γ - γ'‖ ^ 2 * T := mul_le_mul_of_nonneg_left htT hg0
          nlinarith
  have hg := Volterra.gronwall_timeMeasure (u := fun t ↦ bandEnergy T t hBmeas Δ)
    (A := 2 * T * ‖γ - γ'‖ ^ 2)
    (C := 2 * T * c ^ 2) (M := ‖Δ‖ ^ 2) (by positivity) (by positivity)
    (integrable_bandEnergy T hBmeas Δ T) (fun t _ => bandEnergy_le_norm_sq T t hBmeas Δ) hu T le_rfl
  rwa [← norm_sq_eq_bandEnergy] at hg

end Stability

end MathFinLib.Heston
