/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Identically distributed variables

The `L¹` norm of a sum is at most the sum of the `L¹` norms, and identically distributed summands
have one `L¹` norm. So `𝔼|∑_{i∈s} Xᵢ| ≤ #s·𝔼|Y|` when every `Xᵢ` has the law of an integrable
`Y`, with no independence between the summands. It is the first half of Wald's bound for a random
number of summands (`Risk/CompoundPoissonCVaR.lean`): the count is then integrated out against
a mean.

Two variables with the same law also have the same integrals over events which are described by
their values. Mathlib's `IdentDistrib.integral_eq` is the case of the whole space. The coordinates
of a product of copies of one law are the standard example of variables with the same law.

## Main results

* `ProbabilityTheory.integral_abs_sum_le_of_identDistrib`: `𝔼|∑_{i∈s} Xᵢ| ≤ #s·𝔼|Y|`.
* `ProbabilityTheory.IdentDistrib.setIntegral_comp_eq`: the integral of `f X` over `X ∈ s` is that
  of `f Y` over `Y ∈ s`.
* `ProbabilityTheory.IdentDistrib.setIntegral_sq_sub_integral_eq`: the case of the deviations from
  the mean larger than `ε`.
* `ProbabilityTheory.identDistrib_eval_infinitePi`: the coordinates of `Measure.infinitePi` with
  equal factors are identically distributed.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Ch. 9

## Tags

Wald bound, identically distributed, sum of random variables, MSC 60E15, MSC 60G50
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The `L¹` norm of a sum of identically distributed summands**: if every `Xᵢ`, `i ∈ s`, has
the law of an integrable `Y`, then `𝔼|∑_{i∈s} Xᵢ| ≤ #s·𝔼|Y|`. No independence is assumed. -/
theorem integral_abs_sum_le_of_identDistrib {ι : Type*} {s : Finset ι}
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} (hident : ∀ i ∈ s, IdentDistrib (X i) Y μ μ)
    (hY : Integrable Y μ) :
    ∫ ω, |∑ i ∈ s, X i ω| ∂μ ≤ s.card * ∫ ω, |Y ω| ∂μ := by
  have habs (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ |X i ω|) μ :=
    ((hident i hi).integrable_iff.mpr hY).abs
  calc ∫ ω, |∑ i ∈ s, X i ω| ∂μ
      ≤ ∫ ω, ∑ i ∈ s, |X i ω| ∂μ :=
        integral_mono (integrable_finsetSum _ fun i hi ↦ (hident i hi).integrable_iff.mpr hY).abs
          (integrable_finsetSum _ habs) fun ω ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∫ ω, |X i ω| ∂μ := integral_finsetSum _ habs
    _ = ∑ i ∈ s, ∫ ω, |Y ω| ∂μ :=
        Finset.sum_congr rfl fun i hi ↦ ((hident i hi).comp continuous_abs.measurable).integral_eq
    _ = s.card * ∫ ω, |Y ω| ∂μ := by simp

/-- For identically distributed `X` and `Y` the integral of `f X` over the event `X ∈ s` is the
integral of `f Y` over the event `Y ∈ s`. -/
theorem IdentDistrib.setIntegral_comp_eq {Ω Ω' β : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {mβ : MeasurableSpace β} {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → β} {Y : Ω' → β} (h : IdentDistrib X Y P P') {s : Set β} (hs : MeasurableSet s)
    {f : β → ℝ} (hf : Measurable f) :
    ∫ ω in X ⁻¹' s, f (X ω) ∂P = ∫ ω in Y ⁻¹' s, f (Y ω) ∂P' := by
  rw [← setIntegral_map hs hf.aestronglyMeasurable h.aemeasurable_fst, h.map_eq,
    setIntegral_map hs hf.aestronglyMeasurable h.aemeasurable_snd]

/-- Identically distributed real variables have the same contribution of the deviations larger than
`ε` to the variance. It is the term of one step in the condition of Lindeberg. -/
theorem IdentDistrib.setIntegral_sq_sub_integral_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (h : IdentDistrib X Y P P') (ε : ℝ) :
    ∫ ω in {ω | ε < |X ω - P[X]|}, (X ω - P[X]) ^ 2 ∂P
      = ∫ ω in {ω | ε < |Y ω - P'[Y]|}, (Y ω - P'[Y]) ^ 2 ∂P' := by
  rw [h.integral_eq]
  exact h.setIntegral_comp_eq (s := {y : ℝ | ε < |y - P'[Y]|})
    (measurableSet_lt measurable_const (by fun_prop)) (f := fun y ↦ (y - P'[Y]) ^ 2) (by fun_prop)

/-- **The coordinates of a product of copies of one law are identically distributed.** -/
theorem identDistrib_eval_infinitePi {ι E : Type*} {mE : MeasurableSpace E} (μ : Measure E)
    [IsProbabilityMeasure μ] (i j : ι) :
    IdentDistrib (fun ω : ι → E ↦ ω i) (fun ω ↦ ω j) (Measure.infinitePi fun _ ↦ μ)
      (Measure.infinitePi fun _ ↦ μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable,
    (Measure.infinitePi_map_eval _ i).trans (Measure.infinitePi_map_eval (fun _ ↦ μ) j).symm⟩

end ProbabilityTheory
