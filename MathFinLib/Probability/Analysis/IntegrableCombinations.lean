/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrable combinations of functions

Two facts about functions of which only a combination is known to be integrable, or which have no
common integrable bound.

Countably many integrable functions `B j` need not have a common integrable bound. But there are
weights `c j > 0` for which one integrable function bounds every partial sum of `c j ‖B j‖`.

If the difference `f - g` of two nonnegative functions is integrable with the integral `0`, then `f`
and `g` have the same integral in `[0, ∞]`, also if neither of them is integrable.

## Main results

* `exists_integrable_ae_sum_mul_norm_le`: weights for countably many integrable functions.
* `lintegral_ofReal_eq_of_integral_sub_eq_zero`: nonnegative functions whose difference has the
  integral `0` have the same integral in `[0, ∞]`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §16

## Tags

integrable function, dominating function, series of functions, monotone convergence, MSC 28A25
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathFinLib

variable {α E : Type*} [NormedAddCommGroup E] {m : MeasurableSpace α} {μ : Measure α}

/-- **Weights for countably many integrable functions**: there are positive `c j ≤ 2⁻ʲ` such that
one integrable function bounds all partial sums `∑ j < n, c j ‖B j‖` almost everywhere. -/
theorem exists_integrable_ae_sum_mul_norm_le {B : ℕ → α → E} (hB : ∀ j, Integrable (B j) μ) :
    ∃ (c : ℕ → ℝ) (C : α → ℝ), (∀ j, 0 < c j ∧ c j ≤ (1 / 2) ^ j) ∧ Integrable C μ ∧
      ∀ᵐ x ∂μ, ∀ n, ∑ j ∈ Finset.range n, c j * ‖B j x‖ ≤ C x := by
  have h0 (j : ℕ) : 0 < 1 + ∫ x, ‖B j x‖ ∂μ :=
    add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ ↦ norm_nonneg _)
  let c (j : ℕ) : ℝ := (1 / 2) ^ j / (1 + ∫ x, ‖B j x‖ ∂μ)
  have hc (j : ℕ) : 0 < c j := div_pos (by positivity) (h0 j)
  have hcB (j : ℕ) (x : α) : 0 ≤ c j * ‖B j x‖ := mul_nonneg (hc j).le (norm_nonneg _)
  have hi (j : ℕ) : Integrable (fun x ↦ c j * ‖B j x‖) μ := (hB j).norm.const_mul _
  have hm (j : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (c j * ‖B j x‖)) μ :=
    (hi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let F (x : α) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (c j * ‖B j x‖)
  have hFm : AEMeasurable F μ := .tsum hm
  have hF : ∫⁻ x, F x ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (g := fun j ↦ ENNReal.ofReal ((1 / 2) ^ j))
      fun j ↦ ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    · rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hcB j)), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (h0 j)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ⟨c, fun x ↦ (F x).toReal, fun j ↦ ⟨hc j, div_le_self (by positivity) ?_⟩,
    integrable_toReal_of_lintegral_ne_top hFm hF, ?_⟩
  · exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ norm_nonneg _)
  filter_upwards [ae_lt_top' hFm hF] with x hx n
  rw [← ENNReal.ofReal_le_iff_le_toReal hx.ne, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hcB j x]
  exact sum_le_tsum _

/-- Two nonnegative functions whose difference is integrable with the integral `0` have the same
integral, finite or not. -/
theorem lintegral_ofReal_eq_of_integral_sub_eq_zero {f g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) (hi : Integrable (fun x ↦ f x - g x) μ)
    (h : ∫ x, (f x - g x) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  have hg : AEStronglyMeasurable g μ :=
    (hf.sub hi.aestronglyMeasurable).congr (.of_forall fun x ↦ sub_sub_cancel (f x) (g x))
  by_cases hfi : Integrable f μ
  · have hgi : Integrable g μ :=
      (hfi.sub hi).congr (.of_forall fun x ↦ sub_sub_cancel (f x) (g x))
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0,
      ← ofReal_integral_eq_lintegral_ofReal hgi hg0,
      sub_eq_zero.1 ((integral_sub hfi hgi).symm.trans h)]
  · have hgi : ¬Integrable g μ := fun hgi ↦
      hfi ((hi.add hgi).congr (.of_forall fun x ↦ sub_add_cancel (f x) (g x)))
    rw [not_ne_iff.1 (mt (lintegral_ofReal_ne_top_iff_integrable hf hf0).1 hfi),
      not_ne_iff.1 (mt (lintegral_ofReal_ne_top_iff_integrable hg hg0).1 hgi)]

end MathFinLib
