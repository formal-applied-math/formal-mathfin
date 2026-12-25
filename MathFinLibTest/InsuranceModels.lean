/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The insurance models hold together

* `IsMackRow`, the chain-ladder assumption of Mack: claims that are a product of independent
  positive development factors, here `3/2` or `1` with equal probability.
* `IsLatentModel`, the mixture of Bühlmann's credibility theorem: two kinds of risk, with claim
  probabilities `1/4` and `3/4`.
-/

@[expose] public section

open MathFinLib MeasureTheory Finset
open scoped NNReal

namespace MathFinLibTest.InsuranceModels

/-- Cumulative claims of one accident year: `100` times independent development factors. -/
noncomputable def claims (j : ℕ) (ω : ℕ → Bool) : ℝ :=
  100 * ∏ k ∈ range j, if ω k then (3 / 2 : ℝ) else 1

lemma pathAdaptedAt_claims (j : ℕ) : PathAdaptedAt j (claims j) := fun ω ω' h ↦ by
  unfold claims
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [h k (mem_range.1 hk)]

lemma half_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num

/-- Mack's assumption with development factor `5/4` in each year. -/
example : IsMackRow (coinFlipMeasure (1 / 2) half_le_one) flipFiltration claims
    (fun _ ↦ 5 / 4) where
  adapted j := stronglyMeasurable_flipFiltration_iff.2 (pathAdaptedAt_claims j)
  integrable j := (pathAdaptedAt_claims j).integrable _
  condExp_succ j := by
    refine (condExp_flipFiltration_succ half_le_one (pathAdaptedAt_claims (j + 1))).trans
      (.of_forall fun ω ↦ ?_)
    have h (b : Bool) : claims (j + 1) (Function.update ω j b)
        = claims j ω * (if b then (3 / 2 : ℝ) else 1) := by
      have hpast : claims j (Function.update ω j b) = claims j ω :=
        pathAdaptedAt_claims j _ _ fun i hi ↦ Function.update_of_ne hi.ne _ _
      rw [← hpast]
      simp [claims, prod_range_succ, mul_assoc]
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    push_cast
    ring

/-- Two kinds of risk, equally likely, with claim probabilities `1/4` and `3/4`. -/
example : IsLatentModel (fun _ : Bool ↦ (1 / 2 : ℝ))
    (fun θ ξ : Bool ↦ if ξ = θ then (3 / 4 : ℝ) else 1 / 4) where
  p_nonneg _ := by norm_num
  p_sum := by norm_num [Fintype.sum_bool]
  w_nonneg θ ξ := by split_ifs <;> norm_num
  w_sum θ := by cases θ <;> norm_num [Fintype.sum_bool]

end MathFinLibTest.InsuranceModels
