/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathFinLib

/-! # Expected shortfall of a perfect hedge -/

open MathFinLib MeasureTheory ProbabilityTheory

-- Two opposite centered Gaussian positions have a singular covariance matrix.
-- At a level below the median the equal split still minimizes expected shortfall.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 2 → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (hmean : ∀ i, P[X i] = 0)
    (hopp : X 1 = -X 0) :
    IsMinOn (fun v : Fin 2 → ℝ ↦ expectedShortfall (fun ω ↦ ∑ i, v i * X i ω) P (1 / 4))
      {v | ∑ i, v i = 1} (fun _ ↦ 1 / 2) := by
  have := hX.isProbabilityMeasure
  have hmin := (isMinOn_expectedShortfall_iff_lagrangian_FOC
    (w := fun _ ↦ 1 / 2) (m := 0) (α := 1 / 4) hX (by norm_num [Set.mem_Ioo])
    (by norm_num [Fin.sum_univ_two]) (by simp [hmean])).mpr
  suffices ∃ a b : ℝ, ∀ i, cov[X i, ∑ j, (1 / 2 : ℝ) • X j; P] = a + b * P[X i] by
    simpa [hmean] using hmin this
  refine ⟨0, 0, fun i ↦ ?_⟩
  rw [Fin.sum_univ_two, hopp, smul_neg, add_neg_cancel]
  simp [covariance]

-- A fair random sign has atoms. The unique minimizer still splits the two
-- opposite positions equally, by the distribution-free equality case.
example (u : ℝ) :
    IsMinOn (fun t : ℝ ↦ expectedShortfall (fun x : ℝ ↦ t * x + (1 - t) * (-x))
      rademacher (1 / 4)) Set.univ u ↔ u = 1 / 2 := by
  have h : MemLp (id : ℝ → ℝ) 2 rademacher := by
    apply MemLp.of_bound aestronglyMeasurable_id 1
    filter_upwards [ae_rademacher] with x hx
    rcases hx with rfl | rfl <;> norm_num
  have hv : Var[id; rademacher] = (1 : ℝ) ^ 2 := by
    rw [variance_eq_integral h.aemeasurable]
    change (∫ x, (x - (∫ y, y ∂rademacher)) ^ 2 ∂rademacher) = _
    rw [integral_id_rademacher, rademacher, integral_bernoulliMeasure]
    norm_num
  have hm : rademacher[id] = rademacher[-(id : ℝ → ℝ)] := by
    change (∫ x, x ∂rademacher) = ∫ x, -x ∂rademacher
    rw [integral_neg, integral_id_rademacher, neg_zero]
  have he := isMinOn_expectedShortfall_iff_of_perfect_anticorr h h.neg hm
    one_pos one_pos hv (variance_neg.trans hv)
    (by rw [covariance_neg_right, covariance_self h.aemeasurable, hv]; norm_num)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1) u
  rw [show minVarWeightTwo 1 1 (-1) = 1 / 2 by norm_num [minVarWeightTwo, minVarDenom]] at he
  exact he
