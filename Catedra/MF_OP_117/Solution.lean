/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.SplitCredibility

/-!
# MF-OP-117: the solution

The pinned statement of `Catedra/MF_OP_117/Challenge.lean`, repeated and proved by
`MathFinLib.exists_primaryExcessCorrelation_not_monotone`: a claim is `10` with probability `1/10`
in both classes of risk, and otherwise `0` in one class and `2` in the other.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- **MF-OP-117: the correlation of the primary loss of one claim with the excess loss of another is
not in general nondecreasing**, neither in the cap `C` nor in the split point `K`. -/
theorem MathFinLibFrontier.exists_primary_excess_correlation_not_monotone :
    ∃ (p : Fin 2 → ℝ) (w : Fin 2 → Fin 3 → ℝ) (v : Fin 3 → ℝ),
      (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 ∧ (∀ θ ξ, 0 ≤ w θ ξ) ∧ (∀ θ, ∑ ξ, w θ ξ = 1) ∧
      (∀ ξ, 0 ≤ v ξ) ∧ ∀ (n : ℕ) (i j : Fin n), i ≠ j →
        let P : Measure (Fin 2 × (Fin n → Fin 3)) :=
          ∑ ω, ENNReal.ofReal (p ω.1 * ∏ k, w ω.1 (ω.2 k)) • Measure.dirac ω
        let X (k : Fin n) (ω : Fin 2 × (Fin n → Fin 3)) : ℝ := v (ω.2 k)
        let primary (K : ℝ) (ω : Fin 2 × (Fin n → Fin 3)) : ℝ := min (X i ω) K
        let excess (K C : ℝ) (ω : Fin 2 × (Fin n → Fin 3)) : ℝ := min (X j ω) C - min (X j ω) K
        let corr (K C : ℝ) : ℝ :=
          cov[primary K, excess K C; P] / (√Var[primary K; P] * √Var[excess K C; P])
        IsProbabilityMeasure P ∧ 0 < Var[primary 1; P] ∧ 0 < Var[primary 2; P] ∧
          0 < Var[excess 1 2; P] ∧ 0 < Var[excess 1 10; P] ∧ 0 < Var[excess 2 10; P] ∧
          corr 1 10 < corr 1 2 ∧ corr 2 10 < corr 1 10 := by
  obtain ⟨p, w, v, hm, hv, h⟩ := MathFinLib.exists_primaryExcessCorrelation_not_monotone
  refine ⟨p, w, v, hm.p_nonneg, hm.p_sum, hm.w_nonneg, hm.w_sum, hv, fun n i j hij ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h n i j hij
  exact ⟨MathFinLib.isProbabilityMeasure_mixtureLaw hm, h₁, h₂, h₃, h₄, h₅,
    (h₇.2.trans (by norm_num)).trans_eq h₆.symm, h₈.trans_lt h₇.1⟩
