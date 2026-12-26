/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# MF-OP-117: the pinned statement

L. Hong, *On the Properties of the Primary Loss and the Excess Loss in NCCI's Experience Rating
Plan* (Variance 12(2), 2019), splits a claim `X` into the primary loss `min X K` and the excess loss
`min X C - min X K`, for `0 ≤ K ≤ C`. The claims are independent and identically distributed given
a risk parameter `θ`. Conjecture 5.1 says that the correlation between the primary loss of one claim
and the excess loss of another is a nonnegative and nondecreasing function of `K`, and of `C`.

The statement says that it is nondecreasing in neither. In the model the parameter `θ` takes two
values with the probabilities `p θ`. Given `θ`, each of `n` claims has the size `v ξ` with the
probability `w θ ξ`, independently of the others. All the variances are positive, so the
correlations are defined. A claim has finitely many sizes, one of which is `0`. Section 2 of the
paper assumes an absolutely continuous distribution and its Section 3 does not repeat the
assumption: that case, the sign of the correlation, and Conjecture 5.2 on aggregate losses are not
treated.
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
  sorry
