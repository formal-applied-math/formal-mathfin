/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A squared payoff is trading gains plus realised variance, path by path

A contract pays `S_N²`, the square of the price after `N` days. Holding `2 S_k` shares over day `k`
gains `∑ 2 S_k (S_{k+1} − S_k)`. What is left of `S_N² − S_0²` is the realised variance
`∑ (S_{k+1} − S_k)²`, on every path, with no model: the discrete Itô formula for `x²`, whose
remainder is zero. So the contract less its trading gains is `S_0²` plus the floating leg of a
variance swap on the price changes (not on the log returns). On the path
`100, 102, 99, 101` the square grows by `201`, the gains are `184` and the variance is `17`.

## Main results

* `square_eq_gains_add_variance`: the identity on every path.
* `three_days`: the numbers of the path above.

## References

* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981]

## Tags

discrete Itô formula, variance swap, realised variance, static replication, MSC 91G20, JEL G13
-/

@[expose] public section

open Finset MathFinLib

namespace MathFinLib.Examples.SquareFromGainsAndVariance

/-- For every price path, `S_N² − S_0²` is the gain from holding `2 S_k` over each period plus the
sum of the squared price changes. -/
theorem square_eq_gains_add_variance (N : ℕ) (S : ℕ → ℝ) :
    S N ^ 2 - S 0 ^ 2 = ∑ k ∈ range N, 2 * S k * (S (k + 1) - S k)
      + ∑ k ∈ range N, (S (k + 1) - S k) ^ 2 := by
  have h := discrete_ito_formula N S (fun x ↦ x ^ 2) (fun x ↦ 2 * x) (fun _ ↦ 2)
  have hR (x y : ℝ) :
      discreteTaylorRemainder (fun x ↦ x ^ 2) (fun x ↦ 2 * x) (fun _ ↦ 2) x y = 0 := by
    simp only [discreteTaylorRemainder]
    ring
  simp only [hR, sum_const_zero, add_zero] at h
  rw [h, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ ↦ by ring

/-- On the path `100, 102, 99, 101`: the realised variance is `17`, the square of the price grows by
`201` and the trading gains are `184`. -/
theorem three_days {S : ℕ → ℝ} (h0 : S 0 = 100) (h1 : S 1 = 102) (h2 : S 2 = 99)
    (h3 : S 3 = 101) :
    ∑ k ∈ range 3, (S (k + 1) - S k) ^ 2 = 17 ∧ S 3 ^ 2 - S 0 ^ 2 = 201 ∧
      ∑ k ∈ range 3, 2 * S k * (S (k + 1) - S k) = 184 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [sum_range_succ, h0, h1, h2, h3]

end MathFinLib.Examples.SquareFromGainsAndVariance
