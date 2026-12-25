/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Maturity
public import MathFinLib.Probability.Analysis.Parabolic.Hopf

/-! # A linear lower bound on the perpetual deficit contradicts tangency

Let `exp d = m / (1 + m)`. When `m` is the perpetual exponent, `exp d` is the perpetual exercise
boundary. For `0 ≤ k` the weighted deficit
`exp (m y) (stationaryPutTail m d (d + y) - canonicalPrice k h (d + y) T)`
cannot be bounded below by `c y` with `c > 0` for `y ∈ [0, 1]`: the price dominates the
payoff, and the resulting upper bound has zero derivative at `y = 0`. Only payoff domination
is used from the finite-maturity price; in particular no smooth fit is assumed for the
high-dividend problem.

## Main results

* `no_linear_deficit`: for `0 ≤ k`, a linear lower bound `c y`, `c > 0`, on the weighted deficit is
  impossible.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, perpetual put, exercise boundary, tangency, smooth fit,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Stopping Boundary Set
open scoped NNReal
variable {k h m d c : ℝ} {T : ℝ≥0}

theorem no_linear_deficit (hk : 0 ≤ k)
    (hd : Real.exp d = m/(1+m)) (hc : 0 < c)
    (hl : ∀ y ∈ Icc (0 : ℝ) 1, c*y ≤ Real.exp (m*(d+y-d)) *
      (stationaryPutTail m d (d + y) - canonicalPrice k h (d + y) T)) : False := by
  have hm : 1 + m ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hd
    exact (Real.exp_pos d).ne' hd
  let F := fun y : ℝ => (1-Real.exp d) - Real.exp (m*y) * (1-Real.exp (d+y))
  have hF : HasDerivAt F 0 0 := by
    have hdv := ((((hasDerivAt_id' (0:ℝ)).const_mul m).exp).mul
      (((hasDerivAt_id' (0:ℝ)).const_add d).exp.const_sub 1)).const_sub (1-Real.exp d)
    have he : m * (1 - Real.exp d) = Real.exp d := by
      rw [hd]; field_simp; ring
    simp only [mul_zero, add_zero, Real.exp_zero, one_mul, mul_one] at hdv
    rw [he, add_neg_cancel, neg_zero] at hdv
    exact hdv
  apply hc.not_ge
  apply right_deriv_ge_of_linear_lower (F := F) one_pos (by simp [F]) hF.hasDerivWithinAt
  intro y hy hy'
  apply (hl y ⟨hy.le,hy'⟩).trans
  have hb : 1 - Real.exp (d+y) ≤ canonicalPrice k h (d+y) T :=
    (le_max_left _ _).trans (canonicalPrice_bounds hk _ _).1
  rw [add_sub_cancel_left,stationaryPutTail,add_sub_cancel_left,
    mul_sub,mul_left_comm,← Real.exp_add,show m*y + -m*y = 0 by ring,Real.exp_zero,mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) _

end MathFinLib.BlackScholes.AmericanPut.Hyper
