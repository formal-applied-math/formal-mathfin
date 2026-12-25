/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How many time steps a year an explicit grid needs

The question: an option is priced on a grid of log-prices with spacing 1/40 (2.5%), with volatility
20% and rate 5%, by the explicit finite-difference scheme. How many time steps a year keep a larger
payoff from getting a smaller value, and what does an error in the grid values do over one year?

The answer to the first is 64: one step keeps the order of grid values exactly when it is at most
1/64 of a year (`monotone_step_iff`). With 32 steps a year the order can fail (`not_monotone_step`).
The answer to the second is that the scheme does not amplify the error. If two sets of values at
maturity differ by at most `s`, the values one year earlier, after 64 steps, differ by at most
`e^{-1/20} s` (`abs_year_sub_le`).

The volatility, the rate and the spacing are illustrative. The grid has no boundary, and the
rounding inside each step is not modelled. The bound says nothing about the distance to the
Black–Scholes price.

## Tags

finite difference, explicit scheme, time step, stability, error propagation,
MSC 65M06, MSC 91G60, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.GridTimeSteps

/-- One step of length `Δt` with volatility 20%, rate 5% and log-price spacing 1/40, discounted by
`e^{-Δt/20}`. -/
noncomputable def step (Δt : ℝ) : (ℤ → ℝ) → ℤ → ℝ :=
  fdExplicitStep (1 / 5) (1 / 20 - (1 / 5) ^ 2 / 2) (Real.exp (-(1 / 20 * Δt))) Δt (1 / 40)

/-- A step keeps the order of grid values exactly when it is at most 1/64 of a year. -/
theorem monotone_step_iff {Δt : ℝ} (hΔt : 0 < Δt) : Monotone (step Δt) ↔ Δt ≤ 1 / 64 := by
  rw [step, monotone_fdExplicitStep_iff (Real.exp_pos _) hΔt (by norm_num),
    abs_of_pos (by norm_num)]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- With 32 steps a year the order of grid values can fail. -/
theorem not_monotone_step : ¬ Monotone (step (1 / 32)) := by
  rw [monotone_step_iff (by norm_num)]
  norm_num

/-- Two sets of values at maturity that differ by at most `s` lead, after a year of 64 steps, to
values that differ by at most `e^{-1/20} s`. -/
theorem abs_year_sub_le {g₁ g₂ : ℤ → ℝ} {s : ℝ} (h : ∀ k, |g₁ k - g₂ k| ≤ s) (m : ℤ) :
    |(step (1 / 64))^[64] g₁ m - (step (1 / 64))^[64] g₂ m| ≤ Real.exp (-(1 / 20)) * s := by
  have hsteps (n : ℕ) (k : ℤ) : |(step (1 / 64))^[n] g₁ k - (step (1 / 64))^[n] g₂ k|
      ≤ Real.exp (-(1 / 20 * (1 / 64))) ^ n * s := by
    induction n generalizing k with
    | zero => simpa using h k
    | succ n ih =>
      have hlin (a b : ℤ → ℝ) : step (1 / 64) a k - step (1 / 64) b k =
          step (1 / 64) (fun j ↦ a j - b j) k := by
        simp only [step, fdExplicitStep]
        ring
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hlin, pow_succ', mul_assoc]
      exact abs_fdExplicitStep_le (Real.exp_pos _) (by norm_num) (by norm_num)
        (by rw [abs_of_pos] <;> norm_num) (by norm_num) ih k
  refine (hsteps 64 m).trans_eq ?_
  rw [← Real.exp_nat_mul]
  norm_num

end MathFinLib.Examples.GridTimeSteps
