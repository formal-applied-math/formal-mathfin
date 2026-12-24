/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A call on a stock that is given only by its equation

A desk states its stock model as `dX = 0.05 X dt + 0.2 X dB`, `X₀ = 100`, over one year, and says
nothing about how `X` is built: it may be the output of a Picard iteration or of any other
construction, as long as it is a strong solution. Is the price positive all year, and what is a
call struck at 100 worth?

Every such solution is indistinguishable from the geometric Brownian path
(`pathAssets_strong_solution`), so it stays positive and the call has the Black–Scholes value
`bsCallPrice 100 0.05 0.2 100 1`.

The inputs are illustrative: spot and strike 100, rate 5%, volatility 20%. The driver is
BrownianMotion's canonical continuous Brownian motion, with its natural filtration. A solution is
predictable and square integrable for `dt ⊗ dP` on the year. The value is the discounted
expectation under the law of the driver, read as the pricing law because the drift of the equation
is the rate. The example says nothing about hedging, or about a stock whose volatility is not
constant.

## Main results

* `exists_solution`: the equation has a strong solution.
* `solution_pos`: every strong solution is positive at all times of the year, almost surely.
* `call_value`: the call on any strong solution has the Black–Scholes value.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.4

## Tags

geometric Brownian motion, stochastic differential equation, Black–Scholes model, call option,
MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MathFinLib.FilteredIto (IsLipschitzSDESolution)
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal

namespace MathFinLib.Examples.EquationOnlyCall

local notation "hBrownian" => isBrownianReal_brownian.toIsPreBrownianReal

/-- `X` is a strong solution over one year of `dX = 0.05 X dt + 0.2 X dB`, `X₀ = 100`, with
stochastic integrand `H`. -/
abbrev Solves (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ)
    (H : Lp ℝ 2 (trimMeasureT (μ := gaussianLimit) 1 (natFiltration measurable_brownian))) : Prop :=
  IsLipschitzSDESolution 1 measurable_brownian (fun x ↦ 0.05 * x) (fun x ↦ 0.2 * x) 100 X H

/-- The equation has a strong solution, so the statements below are about something. -/
theorem exists_solution : ∃ X H, Solves X H := by
  obtain ⟨H, hH⟩ := (pathAssets_strong_solution hBrownian measurable_brownian continuous_brownian
    1 100 0.05 0.2).1
  exact ⟨_, H, hH⟩

/-- Every strong solution is the geometric Brownian path. -/
theorem solution_eq_path {X H} (hX : Solves X H) :
    ∀ᵐ ω ∂gaussianLimit, ∀ t ≤ (1 : ℝ≥0), X t ω = pathAssets 100 0.05 0.2 brownian () t ω :=
  (pathAssets_strong_solution hBrownian measurable_brownian continuous_brownian
    1 100 0.05 0.2).2 X H hX

/-- A stock that satisfies the equation does not reach zero during the year. -/
theorem solution_pos {X H} (hX : Solves X H) :
    ∀ᵐ ω ∂gaussianLimit, ∀ t ≤ (1 : ℝ≥0), 0 < X t ω := by
  filter_upwards [solution_eq_path hX] with ω h t ht
  rw [h t ht]
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- The call struck at 100 on any strong solution is worth the Black–Scholes price: the value does
not depend on how the solution was built. -/
theorem call_value {X H} (hX : Solves X H) :
    (europeanCall 100 1).value gaussianLimit (fun u _ ↦ Real.exp (-0.05 * u)) (fun _ ↦ X)
      = bsCallPrice 100 0.05 0.2 100 1 := by
  rw [← NNReal.coe_one, ← value_europeanCall_pathAssets (B := brownian) hBrownian
    (by norm_num : (0 : ℝ) < ((1 : ℝ≥0) : ℝ))]
  simp only [europeanCall, Contract.value_pay]
  refine integral_congr_ae ?_
  filter_upwards [solution_eq_path hX] with ω h
  simp [europeanCallPayoff, Payoff.eval, scenarioAt, h 1 le_rfl]

end MathFinLib.Examples.EquationOnlyCall
