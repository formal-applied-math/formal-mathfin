/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The value function of geometric Brownian motion

`gbmValue S₀ μ σ t x = S₀ exp((μ − ½σ²) t + σ x)` is the value at time `t` of geometric Brownian
motion whose driver is at `x`. That `gbmValue` along a Brownian motion solves `dS = μS dt + σS dB`,
and is the only solution, is `isScalarSDESolution_geometric` and
`HasItoDifferential.ae_forall_eq_geometric` (`Probability/Brownian/SDE/LinearEquation.lean`).

## Main definitions

* `gbmValue`: the function `(t, x) ↦ S₀ exp((μ − ½σ²) t + σ x)`.

## Main results

* `gbmValue_eq_exp`: for `0 < S₀` the value is one exponential,
  `exp (log S₀ + (μ − ½σ²) t + σ x)`.
* `exp_neg_mul_gbmValue`: discounting at the rate `r` lowers the drift by `r`.
* `hasDerivAt_gbmValue_space`, `hasDerivAt_gbmValue_time`: the derivatives are `σ S` and
  `(μ − ½σ²) S`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

geometric Brownian motion, stock price, exponential, MSC 60J65, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

/-- **The value function of geometric Brownian motion** `S(t, x) = S₀ · exp((μ − ½σ²) t + σ x)`.
Evaluated at `x = B_t`, this is geometric Brownian motion. -/
noncomputable def gbmValue (S₀ μ σ t x : ℝ) : ℝ :=
  S₀ * Real.exp ((μ - σ ^ 2 / 2) * t + σ * x)

/-- From a positive spot the value is one exponential. -/
theorem gbmValue_eq_exp {S₀ : ℝ} (hS₀ : 0 < S₀) (μ σ t x : ℝ) :
    gbmValue S₀ μ σ t x = Real.exp (Real.log S₀ + (μ - σ ^ 2 / 2) * t + σ * x) := by
  rw [gbmValue, add_assoc, Real.exp_add (Real.log S₀), Real.exp_log hS₀]

/-- Discounting at the rate `r` lowers the drift by `r`. -/
theorem exp_neg_mul_gbmValue (S₀ μ r σ t x : ℝ) :
    Real.exp (-r * t) * gbmValue S₀ μ σ t x = gbmValue S₀ (μ - r) σ t x := by
  unfold gbmValue
  rw [mul_left_comm, ← Real.exp_add]
  exact congrArg (fun y ↦ S₀ * Real.exp y) (by ring)

/-- The space derivative is `∂_x S = σ S`. -/
lemma hasDerivAt_gbmValue_space (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun y ↦ gbmValue S₀ μ σ t y) (σ * gbmValue S₀ μ σ t x) x := by
  have h_lin : HasDerivAt (fun y ↦ (μ - σ ^ 2 / 2) * t + σ * y) σ x := by
    simpa using ((hasDerivAt_id x).const_mul σ).const_add ((μ - σ ^ 2 / 2) * t)
  have h_exp := h_lin.exp
  have h := h_exp.const_mul S₀
  unfold gbmValue
  convert h using 1; ring

/-- The time derivative is `∂_t S = (μ − ½σ²) S`. -/
lemma hasDerivAt_gbmValue_time (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun s ↦ gbmValue S₀ μ σ s x)
      ((μ - σ ^ 2 / 2) * gbmValue S₀ μ σ t x) t := by
  have h_lin : HasDerivAt (fun s ↦ (μ - σ ^ 2 / 2) * s + σ * x) (μ - σ ^ 2 / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (μ - σ ^ 2 / 2)).add_const (σ * x)
  have h := (h_lin.exp).const_mul S₀
  unfold gbmValue
  convert h using 1; ring

end MathFinLib
