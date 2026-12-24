/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The drift coefficient of Itô's formula, and geometric Brownian motion

For a function `f(t, x)` and a process with `dX_t = μ_X dt + σ_X dB_t`, Itô's formula is

  `df(t, X_t) = (f_t + μ_X f_x + ½ σ_X² f_xx) dt + σ_X f_x dB_t`.

`itoDrift2D` is the coefficient of `dt`. This file computes it in the two cases that Black–Scholes
rests on. For `S(t, x) = S₀ exp((μ − ½σ²) t + σ x)` along Brownian motion it is `μ S`, so the
geometric Brownian motion `S(t, B_t)` has the coefficients of `dS = μ S dt + σ S dB`. For the
logarithm of a process with these coefficients it is `μ − ½σ²`. In both cases the derivatives enter
as `HasDerivAt` hypotheses, so they are the derivatives of the function and not free parameters.

These are statements on coefficients. Itô's formula as an identity of processes is in
`Probability/Brownian/Ito/ItoFormulaAdaptedTD.lean`.

## Main definitions

* `itoDrift2D`: the drift coefficient `f_t + μ_X f_x + ½ σ_X² f_xx`.
* `gbmValue`: the function `S(t, x) = S₀ exp((μ − ½σ²) t + σ x)`.

## Main results

* `itoDrift2D_log`: the drift of the logarithm at a process with drift `μ S` and volatility `σ S` is
  `μ − σ² / 2`.
* `hasDerivAt_gbmValue_space`, `hasDerivAt_gbmValue_time`, `hasDerivAt_gbmValue_space_space`: the
  partials of `gbmValue` are `σ S`, `(μ − ½σ²) S` and `σ² S`.
* `gbm_solves_sde`: along Brownian motion `gbmValue` has the drift `μ S` and the diffusion
  coefficient `σ S`.

## References

* [T. Nagy, *From Itô to Black--Scholes: A Machine-Verified Derivation in Lean 4*][Nagy2026], §5, an
  earlier Lean statement of the drift coefficient and of the drift of the logarithm, from which the
  two here come

## Tags

Itô lemma, time-dependent function, geometric Brownian motion, SDE for stock price, Itô correction,
log-price, MSC 60H05, MSC 60H10, JEL G13
-/

@[expose] public section

namespace MathFinLib

/-! ### The drift coefficient -/

/-- **2D Itô drift coefficient** of `f(t, X_t)` for `X_t` with local drift
`μ_X` and local volatility `σ_X`:

  `itoDrift2D f_t f_x f_xx μ_X σ_X := f_t + μ_X · f_x + ½ σ_X² · f_xx`.

This is the coefficient of `dt` in `df(t, X_t) = itoDrift2D … dt + σ_X · f_x dB_t`. For a function
of `x` alone, `f_t` is zero. -/
noncomputable def itoDrift2D (f_t f_x f_xx μ_X σ_X : ℝ) : ℝ :=
  f_t + μ_X * f_x + (1 / 2) * σ_X ^ 2 * f_xx

/-- **The drift of the log-price is `μ − σ² / 2`**, for a price with drift `μ S` and volatility
`σ S`. The derivatives of the logarithm at `S` enter as hypotheses. -/
theorem itoDrift2D_log {μ σ S f_x f_xx : ℝ} (hS : S ≠ 0) (h_x : HasDerivAt Real.log f_x S)
    (h_xx : HasDerivAt (fun y ↦ y⁻¹) f_xx S) :
    itoDrift2D 0 f_x f_xx (μ * S) (σ * S) = μ - σ ^ 2 / 2 := by
  obtain rfl := h_x.unique (Real.hasDerivAt_log hS)
  obtain rfl := h_xx.unique (hasDerivAt_inv hS)
  have h1 : μ * S * S⁻¹ = μ := mul_inv_cancel_right₀ hS μ
  have h2 : (σ * S) ^ 2 * (S ^ 2)⁻¹ = σ ^ 2 := by
    rw [mul_pow, mul_inv_cancel_right₀ (pow_ne_zero 2 hS)]
  rw [itoDrift2D]
  linear_combination h1 - 1 / 2 * h2

/-! ### Geometric Brownian motion

`S(t, x) := S₀ · exp((μ − ½σ²) t + σ x)`. With `X_t = B_t` (so `μ_X = 0`,
`σ_X = 1`), the Itô drift of `S(t, B_t)` is `μ · S` and the diffusion is
`σ · S`: i.e. `S_t := S(t, B_t)` solves `dS_t = μ S_t dt + σ S_t dB_t`. -/

/-- **GBM exponential value function** `S(t, x) = S₀ · exp((μ − ½σ²) t + σ x)`.
Evaluated at `x = B_t`, this is geometric Brownian motion. -/
noncomputable def gbmValue (S₀ μ σ t x : ℝ) : ℝ :=
  S₀ * Real.exp ((μ - σ ^ 2 / 2) * t + σ * x)

/-- Discounting at the rate `r` lowers the drift by `r`. -/
theorem exp_neg_mul_gbmValue (S₀ μ r σ t x : ℝ) :
    Real.exp (-r * t) * gbmValue S₀ μ σ t x = gbmValue S₀ (μ - r) σ t x := by
  unfold gbmValue
  rw [mul_left_comm, ← Real.exp_add]
  exact congrArg (fun y ↦ S₀ * Real.exp y) (by ring)

/-- **Space partial** `∂_x S = σ · S` — genuine `HasDerivAt`, via the
`Real.exp` chain rule on the affine exponent. -/
lemma hasDerivAt_gbmValue_space (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun y ↦ gbmValue S₀ μ σ t y) (σ * gbmValue S₀ μ σ t x) x := by
  -- inner exponent `y ↦ (μ − ½σ²) t + σ y` has derivative `σ`
  have h_lin : HasDerivAt (fun y ↦ (μ - σ ^ 2 / 2) * t + σ * y) σ x := by
    simpa using ((hasDerivAt_id x).const_mul σ).const_add ((μ - σ ^ 2 / 2) * t)
  have h_exp := h_lin.exp
  have h := h_exp.const_mul S₀
  -- `h : HasDerivAt (fun y ↦ S₀ * exp(...)) (S₀ * (exp(...) * σ)) x`
  unfold gbmValue
  convert h using 1; ring

/-- **Time partial** `∂_t S = (μ − ½σ²) · S` — genuine `HasDerivAt`. -/
lemma hasDerivAt_gbmValue_time (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun s ↦ gbmValue S₀ μ σ s x)
      ((μ - σ ^ 2 / 2) * gbmValue S₀ μ σ t x) t := by
  have h_lin : HasDerivAt (fun s ↦ (μ - σ ^ 2 / 2) * s + σ * x) (μ - σ ^ 2 / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (μ - σ ^ 2 / 2)).add_const (σ * x)
  have h := (h_lin.exp).const_mul S₀
  unfold gbmValue
  convert h using 1; ring

/-- **Second space partial** `∂_xx S = σ² · S` — the derivative of
`∂_x S = σ · S` is `σ · (σ · S) = σ² · S`. -/
lemma hasDerivAt_gbmValue_space_space (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun y ↦ σ * gbmValue S₀ μ σ t y)
      (σ ^ 2 * gbmValue S₀ μ σ t x) x := by
  have h := (hasDerivAt_gbmValue_space S₀ μ σ t x).const_mul σ
  convert h using 1; ring

/-- **Geometric Brownian motion has the drift and diffusion coefficients of its equation.** The
partials enter as `HasDerivAt` hypotheses — so by `HasDerivAt.unique` they are
*forced* to be the genuine derivatives of `gbmValue` (`∂_t = (μ−½σ²)S`,
`∂_x = σS`, `∂_xx = σ²S`), not free parameters a caller could fake. Under the
Brownian generator `(μ_X, σ_X) = (0, 1)`, the 2D Itô drift of `f(t, B_t)` is

  `(μ − ½σ²) S + 0 · σS + ½ · 1² · σ²S = μ S`,

and the diffusion coefficient `σ_X · ∂_x S = σ S`. Reading both off:
`S_t := S(t, B_t)` matches `dS_t = μ S_t dt + σ S_t dB_t` at the level of Itô
coefficients (the coefficient-matching the continuous Itô lemma turns into a
genuine SDE solution).

The `−½σ²` carried in the exponent cancels the `+½σ²` of the Itô second-order
term — this cancellation *is* the Itô correction, and the reason a GBM with
exponent drift `μ − ½σ²` has physical drift rate `μ`. -/
theorem gbm_solves_sde (S₀ μ σ t x : ℝ) {f_t f_x f_xx : ℝ}
    (h_t : HasDerivAt (fun s ↦ gbmValue S₀ μ σ s x) f_t t)
    (h_x : HasDerivAt (fun y ↦ gbmValue S₀ μ σ t y) f_x x)
    (h_xx : HasDerivAt (fun y ↦ σ * gbmValue S₀ μ σ t y) f_xx x) :
    itoDrift2D f_t f_x f_xx 0 1 = μ * gbmValue S₀ μ σ t x
      ∧ (1 : ℝ) * f_x = σ * gbmValue S₀ μ σ t x := by
  -- The `HasDerivAt` hypotheses pin the partials to their computed values.
  obtain rfl := h_t.unique (hasDerivAt_gbmValue_time S₀ μ σ t x)
  obtain rfl := h_x.unique (hasDerivAt_gbmValue_space S₀ μ σ t x)
  obtain rfl := h_xx.unique (hasDerivAt_gbmValue_space_space S₀ μ σ t x)
  refine ⟨?_, ?_⟩
  · unfold itoDrift2D; ring
  · ring

end MathFinLib
