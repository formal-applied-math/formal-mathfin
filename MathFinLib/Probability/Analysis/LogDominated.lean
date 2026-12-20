/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scales that dominate the logarithm

A scale `w` on the reals dominates the logarithm when `w x / log x → ∞` as `x → ∞`. Such a scale
tends to infinity, `log x / w x → 0`, and `exp (δ · w x)` outgrows every power of `x`, for every
`δ > 0`. The identity is one: `x / log x → ∞`.

These are the growth facts behind the large-strike asymptotics of implied volatility in a scale
`w` (`ImpliedVolLargeStrike.lean`), where the condition says that the tail decays faster than
every power.

## Main results

* `tendsto_div_log_atTop`: `x / log x → ∞`.
* `tendsto_atTop_of_tendsto_div_log`: if `w x / log x → ∞` then `w x → ∞`.
* `tendsto_log_div_of_tendsto_div_log`: if `w x / log x → ∞` then `log x / w x → 0`.
* `eventually_pow_le_exp_mul_of_tendsto_div_log`: if `w x / log x → ∞` then
  `x ^ n ≤ exp (δ · w x)` eventually, for every `n` and every `δ > 0`.
* `eventually_le_exp_mul_of_tendsto_atTop`: if `w → ∞` then every constant is eventually at most
  `exp (δ · w)`.

## Tags

logarithmic growth, growth condition, scale function, asymptotics, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open Filter Topology

/-- **A constant is absorbed by an exponential gap**: if `w → ∞` along a filter and `δ > 0`,
then `A ≤ exp (δ · w)` eventually. -/
theorem eventually_le_exp_mul_of_tendsto_atTop {α : Type*} {l : Filter α} {w : α → ℝ}
    (hw : Tendsto w l atTop) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, A ≤ Real.exp (δ * w x) :=
  (Real.tendsto_exp_atTop.comp (hw.const_mul_atTop hδ)).eventually_ge_atTop A

/-- The identity dominates the logarithm: `x / log x → ∞`. -/
theorem tendsto_div_log_atTop : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  exact ((tendsto_nhdsWithin_iff.2 ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,
    hpos⟩).inv_tendsto_nhdsGT_zero).congr fun x ↦ by simp [inv_div]

variable {w : ℝ → ℝ}

/-- A scale that dominates the logarithm tends to infinity. -/
theorem tendsto_atTop_of_tendsto_div_log
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) : Tendsto w atTop atTop :=
  (hw.atTop_mul_atTop₀ Real.tendsto_log_atTop).congr' <| by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_mul_cancel₀ _ (Real.log_pos hx).ne'

/-- The logarithm is negligible against a scale that dominates it: `log x / w x → 0`. -/
theorem tendsto_log_div_of_tendsto_div_log
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    Tendsto (fun x ↦ Real.log x / w x) atTop (𝓝 0) :=
  hw.inv_tendsto_atTop.congr fun x ↦ by simp [inv_div]

/-- **A scale that dominates the logarithm outgrows every power**: `x ^ n ≤ exp (δ · w x)`
eventually, for every `δ > 0`. -/
theorem eventually_pow_le_exp_mul_of_tendsto_div_log
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in atTop, x ^ n ≤ Real.exp (δ * w x) := by
  filter_upwards [hw.eventually_ge_atTop (n / δ), eventually_gt_atTop 1] with x hx hx1
  have h1 : n / δ * Real.log x ≤ w x := (le_div_iff₀ (Real.log_pos hx1)).1 hx
  calc x ^ n = Real.exp (n * Real.log x) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ Real.exp (δ * w x) := Real.exp_le_exp.2 <|
        calc n * Real.log x = δ * (n / δ * Real.log x) := by field_simp
          _ ≤ δ * w x := mul_le_mul_of_nonneg_left h1 hδ.le

end MathFinLib
