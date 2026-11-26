/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scales that dominate the logarithm

A scale `w` on the reals dominates the logarithm when `w x / log x → ∞` as `x → ∞`. Such a scale
tends to infinity, and `log x / w x → 0`. The identity is one: `x / log x → ∞`.

These are the growth facts behind the large-strike asymptotics of implied volatility in a scale
`w` (`ImpliedVolLargeStrike.lean`), where the condition says that the tail decays faster than
every power.

## Main results

* `tendsto_div_log_atTop`: `x / log x → ∞`.
* `tendsto_atTop_of_tendsto_div_log`: if `w x / log x → ∞` then `w x → ∞`.
* `tendsto_log_div_of_tendsto_div_log`: if `w x / log x → ∞` then `log x / w x → 0`.

## Tags

logarithmic growth, growth condition, scale function, asymptotics, MSC 60E15
-/

@[expose] public section

namespace MathFin

open Filter Topology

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
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) : Tendsto w atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [hw.eventually_ge_atTop (max M 0),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
  have h3 : max M 0 * Real.log x ≤ w x := (le_div_iff₀ (by linarith)).1 h1
  nlinarith [le_max_left M 0, le_max_right M 0]

/-- The logarithm is negligible against a scale that dominates it: `log x / w x → 0`. -/
theorem tendsto_log_div_of_tendsto_div_log
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    Tendsto (fun x ↦ Real.log x / w x) atTop (𝓝 0) :=
  hw.inv_tendsto_atTop.congr fun x ↦ by simp [inv_div]

end MathFin
