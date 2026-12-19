/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Second derivatives, from a formula or from convexity

A higher-order sensitivity is usually computed by differentiating an explicit formula for a
lower-order one: gamma as `∂_S Φ(d₁)`, because the call delta is `Φ(d₁)`. That computation is a
statement about the formula. It becomes a statement about the price once the formula is known
to *be* the price's derivative on a neighbourhood of the point: then `deriv` of the price agrees
with the formula near the point, and so do their derivatives there.

* `hasDerivAt_deriv_of_eventually`: `f' = g` near `x` and `g'(x) = c` give `(deriv f)'(x) = c`.
* `hasDerivAt_deriv_param_of_eventually`: the same for a mixed partial `s ↦ ∂_y F(s, y)` at
  `x`, when `∂_y F(s, y) = g s` for every `s` near `x`.
* `deriv_nonneg_of_monotoneOn`, `deriv_nonpos_of_antitoneOn`: a function monotone (antitone) on
  an open set has a non-negative (non-positive) derivative there, with no differentiability
  assumed.
* `deriv_deriv_nonneg_of_convexOn`: the converse direction of the second-derivative test. A
  convex function's second derivative is non-negative on an open set where it is
  differentiable.
* `monotoneOn_of_deriv_nonneg_of_differentiableAt`: the first-derivative test with its
  hypotheses read at every point of a convex set, as a sensitivity formula delivers them; and
  `antitoneOn_of_deriv_nonpos_of_differentiableAt`.

## Main results

* `hasDerivAt_deriv_param_of_eventually`: if `F s` has derivative `g s` at `y` for all `s` near
  `x` and `g` has derivative `g'` at `x`, then `s ↦ deriv (F s) y` has derivative `g'` at `x`.
* `deriv_nonneg_of_monotoneOn`, `deriv_nonpos_of_antitoneOn`: the sign of `deriv f` on an open
  set where `f` is monotone, resp. antitone.
* `deriv_deriv_nonneg_of_convexOn`: a function convex on an open set `S` and differentiable at
  every point of `S` has `0 ≤ deriv (deriv f) x` for `x ∈ S`.
* `monotoneOn_of_deriv_nonneg_of_differentiableAt`: differentiable at every point of a convex set
  `D` with `0 ≤ deriv f` there gives `MonotoneOn f D`.

## Tags

gamma, second derivative, convexity test, monotonicity test, Greeks, sensitivity,
differentiation of formula,
MSC 91G20, JEL G13
-/

@[expose] public section

open Topology

namespace MathFinLib

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- If `f` has derivative `g y` at every `y` near `x`, and `g` has derivative `g'` at `x`,
then `deriv f` has derivative `g'` at `x`: the second derivative of `f` at `x` is the
derivative of its first-derivative formula. -/
theorem hasDerivAt_deriv_of_eventually {f g : 𝕜 → E} {x : 𝕜} {g' : E}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (hg : HasDerivAt g g' x) :
    HasDerivAt (deriv f) g' x :=
  hg.congr_of_eventuallyEq (hf.mono fun _ hy ↦ hy.deriv)

/-- The mixed-partial form: if for every `s` near `x` the function `F s` has derivative
`g s` at `y`, and `g` has derivative `g'` at `x`, then `s ↦ deriv (F s) y` has derivative
`g'` at `x`. -/
theorem hasDerivAt_deriv_param_of_eventually {F : 𝕜 → 𝕜 → E} {g : 𝕜 → E} {x y : 𝕜} {g' : E}
    (hF : ∀ᶠ s in 𝓝 x, HasDerivAt (F s) (g s) y) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ deriv (F s) y) g' x :=
  hg.congr_of_eventuallyEq (hF.mono fun _ hs ↦ hs.deriv)

/-- **The derivative of a function monotone on an open set is non-negative there.** No
differentiability is assumed: where `f` is not differentiable, `deriv f x = 0`. The sign of a
Greek then follows from the monotonicity of the price, which a payoff argument gives without a
formula (`MathFinLib/Models/BlackScholes/PayoffFlow.lean`). -/
theorem deriv_nonneg_of_monotoneOn {S : Set ℝ} {f : ℝ → ℝ} (hf : MonotoneOn f S) (hS : IsOpen S)
    {x : ℝ} (hx : x ∈ S) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_isOpen hS hx]
  exact hf.derivWithin_nonneg

/-- **The derivative of a function antitone on an open set is non-positive there**: the antitone
twin of `deriv_nonneg_of_monotoneOn`. -/
theorem deriv_nonpos_of_antitoneOn {S : Set ℝ} {f : ℝ → ℝ} (hf : AntitoneOn f S) (hS : IsOpen S)
    {x : ℝ} (hx : x ∈ S) : deriv f x ≤ 0 := by
  rw [← derivWithin_of_isOpen hS hx]
  exact hf.derivWithin_nonpos

/-- A convex function has a non-negative second derivative on an open set where it is
differentiable: its derivative is monotone there (`ConvexOn.monotoneOn_deriv`), and a monotone
function's derivative is non-negative. The converse direction of `convexOn_of_deriv2_nonneg'`. -/
theorem deriv_deriv_nonneg_of_convexOn {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    (hS : IsOpen S) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) {x : ℝ} (hx : x ∈ S) :
    0 ≤ deriv (deriv f) x :=
  deriv_nonneg_of_monotoneOn (hf.monotoneOn_deriv hd) hS hx

/-- A function differentiable at every point of a convex set, with non-negative derivative there,
is monotone on it: `monotoneOn_of_deriv_nonneg`, whose continuity and differentiability
hypotheses the pointwise ones give. -/
theorem monotoneOn_of_deriv_nonneg_of_differentiableAt {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℝ} (hf : ∀ x ∈ D, DifferentiableAt ℝ f x) (h : ∀ x ∈ D, 0 ≤ deriv f x) :
    MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableWithinAt)
    fun x hx ↦ h x (interior_subset hx)

/-- A function differentiable at every point of a convex set, with non-positive derivative there,
is antitone on it: `antitoneOn_of_deriv_nonpos` read pointwise. -/
theorem antitoneOn_of_deriv_nonpos_of_differentiableAt {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℝ} (hf : ∀ x ∈ D, DifferentiableAt ℝ f x) (h : ∀ x ∈ D, deriv f x ≤ 0) :
    AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableWithinAt)
    fun x hx ↦ h x (interior_subset hx)

end MathFinLib
