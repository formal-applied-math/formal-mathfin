/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith.Frontend

/-!
# The call payoff, before any law

The call payoff `(x − K)⁺ = max (x − K) 0` as a function of the spot `x` and of the strike `K`:
convex in each, antitone in the strike, and `1`-Lipschitz in the strike. These are facts about
a single payoff, with no measure in sight. The call transform of a law
(`Probability/Laws/CallTransform.lean`) integrates them, the static no-arbitrage relations of
option prices (`Pricing/ConvexPricingFunctional.lean`) carry them through a pricing functional,
and convex order (`Probability/Laws/ConvexOrder.lean`) tests laws against the first.

## Main results

* `convexOn_call_payoff_spot`, `convexOn_call_payoff`: the call payoff `max(S − K, 0)` is convex
  in the spot and in the strike; the second, with spot and strike swapped, is the put payoff.
* `antitone_call_payoff`: `K ↦ max(S − K, 0)` is antitone.
* `abs_call_payoff_sub_le`: `|(x − k₁)⁺ − (x − k₂)⁺| ≤ |k₁ − k₂|`, the bound that dominates every
  strike difference quotient of a call price.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.2
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

call payoff, strike convexity, Lipschitz payoff, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Set

/-- **Call payoff is convex in the spot**: `S ↦ max(S − K, 0)` is the positive part of an affine
function. -/
lemma convexOn_call_payoff_spot (K : ℝ) : ConvexOn ℝ univ fun S : ℝ ↦ max (S - K) 0 :=
  ((convexOn_id convex_univ).sub (concaveOn_const K convex_univ)).sup
    (convexOn_const 0 convex_univ)

/-- **Call payoff is convex in the strike**: `K ↦ max(S − K, 0)` is convex. Read in the spot, it
is the put payoff `x ↦ (S − x)⁺`.

This is the structural spine of static option-price no-arbitrage relations. Butterfly
non-negativity and Breeden–Litzenberger PDF positivity are discrete and infinitesimal
consequences (respectively) of this single fact, after passing through risk-neutral
expectation. -/
lemma convexOn_call_payoff (S : ℝ) : ConvexOn ℝ univ fun K : ℝ ↦ max (S - K) 0 :=
  ((convexOn_const S convex_univ).sub (concaveOn_id convex_univ)).sup
    (convexOn_const 0 convex_univ)

/-- **Call payoff is antitone in the strike**: higher strikes pay less.
Equivalent to monotonicity of `max(·, 0)` composed with `K ↦ S − K` (which
is itself antitone). The single-line consequence of monotonicity of `max`. -/
lemma antitone_call_payoff (S : ℝ) :
    Antitone (fun K : ℝ ↦ max (S - K) 0) :=
  fun _ _ h ↦ max_le_max (by linarith) le_rfl

/-- **The call payoff is `1`-Lipschitz in the strike**: `|(x − k₁)⁺ − (x − k₂)⁺| ≤ |k₁ − k₂|`
(Mathlib's `abs_max_sub_max_le_abs`). -/
lemma abs_call_payoff_sub_le (x k₁ k₂ : ℝ) :
    |max (x - k₁) 0 - max (x - k₂) 0| ≤ |k₁ - k₂| :=
  (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])

end MathFinLib
