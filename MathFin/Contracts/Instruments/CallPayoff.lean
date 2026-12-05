/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import MathFin.Probability.Laws.ConvexOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Analysis.Convex.Function

/-!
# Call payoffs in the strike

The call payoff `K ↦ max(S − K, 0)`, as a function of the strike, is convex
(`convexOn_call_payoff`, proved with convex order in `Probability/Laws/ConvexOrder.lean`) and
antitone. These are
facts about the payoff, before any model: the static no-arbitrage relations of option prices
(convexity in the strike, butterflies, the implied density) are these facts carried to prices by
the pricing functional (`Pricing/ConvexPricingFunctional.lean`, and under an arbitrary law
`Models/BlackScholes/StrikeConvexity.lean`).

A capped call with strikes `K₁ ≤ K₂` pays `min(max(S − K₁, 0), K₂ − K₁)`. Below `K₁` the payoff is
`0`; between `K₁` and `K₂` it tracks `S − K₁`; above `K₂` it is capped at `K₂ − K₁`. That is the
bull-call spread `max(S − K₁, 0) − max(S − K₂, 0)`, so a capped call is a long call at `K₁` and a
short call at `K₂` (`Contracts/Instruments/Options.lean` builds it that way).

## Main results

* `antitone_call_payoff`: `K ↦ max(S − K, 0)` is antitone.
* `cappedCall_eq_bull_spread`: the capped call is the bull-call spread.
* `butterfly_payoff_nonneg`: `0 ≤ max (S - K₁) 0 - 2 * max (S - (K₁ + K₃) / 2) 0 + max (S - K₃) 0`,
  the convex face of the call payoff.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.2
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

call payoff, strike convexity, capped call, bull call spread, payoff decomposition, static
replication, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

/-- **Call payoff is antitone in the strike**: higher strikes pay less.

Equivalent to monotonicity of `max(·, 0)` composed with `K ↦ S − K` (which
is itself antitone). The single-line consequence of monotonicity of `max`. -/
lemma antitone_call_payoff (S : ℝ) :
    Antitone (fun K : ℝ ↦ max (S - K) 0) :=
  fun _ _ h ↦ max_le_max (by linarith) le_rfl

/-- **Capped call as a bull call spread**: for `K₁ ≤ K₂`,
`min(max(S − K₁, 0), K₂ − K₁) = max(S − K₁, 0) − max(S − K₂, 0)`. -/
lemma cappedCall_eq_bull_spread (S K₁ K₂ : ℝ) (h : K₁ ≤ K₂) :
    min (max (S - K₁) 0) (K₂ - K₁) =
      max (S - K₁) 0 - max (S - K₂) 0 := by
  by_cases h1 : S ≤ K₁
  · have e1 : max (S - K₁) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (S - K₂) 0 = 0 := max_eq_right (by linarith)
    rw [e1, e2]
    rw [min_eq_left (by linarith : (0:ℝ) ≤ K₂ - K₁)]; ring
  push Not at h1
  by_cases h2 : S ≤ K₂
  · have e1 : max (S - K₁) 0 = S - K₁ := max_eq_left (by linarith)
    have e2 : max (S - K₂) 0 = 0 := max_eq_right (by linarith)
    rw [e1, e2]
    rw [min_eq_left (by linarith : S - K₁ ≤ K₂ - K₁)]; ring
  · push Not at h2
    have e1 : max (S - K₁) 0 = S - K₁ := max_eq_left (by linarith)
    have e2 : max (S - K₂) 0 = S - K₂ := max_eq_left (by linarith)
    rw [e1, e2]
    rw [min_eq_right (by linarith : K₂ - K₁ ≤ S - K₁)]; ring

/-- **Butterfly spread payoff non-negativity**: for any strikes `K₁`, `K₃` with midpoint
`K₂ = (K₁ + K₃)/2`, `0 ≤ max(S − K₁, 0) − 2 · max(S − (K₁+K₃)/2, 0) + max(S − K₃, 0)`.

The discrete second-difference of the convex function `K ↦ max(S − K, 0)` at
the midpoint of `K₁` and `K₃` is non-negative: this is Jensen's inequality
`f((K₁+K₃)/2) ≤ (f(K₁) + f(K₃))/2`, multiplied by 2 and rearranged. Midpoint convexity is
symmetric in the two strikes, so their order does not matter. -/
lemma butterfly_payoff_nonneg (S K₁ K₃ : ℝ) :
    0 ≤
      max (S - K₁) 0 -
        2 * max (S - (K₁ + K₃) / 2) 0 +
        max (S - K₃) 0 := by
  -- Convexity inequality at α = β = 1/2 (midpoint convex combination).
  have h_conv := (convexOn_call_payoff S).2 (Set.mem_univ K₁) (Set.mem_univ K₃)
    (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) + 1/2 = 1)
  simp only [smul_eq_mul] at h_conv
  rw [show (1/2 * K₁ + 1/2 * K₃ : ℝ) = (K₁ + K₃) / 2 from by ring] at h_conv
  -- h_conv: max(S − midpoint, 0) ≤ (1/2)·max(S−K₁, 0) + (1/2)·max(S−K₃, 0)
  -- Multiply by 2 and rearrange.
  linarith

end MathFin
