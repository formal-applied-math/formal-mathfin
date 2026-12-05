/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.StrikeConvexity
public import MathFin.Pricing.Market

/-!
# Static spread no-arbitrage relations (bull-call, butterfly)

Two static no-arbitrage payoff inequalities at expiry, both expressing
*structural properties of the call payoff in the strike*:

* **Bull-call spread** `max(S − K₂, 0) ≤ max(S − K₁, 0)` for `K₁ ≤ K₂`:
  the payoff `K ↦ max(S − K, 0)` is *antitone* in `K`.
* **Butterfly spread** `0 ≤ max(S − K₁, 0) − 2 · max(S − (K₁+K₃)/2, 0) +
  max(S − K₃, 0)`: the payoff is *convex* in `K`, so its discrete
  second-difference at the midpoint is non-negative.

These are not two independent theorems; they are the *antitone* and *convex*
faces of `K ↦ max(S − K, 0)`. Both structural facts are recorded in
`Contracts/Instruments/CallPayoff.lean` (`antitone_call_payoff`) and
`Probability/Laws/ConvexOrder.lean` (`convexOn_call_payoff`).

The same convexity, applied infinitesimally rather than discretely, yields
non-negativity of the second `K`-derivative of the European call price —
i.e. the Breeden-Litzenberger implied PDF.

## Main results

* `bull_call_spread_payoff_le`: for `K₁ ≤ K₂`, `max (S - K₂) 0 ≤ max (S - K₁) 0`.
* `butterfly_payoff_nonneg`: `0 ≤ max (S - K₁) 0 - 2 * max (S - (K₁ + K₃) / 2) 0 + max (S - K₃) 0`.
  Both are payoff inequalities at expiry, not statements about prices.
* `Contracts.pathPV_butterfly_nonneg`, `Market.price_butterfly_nonneg`: the butterfly contract
  (`Contracts.butterfly`) pays a nonnegative amount on every path, so it has a nonnegative price in
  every market, under every measure.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.5; ch. 12
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

bull spread, butterfly spread, static arbitrage, call payoff, Breeden–Litzenberger, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin

/-- **Bull-call spread payoff non-negativity**: for `K₁ ≤ K₂`,
`max(S − K₂, 0) ≤ max(S − K₁, 0)`. Antitone face of the call payoff in `K`. -/
lemma bull_call_spread_payoff_le (S K₁ K₂ : ℝ) (h : K₁ ≤ K₂) :
    max (S - K₂) 0 ≤ max (S - K₁) 0 :=
  antitone_call_payoff S h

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

section Contracts

open Contracts MeasureTheory
open scoped NNReal

/-- **A butterfly pays a nonnegative amount**, along every scenario under a discount that is
nonnegative at its maturity, whatever the sign of its wing `h`: what it pays is the second
difference of the convex call payoff (`butterfly_payoff_nonneg`). -/
theorem Contracts.pathPV_butterfly_nonneg {D : ℝ≥0 → ℝ} {T : ℝ≥0} (hD : 0 ≤ D T)
    (s : Scenario Unit) (K h : ℝ) : 0 ≤ (butterfly K h T).pathPV D s := by
  have hb := butterfly_payoff_nonneg (s () T) (K - h) (K + h)
  rw [show (K - h + (K + h)) / 2 = K by ring] at hb
  simp only [butterfly, europeanCall, europeanCallPayoff, Contract.pathPV_both,
    Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval]
  exact (mul_nonneg hD hb).trans_eq (by ring)

/-- **A butterfly has a nonnegative price in every market**, under every measure: the deflator is
positive and the butterfly pays a nonnegative amount on every path. It needs no integrability: a
non-integrable payoff's price is the junk `0`, which is nonnegative too, so the statement has
pricing content when `Q` is a pricing measure and the three calls are integrable. With them,
`Contract.value_both` would turn this into the midpoint convexity of call prices in the strike,
which is not stated here. -/
theorem Market.price_butterfly_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market Unit Ω)
    (Q : Measure Ω) (K h : ℝ) (T : ℝ≥0) :
    0 ≤ M.price Q (butterfly K h T) :=
  integral_nonneg fun ω ↦ pathPV_butterfly_nonneg (M.deflator_pos T ω).le _ K h

end Contracts

end MathFin
