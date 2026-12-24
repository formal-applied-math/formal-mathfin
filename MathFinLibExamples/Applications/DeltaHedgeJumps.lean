/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A delta hedge and a price that gaps

A desk has sold an option and holds the delta in the stock. While the price moves without jumps, the
delta hedge leaves theta against gamma. What does a gap in the price cost?

Itô's formula with jumps answers for every path. In discounted money the gain of the **holder** of
one hedged option is

`∫ θ ds + ½ ∫ γ d[S, S]ᶜ + ∑ [v (s, S_s) - v (s, S_{s-}) - δ (s, S_{s-}) ΔS_s]`,

with one term for each jump of the price. The seller has the opposite. The delta is set just before
the jump, since nobody can trade at the price inside the gap.

* **The sign.** If the option value is convex in the price, no jump term is negative, for moves up
  and for moves down (`Market.theta_gamma_le_value_sub_holdingGain` in the library). A gap never
  helps the seller of a hedged convex option, and a second gap does not repair the first.
* **The size.** The loss of the seller from one gap is what the option is worth after it, minus the
  value before it, minus the gain of the hedge. The value after the gap is at least the intrinsic
  value. So the loss has a lower bound without a model for the value after the gap.
* **In numbers.** A desk has sold a straddle struck at 100. The stock is at 100, the straddle is
  marked at 8 at most, and its delta is 0. The stock opens at 80. The seller loses at least 12 for
  each straddle in the gap, more than the mark before it. The delta hedge gains nothing in the gap,
  because the delta was 0.

The value function `v` is the one with which the desk marks and hedges. It need not be a price of
the market, and the statement is then about the marks. It must have a delta and a gamma which are
continuous up to `T`, so an option whose payoff has a kink is covered before its expiry and not at
it. Interest is included, as all amounts are discounted. There are no costs.

## Main results

* `sellerGain_le`: jumps never help the seller of a hedged convex option.
* `gap_le_hedgedGain`: one gap, with the intrinsic value as a lower bound for the value after it.
* `sold_straddle_gap`: the sold straddle in numbers.

## References

* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II,
  section 7

## Tags

delta hedge, gap risk, jump, gamma, theta, straddle, convexity, Itô formula, JEL G13, MSC 60H05,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.DeltaHedgeJumps

open MeasureTheory ProbabilityTheory Filter Set Function MathFinLib
open scoped NNReal ENNReal Topology

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- The discounted gain of the holder of one option with the value `v (s, x)` who has sold
`δ (s, S_{s-})` units of the asset `i`. The seller who holds them has the opposite gain. -/
noncomputable def hedgedGain (M : Market ι Ω) (T : ℝ≥0) (i : ι) (S : ℝ≥0 → Ω → ℝ) (v δ : ℝ → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  v t (S t ω) - v 0 (S 0 ω)
    - M.holdingGain T i (fun z ↦ δ (min z.1 T : ℝ≥0) (leftProcess S z)) t ω

/-- The part of the gain which is there without jumps: theta, and half of gamma against the
continuous part of the quadratic variation. -/
noncomputable def thetaGamma (M : Market ι Ω) (T : ℝ≥0) (i : ι) (S : ℝ≥0 → Ω → ℝ) (θ γ : ℝ → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, θ s (S s ω) ∂ItoIntegralL2.timeMeasure
    + (1 / 2) * stochInt M.𝓕 M.P
      (covariationContinuousPart (M.holdingGain T i) (M.holdingGain T i) S S)
      (fun z ↦ γ (min z.1 T : ℝ≥0) (leftProcess S z)) t ω

/-- The gain of the holder when the price jumps from `x` to `y` at the time `s`: the distance at `y`
between the option value and its tangent line at `x`. -/
def jumpGain (v δ : ℝ → ℝ → ℝ) (s x y : ℝ) : ℝ := v s y - v s x - δ s x * (y - x)

variable {M : Market ι Ω} {Q : Measure Ω} {T : ℝ≥0} [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
  (hQ : Q ∈ M.localPricingLaws T) (i : ι) {S : ℝ≥0 → Ω → ℝ}
  (hS : ∀ t ω, S t ω = M.deflated i (min t T) ω) (hSc : ∀ ω, IsCadlag (S · ω)) {D : Set ℝ}
  (hD : IsOpen D) (hSD : ∀ t ω, S t ω ∈ D ∧ leftProcess S (t, ω) ∈ D) {v θ δ γ : ℝ → ℝ → ℝ}
  (hθ : ∀ s ∈ Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (v · x) (θ s x) s)
  (hδ : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (v s) (δ s x) x)
  (hγ : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (δ s) (γ s x) x)
  (hvc : ContinuousOn (uncurry v) (Icc 0 (T : ℝ) ×ˢ D))
  (hθc : ContinuousOn (uncurry θ) (Icc 0 (T : ℝ) ×ˢ D))
  (hδc : ContinuousOn (uncurry δ) (Icc 0 (T : ℝ) ×ˢ D))
  (hγc : ContinuousOn (uncurry γ) (Icc 0 (T : ℝ) ×ˢ D))
  (hconv : ∀ s ∈ Icc 0 (T : ℝ), ConvexOn ℝ D (v s))

include hδ hconv in
/-- For a value which is convex in the price no jump term is negative: a convex function lies above
its tangent lines. -/
theorem jumpGain_nonneg {s x y : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ jumpGain v δ s x y := by
  have h := (hconv s hs).add_deriv_mul_sub_le hx hy (hδ s hs x hx)
  unfold jumpGain
  linarith

include hQ hS hSc hD hSD hθ hδ hγ hvc hθc hδc hγc hconv

/-- **One gap in the price.** Let the option value be convex in the price. Then almost surely, for
all `t ≤ T` and each time `u` in `(0, t]`, the gain of the holder up to `t` is at least the theta
and gamma part plus the jump term at `u`. All other jumps can only add to it. -/
theorem thetaGamma_add_jumpGain_le_hedgedGain : ∀ᵐ ω ∂M.P, ∀ t ≤ T, ∀ u, 0 < u → u ≤ t →
    thetaGamma M T i S θ γ t ω + jumpGain v δ u (leftProcess S (u, ω)) (S u ω)
      ≤ hedgedGain M T i S v δ t ω := by
  filter_upwards [Market.value_sub_holdingGain_ae_eq hQ i hS hSc hD hSD hθ hδ hγ hvc hθc hδc hγc]
    with ω h t ht u hu hut
  obtain ⟨h1, h2⟩ := h t ht
  have h3 (s : Ioc 0 t) : 0 ≤ jumpGain v δ (s : ℝ≥0) (leftProcess S (s, ω)) (S s ω) :=
    jumpGain_nonneg hδ hconv ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (s.2.2.trans ht)⟩
      (hSD s ω).2 (hSD s ω).1
  exact (add_le_add_right (h1.le_tsum ⟨u, hu, hut⟩ fun s _ ↦ h3 s) _).trans_eq h2.symm

/-- **Jumps never help the seller of a hedged convex option.** Almost surely, for all `t ≤ T`, the
gain of the seller is at most the theta and gamma part of the seller. -/
theorem sellerGain_le : ∀ᵐ ω ∂M.P, ∀ t ≤ T,
    -hedgedGain M T i S v δ t ω ≤ -thetaGamma M T i S θ γ t ω := by
  filter_upwards [Market.theta_gamma_le_value_sub_holdingGain hQ i hS hSc hD hSD hθ hδ hγ hvc hθc
    hδc hγc hconv] with ω h t ht
  exact neg_le_neg (h t ht)

/-- **The loss from a gap needs no model for the value after it.** Let the value be convex in the
price and never below the intrinsic value `g`. On almost every path a gap from `x` to `y` at a time
`u ≤ t` gives the holder at least `g y - v (u, x) - δ (u, x) (y - x)` on top of theta and gamma, and
costs the seller as much. -/
theorem gap_le_hedgedGain {g : ℝ → ℝ} (hg : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, g x ≤ v s x) :
    ∀ᵐ ω ∂M.P, ∀ t ≤ T, ∀ u, 0 < u → u ≤ t → thetaGamma M T i S θ γ t ω
      + (g (S u ω) - v u (leftProcess S (u, ω))
        - δ u (leftProcess S (u, ω)) * (S u ω - leftProcess S (u, ω)))
      ≤ hedgedGain M T i S v δ t ω := by
  filter_upwards [thetaGamma_add_jumpGain_le_hedgedGain hQ i hS hSc hD hSD hθ hδ hγ hvc hθc hδc hγc
    hconv] with ω h t ht u hu hut
  refine le_trans ?_ (h t ht u hu hut)
  have h1 := hg u ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hut.trans ht)⟩ _ (hSD u ω).1
  unfold jumpGain
  linarith

/-- **A sold straddle and a gap from 100 to 80.** The straddle is struck at 100, in discounted
money, and its value is convex in the price and at least `|x - 100|`. On almost every path on which
the price falls from 100 to 80 at the time `u`, when the value just before is at most 8 and the
delta is 0, the gain of the seller up to each later time is at most `-12` plus the theta and gamma
part of the seller. -/
theorem sold_straddle_gap (hg : ∀ s ∈ Icc 0 (T : ℝ), ∀ x ∈ D, |x - 100| ≤ v s x) :
    ∀ᵐ ω ∂M.P, ∀ t ≤ T, ∀ u, 0 < u → u ≤ t → leftProcess S (u, ω) = 100 → S u ω = 80 →
      v u 100 ≤ 8 → δ u 100 = 0 →
        -hedgedGain M T i S v δ t ω ≤ -thetaGamma M T i S θ γ t ω - 12 := by
  filter_upwards [gap_le_hedgedGain hQ i hS hSc hD hSD hθ hδ hγ hvc hθc hδc hγc hconv hg]
    with ω h t ht u hu hut hx hy hv hd
  have h1 := h t ht u hu hut
  rw [hx, hy, hd, show |(80 : ℝ) - 100| = 20 by norm_num] at h1
  linarith

end MathFinLib.Examples.DeltaHedgeJumps
