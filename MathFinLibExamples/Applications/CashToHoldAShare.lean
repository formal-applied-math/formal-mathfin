/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Using the library: the cash needed to hold one share when trading has a cost

A broker lets a client trade as long as closing all positions would never leave the client in debt.
The ask price of a share is `s`, the bid price `(1 − λ) s`, and neither moves. The client wants to
buy one share just after time `τ` and keep it. How much cash must the client start with?

Exactly the spread `λ s` (`isAdmissible_buyAndHold_iff`): the purchase costs `s` of cash, and the
share can be sold back for `(1 − λ) s`. The market also has a consistent price system, the constant
price half way between bid and ask (`isConsistentPriceSystem_midPrice`).

With a price that jumps, what one share costs depends on how it is bought: `S (τ−)` by a jump of
the holdings at `τ`, `S τ` by a jump just after `τ` (`cost_of_one_share`). For every holding of
finite variation the integral and the series that make up its cost converge (`cost_converges`).

## What the library supplies

* `MathFinLib.ProportionalCostMarket`: the market, its self-financing and admissible strategies.
* `MathFinLib.costIntegral_const`: the cost of the trades at a constant price.
* `MathFinLib.upVariation_of_monotone`: holdings that only rise are purchases.
* `MathFinLib.costIntegral_indicator_Ici`, `MathFinLib.costIntegral_indicator_Ioi`: the price of a
  trade on either side of a jump.

## Limits

For the cash needed the price is constant, so only the cost of trading is at stake; the strategy is
deterministic and the client trades once. Nothing is said about other strategies.

## Main results

* `MathFinLib.Examples.CashToHoldAShare.isSelfFinancing_buyAndHold`: buying one share and keeping it
  is self-financing from any initial cash.
* `MathFinLib.Examples.CashToHoldAShare.isAdmissible_buyAndHold_iff`: it is admissible exactly from
  an initial cash of at least `λ s`.
* `MathFinLib.Examples.CashToHoldAShare.isConsistentPriceSystem_midPrice`: the mid price with
  density `1` is a consistent price system.
* `MathFinLib.Examples.CashToHoldAShare.budget_at_midPrice`: the strategy satisfies the budget of
  the market without spread at the mid price.
* `MathFinLib.Examples.CashToHoldAShare.cost_of_one_share`: a share bought by a jump costs `S (τ−)`
  or `S τ`.
* `MathFinLib.Examples.CashToHoldAShare.cost_converges`: the cost of a holding of finite variation
  is given by a convergent integral and series.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  §I.3.

## Tags

transaction costs, bid-ask spread, admissibility, margin, consistent price system, MSC 91G10,
JEL G11
-/

@[expose] public section

open MeasureTheory MathFinLib Set Function
open scoped NNReal

namespace MathFinLib.Examples.CashToHoldAShare

variable {Ω : Type*} [MeasurableSpace Ω] {M : ProportionalCostMarket Ω} {s x : ℝ} {τ T : ℝ≥0}

/-- No share until `τ`, one share after. -/
noncomputable def shares (τ : ℝ≥0) (t : ℝ≥0) (_ : Ω) : ℝ := (Ioi τ).indicator 1 t

/-- The bank account: `x`, less the price of the share once it is bought. -/
noncomputable def cash (x s : ℝ) (τ : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := x - s * shares τ t ω

omit [MeasurableSpace Ω] in
private theorem monotone_shares (ω : Ω) : Monotone fun t ↦ shares τ t ω := fun a b hab ↦ by
  change (Ioi τ).indicator (1 : ℝ≥0 → ℝ) a ≤ (Ioi τ).indicator 1 b
  by_cases ha : a ∈ Ioi τ
  · rw [indicator_of_mem ha, indicator_of_mem (lt_of_lt_of_le (mem_Ioi.1 ha) hab : b ∈ Ioi τ)]
    exact le_rfl
  · rw [indicator_of_notMem ha]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) b

private theorem predictable_of_time (f : ℝ → ℝ) (hf : Measurable f) :
    IsStronglyPredictable M.𝓕 fun t (_ : Ω) ↦ f ((Ioi τ).indicator 1 t) := by
  refine Measurable.stronglyMeasurable (hf.comp ?_)
  have h : MeasurableSet[M.𝓕.predictable] (Ioi τ ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have heq : (fun p : ℝ≥0 × Ω ↦ (Ioi τ).indicator (1 : ℝ≥0 → ℝ) p.1)
      = (Ioi τ ×ˢ (univ : Set Ω)).indicator 1 := by
    funext p
    simp [indicator_apply]
  rw [heq]
  let _ : MeasurableSpace (ℝ≥0 × Ω) := M.𝓕.predictable
  exact measurable_const.indicator h

omit [MeasurableSpace Ω] in
private theorem variation (a b : ℝ) (ω : Ω) :
    LocallyBoundedVariationOn (fun t ↦ a + b * shares τ t ω) univ := by
  have h := ((monotone_shares (τ := τ) ω).monotoneOn univ).locallyBoundedVariationOn
  have hl : LipschitzWith ‖b‖₊ fun y : ℝ ↦ a + b * y :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      simp [Real.dist_eq, ← mul_sub, abs_mul]
  exact hl.comp_locallyBoundedVariationOn h

/-- **Buying and holding one share is self-financing** from any initial cash. -/
theorem isSelfFinancing_buyAndHold (hs : ∀ t ω, M.ask t ω = s) :
    M.IsSelfFinancing T (cash x s τ) (shares τ) where
  predictable_bank := predictable_of_time (fun y ↦ x - s * y) (by fun_prop)
  predictable_shares := predictable_of_time id measurable_id
  variation_bank ω := by
    simpa only [neg_mul, ← sub_eq_add_neg, cash] using variation (τ := τ) x (-s) ω
  variation_shares ω := by
    simpa only [zero_add, one_mul] using variation (τ := τ) 0 1 ω
  budget := .of_forall fun ω a b hab _ ↦ by
    have hup := upVariation_of_monotone (monotone_shares (τ := τ) ω)
    have hmono : Monotone (upVariation fun t ↦ shares τ t ω) := by
      rw [hup]
      exact fun c d hcd ↦ sub_le_sub_right (monotone_shares ω hcd) _
    have hask : (M.ask · ω) = fun _ ↦ s := funext fun t ↦ hs t ω
    have hbid : (M.bid · ω) = fun _ ↦ (1 - M.cost) * s :=
      funext fun t ↦ by rw [ProportionalCostMarket.bid, hs]
    rw [hask, hbid, downVariation_of_monotone (monotone_shares ω), costIntegral_const hmono _ hab,
      costIntegral_const (g := 0) monotone_const _ hab, hup]
    simp only [cash, Pi.zero_apply, sub_self, mul_zero, add_zero]
    exact le_of_eq (by ring)

/-- **The least cash for holding one share is the spread `λ s`**: with a constant ask price `s`,
buying after `τ < T` and holding is admissible exactly from an initial cash of at least `λ s`. -/
theorem isAdmissible_buyAndHold_iff [IsProbabilityMeasure M.P] (hs : ∀ t ω, M.ask t ω = s)
    (hτ : τ < T) : M.IsAdmissible T (cash x s τ) (shares τ) ↔ M.cost * s ≤ x := by
  have hs0 (ω : Ω) : 0 < s := hs 0 ω ▸ M.ask_pos 0 ω
  have hbefore (t : ℝ≥0) (ω : Ω) (ht : t ≤ τ) :
      M.liquidation (cash x s τ) (shares τ) t ω = x := by
    simp [ProportionalCostMarket.liquidation, cash, shares,
      indicator_of_notMem (show t ∉ Ioi τ from not_lt.2 ht)]
  have hafter (t : ℝ≥0) (ω : Ω) (ht : τ < t) :
      M.liquidation (cash x s τ) (shares τ) t ω = x - M.cost * s := by
    simp only [ProportionalCostMarket.liquidation, cash, shares,
      indicator_of_mem (show t ∈ Ioi τ from ht), ProportionalCostMarket.bid, hs, Pi.one_apply]
    norm_num
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isSelfFinancing_buyAndHold hs, .of_forall fun ω t _ ↦ ?_⟩⟩
  · obtain ⟨ω, hω⟩ := h.liquidation_nonneg.exists
    have h' := hω T le_rfl
    rw [hafter T ω hτ] at h'
    linarith
  · rcases le_or_gt t τ with ht | ht
    · rw [hbefore t ω ht]
      exact (mul_nonneg M.cost_pos.le (hs0 ω).le).trans h
    · rw [hafter t ω ht]
      linarith

/-- **The price half way between bid and ask, with density `1`, is a consistent price system.** -/
theorem isConsistentPriceSystem_midPrice [IsProbabilityMeasure M.P]
    (hs : ∀ t ω, M.ask t ω = s) :
    IsConsistentPriceSystem M.P M.𝓕 T M.bid M.ask (fun _ _ ↦ 1)
      (fun _ _ ↦ (1 - M.cost / 2) * s) where
  pos _ _ := one_pos
  martingale := martingale_const _ _ _
  localMartingale := ProbabilityTheory.Martingale.IsLocalMartingale (martingale_const _ _ _)
    fun _ ↦ continuous_const.isCadlag
  mem_spread := .of_forall fun ω t _ ↦ by
    have h := M.bid_lt_ask t ω
    simp only [ProportionalCostMarket.bid, hs] at h ⊢
    simp only [div_one, mem_Icc]
    constructor <;> linarith

/-- **At the mid price the client's purchase is affordable without spread**: the strategy satisfies
the budget of the frictionless market at `(1 − λ / 2) s`. -/
theorem budget_at_midPrice (hs : ∀ t ω, M.ask t ω = s) :
    ∀ᵐ ω ∂M.P, ∀ a b, a < b → b ≤ T → cash x s τ b ω - cash x s τ a ω ≤
      -costIntegral (fun _ ↦ (1 - M.cost / 2) * s) (upVariation (shares τ · ω)) a b
        + costIntegral (fun _ ↦ (1 - M.cost / 2) * s) (downVariation (shares τ · ω)) a b := by
  refine (isSelfFinancing_buyAndHold (T := T) hs).budget_of_mem_spread
    (X := fun _ _ ↦ (1 - M.cost / 2) * s) (fun _ ↦ continuous_const.isCadlag) fun t ω ↦ ?_
  have h := M.bid_lt_ask t ω
  simp only [ProportionalCostMarket.bid, hs] at h ⊢
  rw [mem_Icc]
  constructor <;> linarith

/-- **The price of one share depends on the side of the jump**: under any càdlàg ask price, a share
bought by a jump of the holdings at `τ` costs `S (τ−)`, one bought just after `τ` costs `S τ`. -/
theorem cost_of_one_share (ω : Ω) {a b : ℝ≥0} (h : τ ∈ Ioo a b) :
    costIntegral (M.ask · ω) ((Ici τ).indicator 1) a b = leftLim (M.ask · ω) τ ∧
      costIntegral (M.ask · ω) ((Ioi τ).indicator 1) a b = M.ask τ ω :=
  ⟨costIntegral_indicator_Ici _ h, costIntegral_indicator_Ioi _ h⟩

/-- **The cost of a holding of finite variation converges**: for the purchases and for the sales,
the integral of the left limits of the ask price and the series of the corrections at the right
jumps in `costIntegral` are both convergent. -/
theorem cost_converges (ω : Ω) {φ : ℝ≥0 → ℝ} (hφ : LocallyBoundedVariationOn φ univ) (a b : ℝ≥0) :
    ∀ g ∈ [upVariation φ, downVariation φ], ∃ hg : Monotone g,
      IntegrableOn (leftLim (M.ask · ω)) (Ioo a b) hg.stieltjesFunction.measure ∧
        Summable fun u : Ioo a b ↦
          (M.ask u ω - leftLim (M.ask · ω) u) * (rightLim g u - g u) := by
  intro g hg
  have hmono : Monotone g := by
    rcases List.mem_pair.1 hg with rfl | rfl
    exacts [monotone_upVariation hφ, monotone_downVariation hφ]
  have hX : IsCadlag (M.ask · ω) := M.isCadlag_ask ω
  exact ⟨hmono, integrableOn_leftLim_of_isCadlag hX hmono a b,
    summable_rightJump_mul hX hmono a b⟩

end MathFinLib.Examples.CashToHoldAShare
