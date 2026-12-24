/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib

/-!
# Hedging and bounding a floored and capped index note

A note pays the index at maturity, floored at `90` and capped at `130`:
`max 90 (min S_T 130)`. What static position replicates it, what does it cost, and between which
limits must that cost lie without any model of the index?

The payoff is written once, in the contract language. The compiler returns `90` bonds, long one
call at `90` and short one call at `130` (`compiled_hedge`), and this position pays what the note
pays in every scenario with a nonnegative index (`hedge_pathPV`). Under a pricing measure the
price is that of the three positions, and with unit numéraire it lies between
`max 90 (F − C(130))` and `min 130 (90 + C(90))`, where `F` is the forward (`price_bounds`).
Each limit uses only one of the two call quotes; with both quotes the price is exact
(`price_eq_bond_calls`).

**Illustrative.** The floor, the cap, one unit of index and the maturity `T`.

**Assumed.** The index is positive at `T` in every state, a pricing measure up to `T` is given,
and for the bounds the numéraire is one (forward units). No law of the index is specified. Issuer
default, fees and early termination are outside the contract.

## Main results

* `compiled_hedge`: the normal form of the compiled portfolio.
* `hedge_pathPV`: pathwise replication for every discount function.
* `price_eq_bond_calls`: price as bond plus call spread, for a deterministic numéraire.
* `price_bounds`: the model-free limits.

The library supplies `Contracts.Payoff.IsPiecewiseLinear.pathPV_staticHedge`,
`Contracts.StaticHedge.value_contract` and `Market.IsPricingMeasure.isNormalizedCallPrice`.

## References

* [P. Carr and D. Madan, *Towards a theory of volatility trading*][CarrMadan1998]

## Tags

structured note, static replication, call spread, model-free price bounds, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.CollaredIndexNote

open MeasureTheory MathFinLib.Contracts Set
open scoped NNReal

/-- The note's payoff at `T`, as the term sheet words it. -/
noncomputable def note (T : ℝ≥0) : Payoff Unit :=
  .max (.const 90) (.min (.obs () T) (.const 130))

/-- The hedging position: `90` bonds, long a call at `90`, short a call at `130`. -/
noncomputable def hedge : StaticHedge := ⟨90, 0, [(90, 1), (130, -1)]⟩

theorem note_piecewiseLinear (T : ℝ≥0) : (note T).IsPiecewiseLinear T :=
  .max (.const 90) (.min .obs (.const 130))

/-- **The compiler on the note.** Sorted by strike and merged, the compiled portfolio is `hedge`. -/
theorem compiled_hedge (T : ℝ≥0) : ((note T).staticHedge T).normalize = hedge := by
  norm_num [note, hedge, Payoff.staticHedge, StaticHedge.sup, StaticHedge.inf,
    StaticHedge.sub, StaticHedge.add, StaticHedge.smul, StaticHedge.posPart,
    StaticHedge.sortKinks, List.mergeSort_nil, List.mergeSort_singleton, StaticHedge.posAux,
    StaticHedge.affinePos, StaticHedge.tail, StaticHedge.normalize, insertCall]

/-- **The hedge replicates the note pathwise**: the three positions of `hedge` have the present
value of `pay T note` along every scenario with a nonnegative index at `T`. -/
theorem hedge_pathPV (T : ℝ≥0) (D : ℝ≥0 → ℝ) (s : Scenario Unit) (hs : 0 ≤ s () T) :
    (hedge.contract T).pathPV D s = (Contract.pay T (note T)).pathPV D s := by
  rw [← (note_piecewiseLinear T).pathPV_staticHedge D s hs, ← compiled_hedge,
    StaticHedge.pathPV_contract, StaticHedge.pathPV_contract, StaticHedge.eval_normalize]

/-- The redemption lies between the floor and the cap. -/
theorem note_mem (T : ℝ≥0) (s : Scenario Unit) : (note T).eval s ∈ Icc (90 : ℝ) 130 :=
  ⟨le_max_left _ _, max_le (by change (90 : ℝ) ≤ 130; norm_num) (min_le_right _ _)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- **The note costs `90` bonds and a call spread**, for a deterministic numéraire `f`. -/
theorem price_eq_bond_calls {f : ℝ≥0 → ℝ} (hQ : M.IsPricingMeasure T Q)
    (hf : ∀ t ω, M.numeraire t ω = f t) (hpos : ∀ ω, 0 ≤ M.asset () T ω) :
    M.price Q (.pay T (note T))
      = 90 * (f 0 / f T) + M.price Q (europeanCall 90 T) - M.price Q (europeanCall 130 T) := by
  have := hQ.isProb
  have hX : Integrable (fun ω ↦ f 0 / f T * M.asset () T ω) Q := by
    simpa only [Market.deflator_of_numeraire hf] using
      hQ.integrable_deflator_mul_asset (n₀ := f 0) (fun ω ↦ hf 0 ω) ()
  have h : M.price Q (.pay T (note T)) = M.price Q (hedge.contract T) := by
    simp only [Market.price_eq_value_of_numeraire hf Q]
    exact integral_congr_ae (.of_forall fun ω ↦
      (hedge_pathPV T (fun t ↦ f 0 / f t) (scenarioAt M.asset ω) (hpos ω)).symm)
  rw [h]
  simp only [Market.price_eq_value_of_numeraire hf Q]
  rw [StaticHedge.value_contract (D := fun t ↦ f 0 / f t) (X := M.asset) (T := T) hX]
  simp [hedge]
  ring

/-- **Model-free limits.** With unit numéraire and a positive index, under any pricing measure the
note's price is at least the floor and at least the forward less the cap call, and at most the cap
and at most the floor plus the floor call. The lower limit needs only the cap call's quote and the
upper limit only the floor call's; with both, `price_eq_bond_calls` gives the price itself. -/
theorem price_bounds (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    (hpos : ∀ ω, 0 < M.asset () T ω) {F : ℝ} (hF : F = M.price Q (.pay T (.obs () T))) :
    max 90 (F - M.price Q (europeanCall 130 T)) ≤ M.price Q (.pay T (note T)) ∧
      M.price Q (.pay T (note T)) ≤ min 130 (90 + M.price Q (europeanCall 90 T)) := by
  have hF0 : 0 < F := hF ▸ hQ.price_obs_pos hN hpos
  have hC := hQ.isNormalizedCallPrice hN hpos hF
  have hone : ∀ t ω, M.numeraire t ω = 1 := fun t ω ↦ by simpa using hN.numeraire_eq t ω
  have hprice := price_eq_bond_calls (f := fun _ ↦ (1 : ℝ)) hQ hone fun ω ↦ (hpos ω).le
  rw [div_one, mul_one] at hprice
  have h90 : (0 : ℝ) < 90 / F := div_pos (by norm_num) hF0
  have h130 : (0 : ℝ) < 130 / F := div_pos (by norm_num) hF0
  have hanti := hC.antitoneOn h90 h130 (by gcongr; norm_num)
  have hint := (le_max_left _ _).trans (hC.intrinsic_le _ h90)
  have h0 := (le_max_right _ _).trans (hC.intrinsic_le _ h130)
  simp only [div_mul_cancel₀ _ hF0.ne'] at hanti hint h0
  have hspread := (div_le_div_iff_of_pos_right hF0).1 hanti
  have hfloor : F - 90 ≤ M.price Q (europeanCall 90 T) := by
    have := mul_le_mul_of_nonneg_right hint hF0.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hF0.ne', div_mul_cancel₀ _ hF0.ne'] at this
  have hcap : 0 ≤ M.price Q (europeanCall 130 T) := by
    simpa [div_mul_cancel₀ _ hF0.ne'] using mul_nonneg h0 hF0.le
  have hupper : M.price Q (.pay T (note T)) ≤ 130 := by
    have := hQ.isProb
    have hle : M.price Q (europeanCall 90 T) - M.price Q (europeanCall 130 T) ≤ 40 := by
      simp only [Market.price_eq_value_of_numeraire (f := fun _ ↦ (1 : ℝ)) hone Q]
      have hX : Integrable (fun ω ↦ (1 : ℝ) / 1 * M.asset () T ω) Q := by
        simpa only [Market.deflator_of_numeraire (f := fun _ ↦ (1 : ℝ)) hone] using
          hQ.integrable_deflator_mul_asset (n₀ := 1) (fun ω ↦ hone 0 ω) ()
      have hi (K : ℝ) := integrable_europeanCall_pathPV (D := fun _ ↦ (1 : ℝ) / 1)
        (X := M.asset) (T := T) (K := K) hX
      simp only [Contract.value_eq_integral]
      rw [← integral_sub (hi 90) (hi 130)]
      refine (integral_mono ((hi 90).sub (hi 130)) (integrable_const (40 : ℝ))
        fun ω ↦ ?_).trans_eq (by simp)
      simp only [Pi.sub_apply, pathPV_europeanCall, div_one, one_mul]
      have : max (scenarioAt M.asset ω () T - 90) 0
          ≤ max (scenarioAt M.asset ω () T - 130) 0 + 40 :=
        max_le (by linarith [le_max_left (scenarioAt M.asset ω () T - 130) 0])
          (by linarith [le_max_right (scenarioAt M.asset ω () T - 130) 0])
      linarith
    linarith
  rw [hprice] at hupper ⊢
  exact ⟨max_le (by linarith) (by linarith), le_min hupper (by linarith)⟩

end MathFinLib.Examples.CollaredIndexNote
