/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Risk.Credit.TrancheLeg
public import MathFin.Models.ModelFree.CallSpreadDigital
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The loss distribution implied by the tranche strip

Bagaria ch. 18 §18.4.4: a tranche `[a, d]` absorbs the portfolio loss between `a` and `d`, so its
payoff `tranchePayoff a d` is a call spread on a single scalar variable, the loss fraction `L`
(eq. 18.9); the whole capital structure is a strip of call spreads on `L`, and by the
Breeden–Litzenberger theorem a strip of call spreads on a variable determines that variable's
distribution. This module states that determination theorem on the library's contract vocabulary:
two probability models whose tranche legs `trancheLeg a d T` have one value on a deterministic
discount curve give one law to the portfolio loss at `T`.

The proof composes two results the library already has. `value_trancheLeg` prices the leg as the
discounted expected `tranchePayoff`, so each leg value is the discount factor times a bull-call
spread of the loss over `[a, d]`; equal leg values at every attachment and detachment point (with
a positive discount factor at the payment date) are equal call spreads of the loss. And
`tendsto_call_spread` says the call spread of an integrable variable tends, as the width goes to
zero, to the mass the law puts above the strike. So equal strips give equal tails
`Q₁ {a < X () T} = Q₂ {a < X () T}` at every level, and tails determine a finite Borel measure on
ℝ (`Measure.ext_of_Iic`, the closing step of `measure_eq_of_integral_call_eq`).

## Main results

* `map_eq_of_trancheLeg_values_eq`: two probability models with measurable and integrable loss
  fraction at `T` whose tranche legs have one value on a deterministic discount curve positive at
  the payment date give one law to the portfolio loss at `T`: `Q₁.map (X () T) = Q₂.map (X () T)`.

## Scope

What the strip recovers is the law of the loss fraction at the strip's maturity and nothing more:
the statement's conclusion is the equality of the two loss laws at `T`. Which names defaulted, or
any other information the copula carries and the loss fraction does not, is outside it —
`trancheLeg`'s law-agnostic value is the only input. The recovery is not constructive here: the
theorem does not build a loss law from a strip, it says two models with one strip have one law.
The strike-width limit behind `tendsto_call_spread` needs the loss fraction integrable under each
law, which is what `hL₁`, `hL₂` carry. The strip hypothesis ranges over all real attachment and
detachment levels, `a < d` in `ℝ`, not only over the capital structure's tranches of the loss
range: a law supported outside `[0, 1]` is told apart by the legs at levels below 0 and above 1,
which is what frees the statement from any support hypothesis on the loss.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, §18.4.4
* [Breeden and Litzenberger, *Prices of state-contingent claims implicit in option
  prices*][BreedenLitzenberger1978]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 25

## Tags

credit tranche, CDO, tranche strip, implied loss distribution, Breeden–Litzenberger, call spread,
attachment point, detachment point, MSC 91G40, JEL G13
-/

@[expose] public section

open MeasureTheory Filter Set

namespace MathFin.Contracts

open scoped NNReal

/-- The expected tranche payoff is the bull-call spread of the loss over `[a, d]` divided by the
tranche width: the strip is a book of call spreads on the loss (`tranchePayoff`, eq. 18.9 in
Bagaria ch. 18). -/
private theorem integral_tranchePayoff_eq_div {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {X : Unit → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hL : Integrable (X () T) Q) (a d : ℝ) :
    ∫ ω, tranchePayoff a d (X () T ω) ∂Q
      = (∫ ω, max (X () T ω - a) 0 ∂Q - ∫ ω, max (X () T ω - d) 0 ∂Q) / (d - a) := by
  have h₁ : Integrable (fun ω ↦ max (X () T ω - a) 0) Q := (hL.sub (integrable_const a)).pos_part
  have h₂ : Integrable (fun ω ↦ max (X () T ω - d) 0) Q := (hL.sub (integrable_const d)).pos_part
  have hpay : (fun ω ↦ tranchePayoff a d (X () T ω))
      = fun ω ↦ (max (X () T ω - a) 0 - max (X () T ω - d) 0) / (d - a) := by
    funext ω
    simp [tranchePayoff, posPart_def]
  rw [hpay, integral_div, integral_sub h₁ h₂]

/-- **The loss distribution implied by the tranche strip** (Bagaria ch. 18, §18.4.4). Two
probability models whose tranche legs `trancheLeg a d T` have one value on a deterministic
discount curve give one law to the portfolio loss at `T`: `Q₁.map (X () T) = Q₂.map (X () T)`.
The loss fraction is measurable (`hLm`, so the loss has a law) and integrable under each law
(`hL₁`, `hL₂` — the strike-width limit of the call spread needs it), and the curve is positive
at the payment date (`hDT`, so the discount factor cancels).

Proof: each leg value is the discount factor times a call spread of the loss over `[a, d]`
(`integral_tranchePayoff_eq_div`, from `value_trancheLeg` and `tranchePayoff`), so equal values at
every `a < d` are equal call spreads at every strike and width. The spreads tend to the digital
(`tendsto_call_spread`), so the tails `Q₁ {K < X () T}` and `Q₂ {K < X () T}` agree at every
strike, and tails determine the law (`Measure.ext_of_Iic`, as in
`measure_eq_of_integral_call_eq`). -/
theorem map_eq_of_trancheLeg_values_eq {Ω : Type*} [MeasurableSpace Ω]
    {Q₁ Q₂ : Measure Ω} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {X : Unit → ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → ℝ} (T : ℝ≥0)
    (hLm : Measurable (X () T)) (hL₁ : Integrable (X () T) Q₁) (hL₂ : Integrable (X () T) Q₂)
    (hDT : 0 < D T)
    (h : ∀ a d : ℝ, a < d →
      (trancheLeg a d T).value Q₁ (fun t _ ↦ D t) X
        = (trancheLeg a d T).value Q₂ (fun t _ ↦ D t) X) :
    Q₁.map (X () T) = Q₂.map (X () T) := by
  have hF (a d : ℝ) (had : a < d) :
      (∫ ω, max (X () T ω - a) 0 ∂Q₁ - ∫ ω, max (X () T ω - d) 0 ∂Q₁)
        = (∫ ω, max (X () T ω - a) 0 ∂Q₂ - ∫ ω, max (X () T ω - d) 0 ∂Q₂) := by
    have hv := h a d had
    rw [value_trancheLeg, value_trancheLeg, integral_tranchePayoff_eq_div hL₁ a d,
      integral_tranchePayoff_eq_div hL₂ a d, div_eq_inv_mul, div_eq_inv_mul, ← mul_assoc,
      ← mul_assoc] at hv
    exact mul_left_cancel₀ (mul_ne_zero hDT.ne' (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt had)))) hv
  have htail (K : ℝ) : Q₁.real {ω | K < X () T ω} = Q₂.real {ω | K < X () T ω} := by
    refine tendsto_nhds_unique (tendsto_call_spread hLm hL₁ K) ?_
    refine (tendsto_call_spread hLm hL₂ K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    exact congrArg (· / h) (hF K (K + h) (by linarith)).symm
  have hmap (K : ℝ) : (Q₁.map (X () T)) (Ioi K) = (Q₂.map (X () T)) (Ioi K) := by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).1 ?_
    rw [← measureReal_def, ← measureReal_def,
      map_measureReal_apply hLm measurableSet_Ioi, map_measureReal_apply hLm measurableSet_Ioi]
    exact htail K
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, hmap a]

end MathFin.Contracts
