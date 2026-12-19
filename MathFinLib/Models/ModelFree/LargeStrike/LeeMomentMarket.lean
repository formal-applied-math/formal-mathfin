/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.LargeStrike.LeeMomentFormula
public import MathFinLib.Models.ModelFree.LargeStrike.MarketImpliedVol

/-!
# Lee's moment formula for a market: the implied variance is capped by the moment index

In a market with the money-market numéraire `e^{rt}`, a pricing measure `Q` and a nonnegative
asset, if the moment `𝔼_Q[S_T^{1+p}]` is finite for some `p > 0`, the call prices are
`O(K^{−p})` (Markov's inequality, `price_europeanCall_le_of_integrable_rpow`), so by
`eventually_impliedVol_sq_le` the implied total variance of the calls at large strikes satisfies
`I(K)² T ≤ β (log(K/S₀) − rT)` eventually, for every `β > ψ(p)`, `S₀` the price of the asset
(`Market.IsPricingMeasure.eventually_impliedVol_sq_le`). With `p̃ = sup{p : 𝔼[S_T^{1+p}] < ∞}` this
is Lee's upper bound `limsup I(K)² T / log(K/F) ≤ ψ(p̃)`
(`Market.IsPricingMeasure.eventually_impliedVol_sq_le_of_lt_sSup`). The converse inequality, that
the `limsup` is not smaller, is not proved here.

## Main results

* `price_europeanCall_le_of_integrable_rpow`: Markov's inequality for the call, `C(K) ≤ A K^{−p}`.
* `Market.IsPricingMeasure.eventually_impliedVol_sq_le`: finiteness of `𝔼[S_T^{1+p}]` caps the
  implied variance by `β log(K/S₀)` for every `β > ψ(p)`.
* `Market.IsPricingMeasure.eventually_impliedVol_sq_le_of_lt_sSup`: the same at the moment index.

## References

* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

Lee moment formula, implied volatility, extreme strikes, moment index, Markov inequality,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Market

open Filter MeasureTheory Real Set MathFinLib.Contracts
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ}
  {T : ℝ≥0}

/-- **Markov's inequality for the call.** Under the money-market numéraire, a pricing measure `Q`
and a nonnegative asset with `𝔼_Q[S_T^{1+p}] < ∞`, the call struck at `K > 0` is worth at most
`e^{−rT} 𝔼_Q[S_T^{1+p}] · exp(−p log K)`. -/
theorem IsPricingMeasure.price_europeanCall_le_of_integrable_rpow (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) {p : ℝ} (hp : 0 < p)
    (hint : Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q) {K : ℝ} (hK : 0 < K) :
    M.price Q (europeanCall K T) ≤
      Real.exp (-r * T) * (∫ ω, M.asset () T ω ^ (1 + p) ∂Q) * Real.exp (-p * Real.log K) := by
  have := hQ.isProb
  have hY : Integrable (M.asset () T) Q := hQ.integrable_asset_of_numeraire_exp hN
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  have hpt (s : ℝ) (hs : 0 ≤ s) : max (s - K) 0 ≤ s ^ (1 + p) / K ^ p := by
    rcases le_total s K with h | h
    · rw [max_eq_right (sub_nonpos.2 h)]
      exact div_nonneg (Real.rpow_nonneg hs _) hKp.le
    · rw [max_eq_left (sub_nonneg.2 h), le_div_iff₀ hKp, Real.rpow_add' hs (by linarith),
        Real.rpow_one]
      have := Real.rpow_le_rpow hK.le h hp.le
      nlinarith [Real.rpow_nonneg hs p, Real.rpow_nonneg hK.le p]
  have hbound : Integrable (fun ω ↦ M.asset () T ω ^ (1 + p) / K ^ p) Q := hint.div_const _
  have hmax : Integrable (fun ω ↦ max (M.asset () T ω - K) 0) Q :=
    (hY.sub (integrable_const K)).pos_part
  rw [price_europeanCall_of_numeraire_exp hN]
  have hle : ∫ ω, max (M.asset () T ω - K) 0 ∂Q ≤ ∫ ω, M.asset () T ω ^ (1 + p) / K ^ p ∂Q :=
    integral_mono_of_nonneg (.of_forall fun ω ↦ le_max_right _ _) hbound
      (hnn.mono fun ω hω ↦ hpt _ hω)
  have hKexp : Real.exp (-p * Real.log K) = (K ^ p)⁻¹ := by
    rw [Real.rpow_def_of_pos hK, ← Real.exp_neg]; ring_nf
  calc Real.exp (-r * T) * ∫ ω, max (M.asset () T ω - K) 0 ∂Q
      ≤ Real.exp (-r * T) * ∫ ω, M.asset () T ω ^ (1 + p) / K ^ p ∂Q :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = _ := by rw [integral_div, hKexp, div_eq_mul_inv]; ring

/-- **Lee's upper bound at a finite moment.** In a market with the money-market numéraire, a
pricing measure `Q`, a nonnegative asset of positive price `S₀` and an implied volatility `I` of
the calls at large strikes, if `𝔼_Q[S_T^{1+p}] < ∞` for some `p > 0`, then for every `β > ψ(p)`,
eventually `I(K)² T ≤ β (log(K/S₀) − rT)`. -/
theorem IsPricingMeasure.eventually_impliedVol_sq_le (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) (hT : 0 < T) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hS : 0 < M.price Q (.pay T (.obs () T))) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) {p : ℝ} (hp : 0 < p)
    (hint : Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q) {β : ℝ} (hβ : leeSlope p < β) :
    ∀ᶠ K in atTop, I K ^ 2 * T ≤
      β * (Real.log (K / M.price Q (.pay T (.obs () T))) - r * T) :=
  MathFinLib.eventually_impliedVol_sq_le hS (NNReal.coe_pos.2 hT) hp hI
    ((eventually_gt_atTop 0).mono fun K hK ↦
      hQ.price_europeanCall_le_of_integrable_rpow hN hnn hp hint hK) hβ

/-- **Lee's upper bound at the moment index.** If `p̃` is the supremum of the `p > 0` with
`𝔼_Q[S_T^{1+p}] < ∞`, then for every `β > ψ(p̃)`, eventually
`I(K)² T ≤ β (log(K/S₀) − rT)`: `limsup I(K)² T / log(K/F) ≤ ψ(p̃)`. -/
theorem IsPricingMeasure.eventually_impliedVol_sq_le_of_lt_sSup (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) (hT : 0 < T) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hS : 0 < M.price Q (.pay T (.obs () T))) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I)
    (hne : {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}.Nonempty)
    (hbdd : BddAbove {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q})
    {β : ℝ}
    (hβ : leeSlope (sSup {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}) < β) :
    ∀ᶠ K in atTop, I K ^ 2 * T ≤
      β * (Real.log (K / M.price Q (.pay T (.obs () T))) - r * T) := by
  set P := {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}
  obtain ⟨p₀, hp₀⟩ := hne
  have hpos : 0 < sSup P := hp₀.1.trans_le (le_csSup hbdd hp₀)
  have hcont : ContinuousAt leeSlope (sSup P) := by
    unfold leeSlope
    exact (continuous_const.sub (continuous_const.mul
      ((Real.continuous_sqrt.comp (by fun_prop)).sub continuous_id))).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hβ))
  obtain ⟨p, hpP, hpε⟩ := exists_lt_of_lt_csSup ⟨p₀, hp₀⟩ (sub_lt_self (sSup P) hε)
  have hle : p ≤ sSup P := le_csSup hbdd hpP
  exact hQ.eventually_impliedVol_sq_le hN hT hnn hS hI hpP.1 hpP.2
    (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))

end MathFinLib.Market
