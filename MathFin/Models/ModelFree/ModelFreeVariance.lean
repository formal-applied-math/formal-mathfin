/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.ModelFree.CarrMadanLaw
public import MathFin.Models.ModelFree.CarrMadanMarket

/-!
# Model-free implied variance: the `1/K²` strip of out-of-the-money options

The fair variance of a variance swap, the quantity behind the VIX, is read off a strip of
out-of-the-money option prices with no model for the asset. With unit numéraire, a pricing measure
`Q`, a positive asset `S` and its forward `F = 𝔼_Q[S_T]`, the log contract is spanned by the puts
below the forward and the calls above it, weighted by `1/K²`:

  `𝔼_Q[log(F/S_T)] = ∫₀^F P(K)/K² dK + ∫_F^∞ C(K)/K² dK`,

and the fair variance is `(2/T)` times it. With unit numéraire the market's put and call prices
are the `Q`-expectations of the payoffs, so this is the Carr–Madan decomposition of the log
contract for the law of `S_T` under `Q` (`integral_log_eq_strip` of `CarrMadanLaw.lean`) at the
strike `κ = F`, where the forward term `κ⁻¹ (𝔼_Q[S_T] − κ)` vanishes. The strip is finite exactly
when the log contract has a finite price (`integrable_log_iff_integrableOn_strip`); the
hypothesis here is that it is, and `log S_T` is then integrable. Unlike `carrMadan_spanning` there
is no bounded range of strikes.

## Main results

* `Market.IsPricingMeasure.integral_asset_pos`: the forward of an almost surely positive asset is
  positive.
* `Market.IsPricingMeasure.integral_log_eq_strip`: if the strip is integrable, `log S_T` is
  integrable and `𝔼_Q[log(F/S_T)]` is the strip, for any `Q` with `𝔼_Q[S_T] = F`.

## References

* [Demeterfi et al., *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]
* [P. Carr and D. Madan, *Towards a theory of volatility trading*][CarrMadan1998]

## Tags

model-free variance, VIX, variance swap, static replication, log contract, strip of options,
JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFin.Contracts
open scoped NNReal

namespace MathFin.Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- The forward of a positive asset is positive. -/
theorem IsPricingMeasure.integral_asset_pos (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket 0) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) :
    0 < ∫ x, M.asset () T x ∂Q := by
  have := hQ.isProb
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x h ↦ h.le)
    (hQ.integrable_asset hN)).2 ?_
  rw [measure_congr (ae_eq_univ.2 (ae_iff.1 (hpos.mono fun x h ↦ h.ne')) :
    Function.support (M.asset () T) =ᵐ[Q] univ)]
  simp

/-- **Model-free implied variance.** In a market with unit numéraire, let `Q` be a pricing
measure up to `T` under which the asset `S_T` is positive almost surely, with forward
`F = 𝔼_Q[S_T]`. If the strip of out-of-the-money option prices weighted by `1/K²` is integrable,
then `log S_T` is `Q`-integrable and
`𝔼_Q[log(F/S_T)] = ∫₀^F P(K)/K² dK + ∫_F^∞ C(K)/K² dK`,
with `P(K)`, `C(K)` the market's prices of the European put and call at strike `K` and maturity
`T`. The fair variance of a variance swap, `(2/T)·𝔼_Q[log(F/S_T)]` when the asset has forward
`𝔼_Q[S_T] = F`, is `(2/T)` times the strip, whatever the model for the asset. It is the Carr–Madan
decomposition `MathFin.integral_log_eq_strip` for the law of `S_T` under `Q` at `κ = F`. -/
theorem IsPricingMeasure.integral_log_eq_strip (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket 0) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) {F : ℝ}
    (hF : ∫ x, M.asset () T x ∂Q = F)
    (hP : IntegrableOn (fun K ↦ M.price Q (europeanPut K T) / K ^ 2) (Ioc 0 F))
    (hC : IntegrableOn (fun K ↦ M.price Q (europeanCall K T) / K ^ 2) (Ioi F)) :
    Integrable (fun x ↦ Real.log (M.asset () T x)) Q ∧
      ∫ x, Real.log (F / M.asset () T x) ∂Q =
        (∫ K in Ioc 0 F, M.price Q (europeanPut K T) / K ^ 2) +
          ∫ K in Ioi F, M.price Q (europeanCall K T) / K ^ 2 := by
  have := hQ.isProb
  have hY : Integrable (M.asset () T) Q := hQ.integrable_asset hN
  have hm : AEMeasurable (M.asset () T) Q := hY.aemeasurable
  have hFpos : 0 < F := hF ▸ hQ.integral_asset_pos hN hpos
  have : IsProbabilityMeasure (Q.map (M.asset () T)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have eP (K : ℝ) : (K ^ 2)⁻¹ * ∫ y, max (K - y) 0 ∂(Q.map (M.asset () T)) =
      M.price Q (europeanPut K T) / K ^ 2 := by
    rw [integral_map hm (Measurable.aestronglyMeasurable (by fun_prop)),
      price_europeanPut_of_numeraire_exp (r := 0) hN, neg_zero, zero_mul, Real.exp_zero,
      one_mul, div_eq_inv_mul]
  have eC (K : ℝ) : (K ^ 2)⁻¹ * ∫ y, max (y - K) 0 ∂(Q.map (M.asset () T)) =
      M.price Q (europeanCall K T) / K ^ 2 := by
    rw [integral_map hm (Measurable.aestronglyMeasurable (by fun_prop)),
      price_europeanCall_of_numeraire_exp (r := 0) hN, neg_zero, zero_mul, Real.exp_zero,
      one_mul, div_eq_inv_mul]
  have hmean : ∫ y, y ∂(Q.map (M.asset () T)) = F := by
    rw [integral_map hm measurable_id'.aestronglyMeasurable]
    exact hF
  obtain ⟨hlog, h⟩ := MathFin.integral_log_eq_strip (μ := Q.map (M.asset () T)) hFpos
    ((ae_map_iff hm (measurableSet_lt measurable_const measurable_id)).2 hpos)
    ((integrable_map_measure measurable_id'.aestronglyMeasurable hm).2 hY)
    (hP.congr_fun (fun K _ ↦ (eP K).symm) measurableSet_Ioc)
    (hC.congr_fun (fun K _ ↦ (eC K).symm) measurableSet_Ioi)
  have hlogS : Integrable (fun x ↦ Real.log (M.asset () T x)) Q :=
    (integrable_map_measure Real.measurable_log.aestronglyMeasurable hm).1 hlog
  refine ⟨hlogS, ?_⟩
  rw [integral_map hm Real.measurable_log.aestronglyMeasurable, hmean,
    setIntegral_congr_fun measurableSet_Ioc fun K _ ↦ eP K,
    setIntegral_congr_fun measurableSet_Ioi fun K _ ↦ eC K, sub_self, mul_zero, add_zero] at h
  calc ∫ x, Real.log (F / M.asset () T x) ∂Q
      = ∫ x, (Real.log F - Real.log (M.asset () T x)) ∂Q :=
        integral_congr_ae (hpos.mono fun x hx ↦ Real.log_div hFpos.ne' hx.ne')
    _ = Real.log F - ∫ x, Real.log (M.asset () T x) ∂Q := by
        rw [integral_sub (integrable_const _) hlogS]
        simp
    _ = _ := by rw [h]; ring

end MathFin.Market
