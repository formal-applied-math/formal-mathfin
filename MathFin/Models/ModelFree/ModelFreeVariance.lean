/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.ModelFree.CarrMadanMarket

/-!
# Model-free implied variance: the `1/K²` strip of out-of-the-money options

The fair variance of a variance swap, the quantity behind the VIX, is read off a strip of
out-of-the-money option prices with no model for the asset. With unit numéraire, a pricing measure
`Q`, a positive asset `S` and its forward `F = 𝔼_Q[S_T]`, the log contract is spanned by the puts
below the forward and the calls above it, weighted by `1/K²`:

  `𝔼_Q[log(F/S_T)] = ∫₀^F P(K)/K² dK + ∫_F^∞ C(K)/K² dK`,

and the fair variance is `(2/T)` times it. The pathwise identity behind it holds for every
`s, F > 0`:

  `s/F − 1 − log(s/F) = ∫₀^F (K − s)⁺/K² dK + ∫_F^∞ (s − K)⁺/K² dK`

(`lintegral_strip_pathwise`); both integrands are nonnegative, so Tonelli applies with no
integrability hypothesis, and `Q`-integrating it gives the identity in `[0, ∞]`
(`Market.IsPricingMeasure.lintegral_logStrip`). The strip is finite exactly when the log contract
has a finite price; then `log S_T` is integrable and the identity holds in `ℝ`
(`Market.IsPricingMeasure.integral_log_eq_strip`). Unlike `carrMadan_spanning` it has no
bounded range of strikes.

## Main results

* `lintegral_strip_pathwise`: the pathwise identity above, in `[0, ∞]`.
* `Market.IsPricingMeasure.lintegral_logStrip`: for a positive asset with `𝔼_Q[S_T] = F`,
  `𝔼_Q[S_T/F − 1 − log(S_T/F)]` is the strip of the market's put and call prices, in `[0, ∞]`.
* `Market.IsPricingMeasure.integral_log_eq_strip`: if the strip is finite, `log S_T` is integrable
  and `𝔼_Q[log(F/S_T)]` is the strip, for any `Q` with `𝔼_Q[S_T] = F`.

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
open scoped NNReal ENNReal

namespace MathFin

/-- A nonnegative continuous integrand over a compact interval, with a primitive: its lower
integral over `(a, b]` is the increment of the primitive. -/
theorem lintegral_Ioc_ofReal_eq {a b : ℝ} (hab : a ≤ b) {g A : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ K ∈ Icc a b, 0 ≤ g K)
    (hA : ∀ K ∈ Icc a b, HasDerivAt A (g K) K) :
    ∫⁻ K in Ioc a b, ENNReal.ofReal (g K) = ENNReal.ofReal (A b - A a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun K hK ↦ hg0 K (Ioc_subset_Icc_self hK))),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun K hK ↦ hA K (by rwa [uIcc_of_le hab] at hK)) (hg.intervalIntegrable_of_Icc hab)]

/-- **The pathwise strip identity.** For `s, F > 0`,
`∫₀^F (K − s)⁺/K² dK + ∫_F^∞ (s − K)⁺/K² dK = s/F − 1 − log(s/F)`, in `[0, ∞]`: the integrand
`(K − s)/K²` has the primitive `log K + s/K`. -/
theorem lintegral_strip_pathwise {s F : ℝ} (hs : 0 < s) (hF : 0 < F) :
    (∫⁻ K in Ioc 0 F, ENNReal.ofReal (max (K - s) 0 / K ^ 2)) +
      ∫⁻ K in Ioi F, ENNReal.ofReal (max (s - K) 0 / K ^ 2) =
        ENNReal.ofReal (s / F - 1 - Real.log (s / F)) := by
  have hder (K : ℝ) (hK : K ≠ 0) :
      HasDerivAt (fun K ↦ Real.log K + s / K) ((K - s) / K ^ 2) K := by
    refine ((Real.hasDerivAt_log hK).add
      ((hasDerivAt_const K s).div (hasDerivAt_id K) hK)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hval : Real.log F + s / F - (Real.log s + s / s) = s / F - 1 - Real.log (s / F) := by
    rw [Real.log_div hs.ne' hF.ne', div_self hs.ne']
    ring
  have hzero {t : Set ℝ} (ht : MeasurableSet t) {f : ℝ → ℝ} (hf : ∀ K ∈ t, f K = 0) :
      ∫⁻ K in t, ENNReal.ofReal (f K / K ^ 2) = 0 :=
    (setLIntegral_congr_fun ht fun K hK ↦ by
      rw [hf K hK, zero_div, ENNReal.ofReal_zero]).trans lintegral_zero
  rcases le_or_gt s F with hsF | hFs
  · rw [hzero measurableSet_Ioi (f := fun K ↦ max (s - K) 0) fun K hK ↦
      max_eq_right (by linarith [mem_Ioi.1 hK]), add_zero, ← Ioc_union_Ioc_eq_Ioc hs.le hsF,
      lintegral_union measurableSet_Ioc (Set.disjoint_left.2
        fun K (h1 : K ∈ Ioc 0 s) (h2 : K ∈ Ioc s F) ↦ absurd h2.1 (not_lt.2 h1.2)),
      hzero measurableSet_Ioc (f := fun K ↦ max (K - s) 0) fun K hK ↦
        max_eq_right (by linarith [hK.2]), zero_add, ← hval]
    rw [← lintegral_Ioc_ofReal_eq (g := fun K ↦ (K - s) / K ^ 2) hsF
      (((continuous_id.sub continuous_const).continuousOn).div (continuous_pow 2).continuousOn
        fun K (hK : K ∈ Icc s F) ↦ pow_ne_zero 2 (hs.trans_le hK.1).ne')
      (fun K hK ↦ div_nonneg (by linarith [hK.1]) (sq_nonneg _))
      fun K hK ↦ hder K (hs.trans_le hK.1).ne']
    exact setLIntegral_congr_fun measurableSet_Ioc fun K hK ↦ by
      rw [max_eq_left (by linarith [hK.1])]
  · rw [hzero measurableSet_Ioc (f := fun K ↦ max (K - s) 0) fun K hK ↦
      max_eq_right (by linarith [hK.2]), zero_add, ← Ioc_union_Ioi_eq_Ioi hFs.le,
      lintegral_union measurableSet_Ioi (Set.disjoint_left.2
        fun K (h1 : K ∈ Ioc F s) (h2 : K ∈ Ioi s) ↦ absurd h1.2 (not_le.2 (mem_Ioi.1 h2))),
      hzero measurableSet_Ioi (f := fun K ↦ max (s - K) 0) fun K hK ↦
        max_eq_right (by linarith [mem_Ioi.1 hK]), add_zero, ← hval,
      show Real.log F + s / F - (Real.log s + s / s)
        = -(Real.log s + s / s) - -(Real.log F + s / F) by ring]
    rw [← lintegral_Ioc_ofReal_eq (A := fun K ↦ -(Real.log K + s / K))
      (g := fun K ↦ (s - K) / K ^ 2) hFs.le
      (((continuous_const.sub continuous_id).continuousOn).div (continuous_pow 2).continuousOn
        fun K (hK : K ∈ Icc F s) ↦ pow_ne_zero 2 (hF.trans_le hK.1).ne')
      (fun K hK ↦ div_nonneg (by linarith [hK.2]) (sq_nonneg _))
      fun K hK ↦ (hder K (hF.trans_le hK.1).ne').neg.congr_deriv (by ring)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun K hK ↦ by
      rw [max_eq_left (by linarith [hK.2])]

namespace Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- The forward of a positive asset is positive. -/
theorem IsPricingMeasure.integral_asset_pos (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t x, M.numeraire t x = 1) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) :
    0 < ∫ x, M.asset () T x ∂Q := by
  have := hQ.isProb
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x h ↦ h.le)
    (hQ.integrable_asset hN)).2 ?_
  rw [measure_congr (ae_eq_univ.2 (ae_iff.1 (hpos.mono fun x h ↦ h.ne')) :
    Function.support (M.asset () T) =ᵐ[Q] univ)]
  simp

/-- **The model-free strip, in `[0, ∞]`.** In a market with unit numéraire, let `Q` be a pricing
measure up to `T` under which the asset `S_T` is positive almost surely, with forward
`F = 𝔼_Q[S_T]`. Then
`𝔼_Q[S_T/F − 1 − log(S_T/F)] = ∫₀^F P(K)/K² dK + ∫_F^∞ C(K)/K² dK`,
with `P(K)`, `C(K)` the market's prices of the European put and call at strike `K` and maturity
`T`. Both sides may be `∞`; they are finite exactly when the log contract has a finite price. -/
theorem IsPricingMeasure.lintegral_logStrip (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t x, M.numeraire t x = 1) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) {F : ℝ}
    (hF : ∫ x, M.asset () T x ∂Q = F) :
    ∫⁻ x, ENNReal.ofReal (M.asset () T x / F - 1 - Real.log (M.asset () T x / F)) ∂Q =
      (∫⁻ K in Ioc 0 F, ENNReal.ofReal (M.price Q (europeanPut K T) / K ^ 2)) +
        ∫⁻ K in Ioi F, ENNReal.ofReal (M.price Q (europeanCall K T) / K ^ 2) := by
  have := hQ.isProb
  have hY : Integrable (M.asset () T) Q := hQ.integrable_asset hN
  have hFpos : 0 < F := hF ▸ hQ.integral_asset_pos hN hpos
  have hP (K : ℝ) : ∫⁻ x, ENNReal.ofReal (max (K - M.asset () T x) 0 / K ^ 2) ∂Q =
      ENNReal.ofReal (M.price Q (europeanPut K T) / K ^ 2) := by
    have hint : Integrable (fun x ↦ max (K - M.asset () T x) 0 / K ^ 2) Q :=
      (((integrable_const K).sub hY).pos_part).div_const _
    rw [price_europeanPut_of_numeraire_eq_one hN, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun x ↦ div_nonneg (le_max_right _ _) (sq_nonneg _))]
  have hC (K : ℝ) : ∫⁻ x, ENNReal.ofReal (max (M.asset () T x - K) 0 / K ^ 2) ∂Q =
      ENNReal.ofReal (M.price Q (europeanCall K T) / K ^ 2) := by
    have hint : Integrable (fun x ↦ max (M.asset () T x - K) 0 / K ^ 2) Q :=
      ((hY.sub (integrable_const K)).pos_part).div_const _
    rw [price_europeanCall_of_numeraire_eq_one hN, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun x ↦ div_nonneg (le_max_right _ _) (sq_nonneg _))]
  have key (ν : Measure ℝ) [SFinite ν] (G : ℝ → ℝ → ℝ≥0∞)
      (hG : Measurable (Function.uncurry G)) :
      AEMeasurable (fun x ↦ ∫⁻ K, G (M.asset () T x) K ∂ν) Q ∧
        ∫⁻ x, ∫⁻ K, G (M.asset () T x) K ∂ν ∂Q = ∫⁻ K, ∫⁻ x, G (M.asset () T x) K ∂Q ∂ν := by
    have hcomp : AEMeasurable (fun p : Ω × ℝ ↦ G (M.asset () T p.1) p.2) (Q.prod ν) :=
      hG.comp_aemeasurable
        (hY.aestronglyMeasurable.comp_fst.aemeasurable.prodMk measurable_snd.aemeasurable)
    exact ⟨hcomp.lintegral_prod_right', lintegral_lintegral_swap hcomp⟩
  have kP := key (volume.restrict (Ioc 0 F)) (fun y K ↦ ENNReal.ofReal (max (K - y) 0 / K ^ 2))
    (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      max (p.2 - p.1) 0 / p.2 ^ 2))
  have kC := key (volume.restrict (Ioi F)) (fun y K ↦ ENNReal.ofReal (max (y - K) 0 / K ^ 2))
    (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      max (p.1 - p.2) 0 / p.2 ^ 2))
  rw [lintegral_congr_ae (hpos.mono fun x hx ↦ (lintegral_strip_pathwise hx hFpos).symm),
    lintegral_add_left' kP.1, kP.2, kC.2]
  simp only [hP, hC]

/-- **Model-free implied variance.** Under the hypotheses of `lintegral_logStrip`, if the strip of
out-of-the-money option prices weighted by `1/K²` is integrable, then `log S_T` is `Q`-integrable
and
`𝔼_Q[log(F/S_T)] = ∫₀^F P(K)/K² dK + ∫_F^∞ C(K)/K² dK`.
The fair variance of a variance swap, `(2/T)·𝔼_Q[log(F/S_T)]` when the asset has forward
`𝔼_Q[S_T] = F`, is `(2/T)` times the strip, whatever the model for the asset. -/
theorem IsPricingMeasure.integral_log_eq_strip (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t x, M.numeraire t x = 1) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) {F : ℝ}
    (hF : ∫ x, M.asset () T x ∂Q = F)
    (hP : IntegrableOn (fun K ↦ M.price Q (europeanPut K T) / K ^ 2) (Ioc 0 F))
    (hC : IntegrableOn (fun K ↦ M.price Q (europeanCall K T) / K ^ 2) (Ioi F)) :
    Integrable (fun x ↦ Real.log (M.asset () T x)) Q ∧
      ∫ x, Real.log (F / M.asset () T x) ∂Q =
        (∫ K in Ioc 0 F, M.price Q (europeanPut K T) / K ^ 2) +
          ∫ K in Ioi F, M.price Q (europeanCall K T) / K ^ 2 := by
  have := hQ.isProb
  have hY : Integrable (M.asset () T) Q := hQ.integrable_asset hN
  have hFpos : 0 < F := hF ▸ hQ.integral_asset_pos hN hpos
  have hPnn (K : ℝ) : 0 ≤ M.price Q (europeanPut K T) / K ^ 2 :=
    div_nonneg (by
      rw [price_europeanPut_of_numeraire_eq_one hN]
      exact integral_nonneg fun x ↦ le_max_right _ _) (sq_nonneg _)
  have hCnn (K : ℝ) : 0 ≤ M.price Q (europeanCall K T) / K ^ 2 :=
    div_nonneg (by
      rw [price_europeanCall_of_numeraire_eq_one hN]
      exact integral_nonneg fun x ↦ le_max_right _ _) (sq_nonneg _)
  set g : Ω → ℝ := fun x ↦ M.asset () T x / F - 1 - Real.log (M.asset () T x / F) with hg
  have hgnn : 0 ≤ᵐ[Q] g := hpos.mono fun x hx ↦ by
    have := Real.log_le_sub_one_of_pos (div_pos hx hFpos)
    simp only [hg, Pi.zero_apply]
    linarith
  have hlin : Integrable (fun x ↦ M.asset () T x / F - 1) Q :=
    (hY.div_const F).sub (integrable_const 1)
  have hlin0 : ∫ x, (M.asset () T x / F - 1) ∂Q = 0 := by
    rw [integral_sub (hY.div_const F) (integrable_const 1), integral_div, hF,
      div_self hFpos.ne']
    simp
  have hmeas : AEStronglyMeasurable g Q :=
    hlin.aestronglyMeasurable.sub
      (Real.measurable_log.comp_aemeasurable (hY.aemeasurable.div_const F)).aestronglyMeasurable
  have hI : ENNReal.ofReal ((∫ K in Ioc 0 F, M.price Q (europeanPut K T) / K ^ 2) +
      ∫ K in Ioi F, M.price Q (europeanCall K T) / K ^ 2) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂Q := by
    rw [hQ.lintegral_logStrip hN hpos hF,
      ← ofReal_integral_eq_lintegral_ofReal hP (.of_forall hPnn),
      ← ofReal_integral_eq_lintegral_ofReal hC (.of_forall hCnn),
      ENNReal.ofReal_add (integral_nonneg hPnn) (integral_nonneg hCnn)]
  have hgint : Integrable g Q :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hgnn).1
      (by rw [← hI]; exact ENNReal.ofReal_ne_top)
  have hlog : Integrable (fun x ↦ Real.log (M.asset () T x / F)) Q :=
    (hlin.sub hgint).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply, hg]; ring)
  refine ⟨(hlog.add (integrable_const (Real.log F))).congr (hpos.mono fun x hx ↦ ?_), ?_⟩
  · simp only [Pi.add_apply, Real.log_div hx.ne' hFpos.ne']
    ring
  · have hint : ∫ x, g x ∂Q = (∫ K in Ioc 0 F, M.price Q (europeanPut K T) / K ^ 2) +
        ∫ K in Ioi F, M.price Q (europeanCall K T) / K ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae hgnn hmeas, ← hI, ENNReal.toReal_ofReal
        (add_nonneg (integral_nonneg hPnn) (integral_nonneg hCnn))]
    have : (fun x ↦ Real.log (F / M.asset () T x)) =
        fun x ↦ g x - (M.asset () T x / F - 1) := funext fun x ↦ by
      simp only [hg]
      rw [← inv_div, Real.log_inv]
      ring
    rw [this, integral_sub hgint hlin, hint, hlin0, sub_zero]

end Market

end MathFin
