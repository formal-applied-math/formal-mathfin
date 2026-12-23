/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.LargeStrikeBounds
public import MathFinLib.Probability.Analysis.LogDominated

/-!
# Implied volatility at large strikes when the call price decays faster than every power

Let `C` be a call price as a function of the strike `K`, with implied volatility `I`, and let `w`
be a scale with `w K / log K → ∞`. If the call price decays like `exp (−ℓ · w K)` for a rate
`ℓ ∈ [0, ∞]`, in the sense that it is `O(exp (−p · w K))` for every `0 < p < ℓ` and frequently at
least a positive multiple of `exp (−p · w K)` for every `p > ℓ`, then

`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T ℓ)`,

an identity in `ℝ≥0∞` (`limsup_impliedVol_eq_piterbargValue`), which for `0 < ℓ < ∞` is an
identity between real numbers (`limsup_impliedVol_eq`).

This is the regime of asset prices with all moments finite, in which Lee's moment formula only
gives `I(K)² T / log K → 0`. The statement is the Black–Scholes half of Gulisashvili's
Theorem 4.2, with the decay rate `ℓ` of the call price (his `l_w`) as the hypothesis; no
regularity of `w` is used beyond `w K / log K → ∞`.

The proof compares `C` with the Black–Scholes price along the curve `σ = c · log K / √(w K)`.
On that curve `d₁` and `d₂` are both `−√(w K) / (c√T)` to leading order, so by the two bounds of
`LargeStrikeBounds.lean` the Black–Scholes price is eventually above `exp (−p · w K)` when
`p > 1 / (2c²T)` and below it when `p < 1 / (2c²T)`. Strict monotonicity in the volatility turns
each comparison of prices into a comparison of `I K` with the curve.

## Main definitions

* `piterbargValue`: the value `1 / √(2 T p)` of the `limsup` at a rate `p ∈ [0, ∞]`, in `ℝ≥0∞`.

## Main results

* `tendsto_bsd1_curve_div_sqrt`, `tendsto_bsd2_curve_div_sqrt`: along
  `σ = c · log K / √(w K)`, both `d₁ / √(w K)` and `d₂ / √(w K)` tend to `−1 / (c√T)`.
* `eventually_exp_le_bsCallFormula_curve`, `eventually_bsCallFormula_curve_le_exp`: the
Black–Scholes price along
  `σ = c · log K / √(w K)` is eventually above `exp (−p · w K)` for `p > 1 / (2c²T)` and below it
  for `p < 1 / (2c²T)`.
* `eventually_impliedVol_le`: if `C K ≤ A · exp (−ℓ · w K)` eventually and `1 / (2c²T) < ℓ`, then
  `I K · √(w K) / log K ≤ c` eventually.
* `frequently_le_impliedVol`: if `a · exp (−ℓ · w K) ≤ C K` frequently and `ℓ < 1 / (2c²T)`, then
  `c ≤ I K · √(w K) / log K` frequently.
* `limsup_impliedVol_le_piterbargValue`, `piterbargValue_le_limsup_impliedVol`,
  `limsup_impliedVol_eq_piterbargValue`: the two halves of the `limsup` in `ℝ≥0∞` and the
  identity, for a rate `ℓ ∈ [0, ∞]`.
* `limsup_impliedVol_eq`: the `limsup` as a real number, for `0 < ℓ < ∞`.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Theorem 4.2
* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

implied volatility asymptotics, large strike, extreme strikes, moment formula, all moments finite,
smile wing, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

variable {S T r c : ℝ} {w : ℝ → ℝ}

/-- Along the curve `σ = c · log K / √(w K)` the total volatility is `o(√(w K))`. -/
lemma tendsto_totalVol_curve_div_sqrt (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (c T : ℝ) : Tendsto (fun K ↦ c * Real.log K / √(w K) * √T / √(w K)) atTop (𝓝 0) := by
  have h := (tendsto_log_div_of_tendsto_div_log hw).const_mul (c * √T)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0] with K hK
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
  field_simp
  rw [Real.sq_sqrt hK.le]

/-- **`d₁` along the curve.** At the volatility `c · log K / √(w K)`, `d₁` is
`−√(w K) / (c√T)` to leading order: the log-moneyness over the total volatility is
`√(w K) / (c√T)` to leading order, and the total volatility is `o(√(w K))`. -/
theorem tendsto_bsd1_curve_div_sqrt (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) :
    Tendsto (fun K ↦ bsd1 S K r (c * Real.log K / √(w K)) T / √(w K)) atTop
      (𝓝 (-(1 / (c * √T)))) := by
  have hT' : 0 < √T := Real.sqrt_pos.2 hT
  have hW := tendsto_atTop_of_tendsto_div_log hw
  -- the log-moneyness over the total volatility, over `√w`, tends to `1 / (c√T)`
  have hx : Tendsto (fun K ↦ (Real.log (K / S) - r * T) / (c * Real.log K / √(w K) * √T) /
      √(w K)) atTop (𝓝 (1 / (c * √T))) := by
    have h1 : Tendsto (fun K : ℝ ↦ (Real.log S + r * T) / Real.log K) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.const_div_atTop _
    have h2 : Tendsto (fun K : ℝ ↦ 1 / (c * √T) * (1 - (Real.log S + r * T) / Real.log K)) atTop
        (𝓝 (1 / (c * √T))) := by
      simpa using (h1.const_sub 1).const_mul (1 / (c * √T))
    refine h2.congr' ?_
    filter_upwards [hW.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with K hK hL hK0
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
    rw [Real.log_div hK0.ne' hS.ne']
    field_simp
    ring
  have h := (hx.sub ((tendsto_totalVol_curve_div_sqrt hw c T).div_const 2)).neg
  rw [zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hW.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with K hK hL hK0
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
  rw [bsd1_eq_neg_sub S K r (by positivity) hT]
  ring

/-- **`d₂` along the curve**: it differs from `d₁` by the total volatility, which is
`o(√(w K))`. -/
theorem tendsto_bsd2_curve_div_sqrt (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) :
    Tendsto (fun K ↦ bsd2 S K r (c * Real.log K / √(w K)) T / √(w K)) atTop
      (𝓝 (-(1 / (c * √T)))) := by
  have h := (tendsto_bsd1_curve_div_sqrt (r := r) hw hc hT hS).sub
    (tendsto_totalVol_curve_div_sqrt hw c T)
  rw [sub_zero] at h
  exact h.congr fun K ↦ by rw [bsd2]; ring

/-- **The Black–Scholes price along the curve, from above.** For `p < 1 / (2c²T)`, the
Black–Scholes price at the volatility `c · log K / √(w K)` is eventually at most
`exp (−p · w K)`. -/
theorem eventually_bsCallFormula_curve_le_exp (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {p : ℝ} (hp : p < 1 / (2 * c ^ 2 * T)) :
    ∀ᶠ K in atTop, bsCallFormula K r (c * Real.log K / √(w K)) S T ≤ Real.exp (-p * w K) := by
  have hT' : 0 < √T := Real.sqrt_pos.2 hT
  set a := 1 / (c * √T) with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 / 2 = 1 / (2 * c ^ 2 * T) := by
    rw [ha, div_pow, mul_pow, Real.sq_sqrt hT.le]
    field_simp
  -- an intermediate rate `max p 0 < m < a² / 2`, and `b = √(2m) < a`
  obtain ⟨m, hm, hm2⟩ := exists_between (max_lt hp (by positivity))
  have hm0 : 0 < m := (le_max_right p 0).trans_lt hm
  have hm1 : p < m := (le_max_left p 0).trans_lt hm
  set b := √(2 * m)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hba : -a < -b :=
    neg_lt_neg (lt_of_pow_lt_pow_left₀ 2 ha0.le (by rw [hb2]; linarith [ha2 ▸ hm2]))
  have hW := tendsto_atTop_of_tendsto_div_log hw
  filter_upwards [(tendsto_bsd1_curve_div_sqrt (r := r) hw hc hT hS).eventually
      (gt_mem_nhds hba), hW.eventually_gt_atTop 0,
    eventually_le_exp_mul_of_tendsto_atTop hW S (sub_pos.2 hm1), eventually_gt_atTop 0]
    with K hdK hWK hSle hK0
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hsq : √(w K) ^ 2 = w K := Real.sq_sqrt hWK.le
  set d := bsd1 S K r (c * Real.log K / √(w K)) T
  -- `d₁ ≤ −b √w ≤ 0`, so `m w ≤ d₁² / 2`
  have hdb : d ≤ -(b * √(w K)) := by
    have := (div_lt_iff₀ hs).1 hdK
    linarith
  have hd0 : d ≤ 0 := hdb.trans (neg_nonpos.2 (by positivity))
  have hd2 : m * w K ≤ d ^ 2 / 2 := by
    have : (b * √(w K)) ^ 2 ≤ d ^ 2 := by
      rw [← neg_sq d]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, hsq, hb2] at this
    linarith
  calc bsCallFormula K r (c * Real.log K / √(w K)) S T ≤ S * Real.exp (-d ^ 2 / 2) :=
        bsCallFormula_le_mul_exp_neg_bsd1_sq hS.le hK0.le hd0
    _ ≤ Real.exp ((m - p) * w K) * Real.exp (-(m * w K)) :=
        mul_le_mul hSle (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-p * w K) := by rw [← Real.exp_add]; ring_nf

/-- **The Black–Scholes price along the curve, from below.** For `p > 1 / (2c²T)`, the
Black–Scholes price at the volatility `c · log K / √(w K)` is eventually at least
`exp (−p · w K)`. -/
theorem eventually_exp_le_bsCallFormula_curve (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {p : ℝ} (hp : 1 / (2 * c ^ 2 * T) < p) :
    ∀ᶠ K in atTop, Real.exp (-p * w K) ≤ bsCallFormula K r (c * Real.log K / √(w K)) S T := by
  have hT' : 0 < √T := Real.sqrt_pos.2 hT
  set a := 1 / (c * √T) with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 / 2 = 1 / (2 * c ^ 2 * T) := by
    rw [ha, div_pow, mul_pow, Real.sq_sqrt hT.le]
    field_simp
  have hp0 : 0 < p := lt_trans (by positivity) hp
  -- `a < b₁ < b₂ < √(2p)`: `b₁` fixes `η`, `b₂` is the rate actually used
  have hat : a < √(2 * p) := Real.lt_sqrt_of_sq_lt (by linarith [ha2 ▸ hp])
  obtain ⟨b₂, hb2a, hb2t⟩ := exists_between hat
  obtain ⟨b₁, hb1a, hb12⟩ := exists_between hb2a
  have hb10 : 0 < b₁ := ha0.trans hb1a
  have hb20 : 0 < b₂ := hb10.trans hb12
  have hb2sq : b₂ ^ 2 / 2 < p := by
    have : b₂ ^ 2 < √(2 * p) ^ 2 := pow_lt_pow_left₀ hb2t hb20.le two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  set δ := p - b₂ ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := sub_pos.2 hb2sq
  set η := 1 - a / b₁ with hη
  have hη0 : 0 < η := sub_pos.2 ((div_lt_one hb10).2 hb1a)
  have hη1 : η < 1 := by rw [hη]; linarith [div_pos ha0 hb10]
  have h1η : 1 - η = a / b₁ := by rw [hη]; ring
  -- `(k / ((1 − η) v) + v / 2) / √w → b₁`, through `k / v = −(d₁ + d₂) / 2` and `v = d₁ − d₂`
  have hD : Tendsto (fun K ↦ ((Real.log (K / S) - r * T) /
      ((1 - η) * (c * Real.log K / √(w K) * √T)) + c * Real.log K / √(w K) * √T / 2) / √(w K))
      atTop (𝓝 b₁) := by
    have h1 := tendsto_bsd1_curve_div_sqrt (r := r) hw hc hT hS
    have h2 := tendsto_bsd2_curve_div_sqrt (r := r) hw hc hT hS
    have h := ((((h1.add h2).div_const 2).neg).div_const (1 - η)).add ((h1.sub h2).div_const 2)
    rw [show -((-a + -a) / 2) / (1 - η) + (-a - -a) / 2 = b₁ by rw [h1η]; field_simp; ring] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with K hK hL hK0
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
    have h1η0 : (1 - η) ≠ 0 := by rw [h1η]; positivity
    rw [bsd2, bsd1_eq_neg_sub S K r (by positivity) hT]
    field_simp
    ring
  have hW := tendsto_atTop_of_tendsto_div_log hw
  set A := S * η * (c * √T) * (√(2 * π))⁻¹ * δ with hA
  have hA0 : 0 < A := by positivity
  filter_upwards [hD.eventually (gt_mem_nhds hb12), hW.eventually_gt_atTop 0,
    hW.eventually_ge_atTop ((1 / A) ^ 2), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log S + r * T), eventually_gt_atTop 0]
    with K hDK hWK hWK1 hL hL2 hK0
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hsq : √(w K) ^ 2 = w K := Real.sq_sqrt hWK.le
  set σ := c * Real.log K / √(w K) with hσ
  have hσ0 : 0 < σ := by positivity
  have hk : 0 ≤ Real.log (K / S) - r * T := by
    rw [Real.log_div hK0.ne' hS.ne']
    linarith
  set D := (Real.log (K / S) - r * T) / ((1 - η) * (σ * √T)) + σ * √T / 2
  have hD0 : 0 ≤ D := by
    have : 0 < (1 - η) * (σ * √T) := by rw [h1η]; positivity
    positivity
  have hDle : D ≤ b₂ * √(w K) := ((div_lt_iff₀ hs).1 hDK).le
  have hpdf : gaussianPDFReal 0 1 (b₂ * √(w K)) ≤ gaussianPDFReal 0 1 D :=
    gaussianPDFReal_zero_one_le_of_abs_le
      (by rwa [abs_of_nonneg hD0, abs_of_nonneg (by positivity)])
  have hpdf_eq : gaussianPDFReal 0 1 (b₂ * √(w K))
      = (√(2 * π))⁻¹ * Real.exp (-(b₂ ^ 2 / 2 * w K)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_pow, hsq]
    ring_nf
  -- the prefactor beats the loss `exp (−δ w)`: `1 ≤ S η v (√(2π))⁻¹ exp (δ w)`
  have hone : 1 ≤ S * (η * (σ * √T)) * (√(2 * π))⁻¹ * Real.exp (δ * w K) := by
    have h1 : 1 ≤ A * √(w K) := by
      have h : (1 / A) ^ 2 ≤ √(w K) ^ 2 := by rw [hsq]; exact hWK1
      have := (div_le_iff₀' hA0).1
        ((pow_le_pow_iff_left₀ (by positivity) hs.le two_ne_zero).1 h)
      linarith
    have h2 : δ * w K ≤ Real.exp (δ * w K) := by linarith [Real.add_one_le_exp (δ * w K)]
    have h3 : c * √T / √(w K) ≤ σ * √T := by
      rw [hσ, show c * √T / √(w K) = c * 1 / √(w K) * √T by ring]
      gcongr
    calc 1 ≤ A * √(w K) := h1
      _ = S * η * (c * √T / √(w K)) * (√(2 * π))⁻¹ * (δ * w K) := by
          rw [hA]
          field_simp
          rw [hsq]
      _ ≤ S * η * (σ * √T) * (√(2 * π))⁻¹ * Real.exp (δ * w K) := by
          have hdw : 0 ≤ δ * w K := by positivity
          gcongr
      _ = _ := by ring
  calc Real.exp (-p * w K)
      = Real.exp (-(b₂ ^ 2 / 2 * w K)) * Real.exp (-(δ * w K)) := by
        rw [← Real.exp_add, hδ]
        ring_nf
    _ ≤ Real.exp (-(b₂ ^ 2 / 2 * w K)) * Real.exp (-(δ * w K)) *
          (S * (η * (σ * √T)) * (√(2 * π))⁻¹ * Real.exp (δ * w K)) :=
        le_mul_of_one_le_right (by positivity) hone
    _ = S * (η * (σ * √T)) * ((√(2 * π))⁻¹ * Real.exp (-(b₂ ^ 2 / 2 * w K))) *
          (Real.exp (-(δ * w K)) * Real.exp (δ * w K)) := by ring
    _ = S * (η * (σ * √T)) * gaussianPDFReal 0 1 (b₂ * √(w K)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, hpdf_eq]
    _ ≤ S * (η * (σ * √T)) * gaussianPDFReal 0 1 D := by gcongr
    _ ≤ bsCallFormula K r σ S T := mul_gaussianPDFReal_le_bsCallFormula hS hK0 hσ0 hT hk hη0 hη1

/-- **A call price `O(exp (−ℓ · w))` caps the implied volatility.** If `C K ≤ A · exp (−ℓ · w K)`
eventually and `1 / (2c²T) < ℓ`, then `I K · √(w K) / log K ≤ c` eventually: on the curve
`σ = c · log K / √(w K)` the Black–Scholes price is eventually above the call price. -/
theorem eventually_impliedVol_le (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {C I : ℝ → ℝ} {A ℓ : ℝ}
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hC : ∀ᶠ K in atTop, C K ≤ A * Real.exp (-ℓ * w K)) (hcℓ : 1 / (2 * c ^ 2 * T) < ℓ) :
    ∀ᶠ K in atTop, I K * √(w K) / Real.log K ≤ c := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hcℓ
  have hW := tendsto_atTop_of_tendsto_div_log hw
  filter_upwards [eventually_exp_le_bsCallFormula_curve (r := r) hw hc hT hS hm1, hI, hC,
    hW.eventually_gt_atTop 0, eventually_le_exp_mul_of_tendsto_atTop hW A (sub_pos.2 hm2),
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with K hlow hIK hCK hWK hAK hL hK0
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hσ0 : 0 < c * Real.log K / √(w K) := by positivity
  rw [div_le_iff₀ hL, ← le_div_iff₀ hs]
  refine ((strictMonoOn_bsCallFormula_sigma (r := r) hK0 hT hS).le_iff_le (mem_Ioi.2 hIK.1)
    (mem_Ioi.2 hσ0)).1 ?_
  calc bsCallFormula K r (I K) S T = C K := hIK.2
    _ ≤ A * Real.exp (-ℓ * w K) := hCK
    _ ≤ Real.exp ((ℓ - m) * w K) * Real.exp (-ℓ * w K) :=
        mul_le_mul_of_nonneg_right hAK (Real.exp_pos _).le
    _ = Real.exp (-m * w K) := by rw [← Real.exp_add]; ring_nf
    _ ≤ bsCallFormula K r (c * Real.log K / √(w K)) S T := hlow

/-- **A call price frequently above `a · exp (−ℓ · w)` keeps the implied volatility up.** If
`a · exp (−ℓ · w K) ≤ C K` frequently, with `a > 0`, and `ℓ < 1 / (2c²T)`, then
`c ≤ I K · √(w K) / log K` frequently: on the curve `σ = c · log K / √(w K)` the Black–Scholes
price is eventually below `a · exp (−ℓ · w K)`. -/
theorem frequently_le_impliedVol (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {C I : ℝ → ℝ} {a ℓ : ℝ} (ha : 0 < a)
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hC : ∃ᶠ K in atTop, a * Real.exp (-ℓ * w K) ≤ C K) (hcℓ : ℓ < 1 / (2 * c ^ 2 * T)) :
    ∃ᶠ K in atTop, c ≤ I K * √(w K) / Real.log K := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hcℓ
  have hW := tendsto_atTop_of_tendsto_div_log hw
  have hev : ∀ᶠ K in atTop, bsCallFormula K r (c * Real.log K / √(w K)) S T ≤ Real.exp (-m * w K) ∧
      (0 < I K ∧ bsCallFormula K r (I K) S T = C K) ∧ 0 < w K ∧ a⁻¹ ≤ Real.exp ((m - ℓ) * w K) ∧
      0 < Real.log K ∧ 0 < K := by
    filter_upwards [eventually_bsCallFormula_curve_le_exp (r := r) hw hc hT hS hm2, hI,
      hW.eventually_gt_atTop 0, eventually_le_exp_mul_of_tendsto_atTop hW a⁻¹ (sub_pos.2 hm1),
      Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with K h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  refine (hC.and_eventually hev).mono ?_
  rintro K ⟨hCK, hup, hIK, hWK, haK, hL, hK0⟩
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hσ0 : 0 < c * Real.log K / √(w K) := by positivity
  rw [le_div_iff₀ hL, ← div_le_iff₀ hs]
  refine ((strictMonoOn_bsCallFormula_sigma (r := r) hK0 hT hS).le_iff_le (mem_Ioi.2 hσ0)
    (mem_Ioi.2 hIK.1)).1 ?_
  calc bsCallFormula K r (c * Real.log K / √(w K)) S T ≤ Real.exp (-m * w K) := hup
    _ = a * (a⁻¹ * Real.exp (-m * w K)) := (mul_inv_cancel_left₀ ha.ne' _).symm
    _ ≤ a * (Real.exp ((m - ℓ) * w K) * Real.exp (-m * w K)) := by gcongr
    _ = a * Real.exp (-ℓ * w K) := by rw [← Real.exp_add]; ring_nf
    _ ≤ C K := hCK
    _ = bsCallFormula K r (I K) S T := hIK.2.symm

/-! ### The value of the `limsup` -/

/-- **The value `1 / √(2 T p)`** of the large-strike `limsup` at a rate `p ∈ [0, ∞]`, as an
element of `ℝ≥0∞`: it is `∞` at `p = 0` and, for `T > 0`, `0` at `p = ∞`. Gulisashvili's formula
reads it at the tail index of the law of the asset and Piterbarg's formula at the
exponential-moment index (`PiterbargFormula.lean`). -/
noncomputable def piterbargValue (T : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ((ENNReal.ofReal (2 * T) * p) ^ (1 / 2 : ℝ))⁻¹

theorem piterbargValue_coe {p : ℝ≥0} (hT : 0 < T) (hp : 0 < p) :
    piterbargValue T p = ENNReal.ofReal (1 / √(2 * T * p)) := by
  have hp' : (0 : ℝ) < p := NNReal.coe_pos.2 hp
  rw [piterbargValue, ← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity)]

@[simp] theorem piterbargValue_zero (T : ℝ) : piterbargValue T 0 = ∞ := by
  simp [piterbargValue]

theorem piterbargValue_top (hT : 0 < T) : piterbargValue T ∞ = 0 := by
  rw [piterbargValue, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne',
    ENNReal.top_rpow_of_pos (by norm_num), ENNReal.inv_top]

/-- The value is strictly decreasing in the rate: a faster decay of the call price means a
smaller implied volatility. -/
theorem strictAnti_piterbargValue (hT : 0 < T) : StrictAnti (piterbargValue T) :=
  fun _ _ hxy ↦ ENNReal.inv_lt_inv.2 (ENNReal.rpow_lt_rpow
    (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      hxy) (by norm_num))

theorem continuous_piterbargValue (T : ℝ) : Continuous (piterbargValue T) :=
  continuous_inv.comp
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top))

/-- A bound by the values at every finite positive rate below `a` is a bound by the value
at `a`. -/
theorem le_piterbargValue_of_forall_lt {L a : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, 0 < p → (p : ℝ≥0∞) < a → L ≤ piterbargValue T p) :
    L ≤ piterbargValue T a := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [piterbargValue_zero]
    exact le_top
  · have : NeZero a := ⟨h0⟩
    refine ge_of_tendsto (x := 𝓝[<] a)
      (((continuous_piterbargValue T).tendsto _).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [piterbargValue_zero]
      exact le_top
    · lift x to ℝ≥0 using (hx.trans_le le_top).ne
      exact h x (pos_iff_ne_zero.2 (by simpa using hx0)) hx

/-- The values at every finite rate above `a` bound the value at `a`. -/
theorem piterbargValue_le_of_forall_gt (hT : 0 < T) {L a : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, a < p → piterbargValue T p ≤ L) : piterbargValue T a ≤ L := by
  rcases eq_or_ne a ∞ with rfl | h0
  · rw [piterbargValue_top hT]
    exact zero_le
  · have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 h0⟩
    refine le_of_tendsto (x := 𝓝[>] a)
      (((continuous_piterbargValue T).tendsto _).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases eq_or_ne x ∞ with rfl | hx0
    · rw [piterbargValue_top hT]
      exact zero_le
    · lift x to ℝ≥0 using hx0
      exact h x hx

/-! ### The `limsup` -/

/-- **The upper half of the `limsup`.** Let `w K / log K → ∞` and let `I` be the implied
volatility of `C` at all large strikes. If `C` is `O(exp (−p · w))` for every finite positive
`p < ℓ`, then `limsup I K · √(w K) / log K ≤ 1 / √(2 T ℓ)`, in `ℝ≥0∞`. -/
theorem limsup_impliedVol_le_piterbargValue
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T) (hS : 0 < S)
    {C I : ℝ → ℝ} {ℓ : ℝ≥0∞} (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hle : ∀ p : ℝ≥0, 0 < p → (p : ℝ≥0∞) < ℓ →
      ∃ A, ∀ᶠ K in atTop, C K ≤ A * Real.exp (-p * w K)) :
    limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop ≤ piterbargValue T ℓ := by
  refine le_piterbargValue_of_forall_lt fun p hp0 hp ↦ ?_
  have hp0' : (0 : ℝ) < p := NNReal.coe_pos.2 hp0
  -- a rate `q` between `p` and `ℓ`, at which the call price is `O(exp (−q w))`
  obtain ⟨q, hpq, hqℓ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  obtain ⟨A, hA⟩ := hle q (hp0.trans (by exact_mod_cast hpq)) hqℓ
  have hcq : 1 / (2 * (1 / √(2 * T * p)) ^ 2 * T) < q := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rwa [show 1 / (2 * (1 / (2 * T * p)) * T) = (p : ℝ) by field_simp]
  rw [piterbargValue_coe hT hp0]
  exact limsup_le_of_le (h := (eventually_impliedVol_le (r := r) hw (by positivity) hT hS hI hA
    hcq).mono fun K hK ↦ ENNReal.ofReal_le_ofReal hK)

/-- **The lower half of the `limsup`.** Let `w K / log K → ∞` and let `I` be the implied
volatility of `C` at all large strikes. If `C` is frequently at least a positive multiple of
`exp (−p · w)` for every finite `p > ℓ`, then `1 / √(2 T ℓ) ≤ limsup I K · √(w K) / log K`,
in `ℝ≥0∞`. -/
theorem piterbargValue_le_limsup_impliedVol
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T) (hS : 0 < S)
    {C I : ℝ → ℝ} {ℓ : ℝ≥0∞} (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hge : ∀ p : ℝ≥0, ℓ < p → ∃ a > 0, ∃ᶠ K in atTop, a * Real.exp (-p * w K) ≤ C K) :
    piterbargValue T ℓ ≤ limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop := by
  refine piterbargValue_le_of_forall_gt hT fun p hp ↦ ?_
  have hp0 : 0 < p := by exact_mod_cast (zero_le (a := ℓ)).trans_lt hp
  have hp0' : (0 : ℝ) < p := NNReal.coe_pos.2 hp0
  obtain ⟨a, ha, hfreq⟩ := hge p hp
  rw [piterbargValue_coe hT hp0]
  -- every `c` below `1 / √(2Tp)` is frequently below the normalised implied volatility
  refine ENNReal.le_of_forall_pos_nnreal_lt fun c hc0 hc ↦ ?_
  have hc0' : (0 : ℝ) < c := NNReal.coe_pos.2 hc0
  have hc' : (c : ℝ) < 1 / √(2 * T * p) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hc
  have hcp : (p : ℝ) < 1 / (2 * (c : ℝ) ^ 2 * T) := by
    have h1 : (c : ℝ) ^ 2 < 1 / (2 * T * p) := by
      have := pow_lt_pow_left₀ hc' hc0'.le two_ne_zero
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)]
    calc (p : ℝ) * (2 * (c : ℝ) ^ 2 * T) = (c : ℝ) ^ 2 * (2 * T * p) := by ring
      _ < 1 := (lt_div_iff₀ (by positivity)).1 h1
  rw [← ENNReal.ofReal_coe_nnreal]
  exact le_limsup_of_frequently_le' ((frequently_le_impliedVol (r := r) hw hc0' hT hS ha hI
    hfreq hcp).mono fun K hK ↦ ENNReal.ofReal_le_ofReal hK)

/-- **The large-strike `limsup` of implied volatility when the call price decays like
`exp (−ℓ · w)`**, for a rate `ℓ ∈ [0, ∞]`. Let `w K / log K → ∞` and let `I` be the implied
volatility of `C` at all large strikes. If `C` is `O(exp (−p · w))` for every finite positive
`p < ℓ`, and frequently at least a positive multiple of `exp (−p · w)` for every finite `p > ℓ`,
then `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`, an identity in `ℝ≥0∞` that includes `ℓ = 0`
(the `limsup` is infinite) and `ℓ = ∞` (it is zero). -/
theorem limsup_impliedVol_eq_piterbargValue
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T) (hS : 0 < S)
    {C I : ℝ → ℝ} {ℓ : ℝ≥0∞} (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hle : ∀ p : ℝ≥0, 0 < p → (p : ℝ≥0∞) < ℓ →
      ∃ A, ∀ᶠ K in atTop, C K ≤ A * Real.exp (-p * w K))
    (hge : ∀ p : ℝ≥0, ℓ < p → ∃ a > 0, ∃ᶠ K in atTop, a * Real.exp (-p * w K) ≤ C K) :
    limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop = piterbargValue T ℓ :=
  le_antisymm (limsup_impliedVol_le_piterbargValue hw hT hS hI hle)
    (piterbargValue_le_limsup_impliedVol hw hT hS hI hge)

/-- A real `limsup` read off the one in `ℝ≥0∞`: if `limsup (ENNReal.ofReal ∘ f) = ENNReal.ofReal c`
with `c > 0`, then `limsup f = c`. -/
theorem limsup_eq_of_limsup_ofReal_eq {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (h : limsup (fun a ↦ ENNReal.ofReal (f a)) l = ENNReal.ofReal c) :
    limsup f l = c := by
  have hbdd : IsBoundedUnder (· ≤ ·) l f :=
    ⟨c + 1, (eventually_lt_of_limsup_lt (h ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
      (lt_add_one c))).mono fun a ha ↦ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 ha).le⟩
  have hfreq : ∃ᶠ a in l, c / 2 ≤ f a :=
    (frequently_lt_of_lt_limsup (h := h ▸ (ENNReal.ofReal_lt_ofReal_iff hc).2
      (half_lt_self hc))).mono fun a ha ↦
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 ha).le
  have hmap := ENNReal.ofReal_mono.map_limsup_of_continuousAt f
    ENNReal.continuous_ofReal.continuousAt hbdd (.of_frequently_ge hfreq)
  exact (ENNReal.ofReal_eq_ofReal_iff
    ((half_pos hc).le.trans (le_limsup_of_frequently_le hfreq hbdd)) hc.le).1 (hmap.trans h)

/-- **The large-strike `limsup` as a real number**, for a rate `0 < ℓ < ∞`. Let
`w K / log K → ∞` and let `I` be the implied volatility of `C` at all large strikes. If `C` is
`O(exp (−p · w))` for every `0 < p < ℓ`, and frequently at least a positive multiple of
`exp (−p · w)` for every `p > ℓ`, then `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`. -/
theorem limsup_impliedVol_eq (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < S) {C I : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hle : ∀ p, 0 < p → p < ℓ → ∃ A, ∀ᶠ K in atTop, C K ≤ A * Real.exp (-p * w K))
    (hge : ∀ p > ℓ, ∃ a > 0, ∃ᶠ K in atTop, a * Real.exp (-p * w K) ≤ C K) :
    limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(2 * T * ℓ) := by
  lift ℓ to ℝ≥0 using hℓ.le
  refine limsup_eq_of_limsup_ofReal_eq (by positivity) ?_
  rw [← piterbargValue_coe hT (by exact_mod_cast hℓ)]
  exact limsup_impliedVol_eq_piterbargValue (r := r) hw hT hS hI
    (fun p hp0 hp ↦ hle p (NNReal.coe_pos.2 hp0) (by exact_mod_cast hp))
    (fun p hp ↦ hge p (by exact_mod_cast hp))

end MathFinLib
