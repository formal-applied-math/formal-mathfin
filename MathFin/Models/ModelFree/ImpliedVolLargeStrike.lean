/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Models.BlackScholes.LargeStrikeBounds
public import MathFin.Probability.Analysis.LogDominated

/-!
# Implied volatility at large strikes when the call price decays faster than every power

Let `C` be a call price as a function of the strike `K`, with implied volatility `I`, and let `w`
be a scale with `w K / log K → ∞`. If the call price decays like `exp (−ℓ · w K)`, in the sense
that it is `O(exp (−p · w K))` for every `0 < p < ℓ` and frequently at least a constant times
`exp (−p · w K)` for every `p > ℓ`, then

`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T ℓ)`.

This is the regime of asset prices with all moments finite, in which Lee's moment formula only
gives `I(K)² T / log K → 0`. The statement is the Black–Scholes half of Gulisashvili's
Theorem 4.2, with the decay rate `ℓ` of the call price (his `l_w`, here `0 < ℓ < ∞`) as the
hypothesis; no regularity of `w` is used beyond `w K / log K → ∞`.

The proof compares `C` with the Black–Scholes price along the curve `σ = c · log K / √(w K)`.
On that curve `d₁` and `d₂` are both `−√(w K) / (c√T)` to leading order, so by the two bounds of
`LargeStrikeBounds.lean` the Black–Scholes price is eventually above `exp (−p · w K)` when
`p > 1 / (2c²T)` and below it when `p < 1 / (2c²T)`. Strict monotonicity in the volatility turns
each comparison of prices into a comparison of `I K` with the curve.

## Main results

* `tendsto_bsd_curve_div_sqrt`: along `σ = c · log K / √(w K)`, both `d₁ / √(w K)` and
  `d₂ / √(w K)` tend to `−1 / (c√T)`.
* `eventually_exp_le_bsV_curve`, `eventually_bsV_curve_le_exp`: the Black–Scholes price along
  `σ = c · log K / √(w K)` is eventually above `exp (−p · w K)` for `p > 1 / (2c²T)` and below it
  for `0 < p < 1 / (2c²T)`.
* `eventually_impliedVol_le`: if `C K ≤ A · exp (−ℓ · w K)` eventually and `1 / (2c²T) < ℓ`, then
  `I K ≤ c · log K / √(w K)` eventually.
* `frequently_le_impliedVol`: if `a · exp (−ℓ · w K) ≤ C K` frequently and `ℓ < 1 / (2c²T)`, then
  `c · log K / √(w K) ≤ I K` frequently.
* `limsup_impliedVol_eq`: the `limsup` above.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Theorem 4.2
* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

implied volatility asymptotics, large strike, extreme strikes, moment formula, all moments finite,
smile wing, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open Filter ProbabilityTheory Real Set Topology

variable {S T r c : ℝ} {w : ℝ → ℝ}

/-- **`d₁` and `d₂` along the curve.** At the volatility `c · log K / √(w K)` both `d₁` and `d₂`
are `−√(w K) / (c√T)` to leading order: the log-moneyness over the total volatility is
`√(w K) / (c√T)` to leading order, and the total volatility is `o(√(w K))`. -/
theorem tendsto_bsd_curve_div_sqrt (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) :
    Tendsto (fun K ↦ bsd1 S K r (c * Real.log K / √(w K)) T / √(w K)) atTop
        (𝓝 (-(1 / (c * √T)))) ∧
      Tendsto (fun K ↦ bsd2 S K r (c * Real.log K / √(w K)) T / √(w K)) atTop
        (𝓝 (-(1 / (c * √T)))) := by
  have hT' : 0 < √T := Real.sqrt_pos.2 hT
  have hW := tendsto_atTop_of_tendsto_div_log hw
  -- the total volatility over `√w` vanishes
  have hv : Tendsto (fun K ↦ c * Real.log K / √(w K) * √T / √(w K)) atTop (𝓝 0) := by
    have h := (tendsto_log_div_of_tendsto_div_log hw).const_mul (c * √T)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hW.eventually_gt_atTop 0] with K hK
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
    field_simp
    rw [Real.sq_sqrt hK.le]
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
  have hd1 : Tendsto (fun K ↦ bsd1 S K r (c * Real.log K / √(w K)) T / √(w K)) atTop
      (𝓝 (-(1 / (c * √T)))) := by
    have h := (hx.sub (hv.div_const 2)).neg
    rw [zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hW.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with K hK hL hK0
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
    rw [bsd1_eq_neg_sub hS hK0 r (by positivity) hT]
    ring
  refine ⟨hd1, ?_⟩
  have h := hd1.sub hv
  rw [sub_zero] at h
  exact h.congr fun K ↦ by rw [bsd2]; ring

/-- **The Black–Scholes price along the curve, from above.** For `0 < p < 1 / (2c²T)`, the
Black–Scholes price at the volatility `c · log K / √(w K)` is eventually at most
`exp (−p · w K)`. -/
theorem eventually_bsV_curve_le_exp (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / (2 * c ^ 2 * T)) :
    ∀ᶠ K in atTop, bsV K r (c * Real.log K / √(w K)) S T ≤ Real.exp (-p * w K) := by
  have hT' : 0 < √T := Real.sqrt_pos.2 hT
  set a := 1 / (c * √T) with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 / 2 = 1 / (2 * c ^ 2 * T) := by
    rw [ha, div_pow, mul_pow, Real.sq_sqrt hT.le]
    field_simp
  -- an intermediate rate `p < m < a² / 2`, and `b = √(2m) < a`
  obtain ⟨m, hm1, hm2⟩ := exists_between hp
  have hm0 : 0 < m := hp0.trans hm1
  set b := √(2 * m) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hba : -a < -b :=
    neg_lt_neg (lt_of_pow_lt_pow_left₀ 2 ha0.le (by rw [hb2]; linarith [ha2 ▸ hm2]))
  have hW := tendsto_atTop_of_tendsto_div_log hw
  filter_upwards [(tendsto_bsd_curve_div_sqrt (r := r) hw hc hT hS).1.eventually
      (gt_mem_nhds hba), hW.eventually_gt_atTop 0,
    hW.eventually_ge_atTop (Real.log S / (m - p)), eventually_gt_atTop 0]
    with K hdK hWK hWK2 hK0
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hsq : √(w K) ^ 2 = w K := Real.sq_sqrt hWK.le
  set d := bsd1 S K r (c * Real.log K / √(w K)) T with hd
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
  have hSle : S ≤ Real.exp ((m - p) * w K) := by
    have : Real.log S ≤ (m - p) * w K := by
      have := (div_le_iff₀ (sub_pos.2 hm1)).1 hWK2
      linarith
    calc S = Real.exp (Real.log S) := (Real.exp_log hS).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  calc bsV K r (c * Real.log K / √(w K)) S T ≤ S * Real.exp (-d ^ 2 / 2) :=
        bsV_le_mul_exp_neg_bsd1_sq hS.le hK0.le hd0
    _ ≤ Real.exp ((m - p) * w K) * Real.exp (-(m * w K)) := by
        gcongr
        linarith
    _ = Real.exp (-p * w K) := by rw [← Real.exp_add]; ring_nf

/-- **The Black–Scholes price along the curve, from below.** For `p > 1 / (2c²T)`, the
Black–Scholes price at the volatility `c · log K / √(w K)` is eventually at least
`exp (−p · w K)`. -/
theorem eventually_exp_le_bsV_curve (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {p : ℝ} (hp : 1 / (2 * c ^ 2 * T) < p) :
    ∀ᶠ K in atTop, Real.exp (-p * w K) ≤ bsV K r (c * Real.log K / √(w K)) S T := by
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
    obtain ⟨h1, h2⟩ := tendsto_bsd_curve_div_sqrt (r := r) hw hc hT hS
    have h := ((((h1.add h2).div_const 2).neg).div_const (1 - η)).add ((h1.sub h2).div_const 2)
    rw [show -((-a + -a) / 2) / (1 - η) + (-a - -a) / 2 = b₁ by rw [h1η]; field_simp; ring] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with K hK hL hK0
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hK
    have h1η0 : (1 - η) ≠ 0 := by rw [h1η]; positivity
    rw [bsd2, bsd1_eq_neg_sub hS hK0 r (by positivity) hT]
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
  set D := (Real.log (K / S) - r * T) / ((1 - η) * (σ * √T)) + σ * √T / 2 with hDdef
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
    _ ≤ bsV K r σ S T := mul_gaussianPDFReal_le_bsV hS hK0 hσ0 hT hk hη0 hη1

/-- **A call price `O(exp (−ℓ · w))` caps the implied volatility.** If `C K ≤ A · exp (−ℓ · w K)`
eventually and `1 / (2c²T) < ℓ`, then `I K ≤ c · log K / √(w K)` eventually. -/
theorem eventually_impliedVol_le (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {C I : ℝ → ℝ} {A ℓ : ℝ}
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsV K r (I K) S T = C K)
    (hC : ∀ᶠ K in atTop, C K ≤ A * Real.exp (-ℓ * w K)) (hcℓ : 1 / (2 * c ^ 2 * T) < ℓ) :
    ∀ᶠ K in atTop, I K ≤ c * Real.log K / √(w K) := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hcℓ
  have hW := tendsto_atTop_of_tendsto_div_log hw
  filter_upwards [eventually_exp_le_bsV_curve (r := r) hw hc hT hS hm1, hI, hC,
    hW.eventually_gt_atTop 0, hW.eventually_ge_atTop (Real.log (max A 1) / (ℓ - m)),
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with K hlow hIK hCK hWK hWK1 hL hK0
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hσ0 : 0 < c * Real.log K / √(w K) := by positivity
  by_contra hlt
  have hmono := bsV_strictMonoOn_sigma (r := r) hK0 hT hS (mem_Ioi.2 hσ0) (mem_Ioi.2 hIK.1)
    (not_le.1 hlt)
  simp only [hIK.2] at hmono
  -- `A exp (−ℓ w) ≤ exp (−m w)`
  have hA : A * Real.exp (-ℓ * w K) ≤ Real.exp (-m * w K) := by
    have h1 : Real.log (max A 1) ≤ (ℓ - m) * w K := by
      have := (div_le_iff₀ (sub_pos.2 hm2)).1 hWK1
      linarith
    have h2 : max A 1 ≤ Real.exp ((ℓ - m) * w K) :=
      calc max A 1 = Real.exp (Real.log (max A 1)) :=
            (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right A 1))).symm
        _ ≤ _ := Real.exp_le_exp.2 h1
    calc A * Real.exp (-ℓ * w K) ≤ Real.exp ((ℓ - m) * w K) * Real.exp (-ℓ * w K) := by
          gcongr
          exact (le_max_left A 1).trans h2
      _ = Real.exp (-m * w K) := by rw [← Real.exp_add]; ring_nf
  linarith

/-- **A call price frequently above `a · exp (−ℓ · w)` keeps the implied volatility up.** If
`a · exp (−ℓ · w K) ≤ C K` frequently, with `a > 0`, and `ℓ < 1 / (2c²T)`, then
`c · log K / √(w K) ≤ I K` frequently. -/
theorem frequently_le_impliedVol (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hc : 0 < c) (hT : 0 < T) (hS : 0 < S) {C I : ℝ → ℝ} {a ℓ : ℝ} (ha : 0 < a) (hℓ0 : 0 < ℓ)
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsV K r (I K) S T = C K)
    (hC : ∃ᶠ K in atTop, a * Real.exp (-ℓ * w K) ≤ C K) (hcℓ : ℓ < 1 / (2 * c ^ 2 * T)) :
    ∃ᶠ K in atTop, c * Real.log K / √(w K) ≤ I K := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hcℓ
  have hW := tendsto_atTop_of_tendsto_div_log hw
  have hev : ∀ᶠ K in atTop, bsV K r (c * Real.log K / √(w K)) S T ≤ Real.exp (-m * w K) ∧
      (0 < I K ∧ bsV K r (I K) S T = C K) ∧ 0 < w K ∧ -Real.log a / (m - ℓ) < w K ∧
      0 < Real.log K ∧ 0 < K := by
    filter_upwards [eventually_bsV_curve_le_exp (r := r) hw hc hT hS (hℓ0.trans hm1) hm2, hI,
      hW.eventually_gt_atTop 0, hW.eventually_gt_atTop (-Real.log a / (m - ℓ)),
      Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with K h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  refine (hC.and_eventually hev).mono ?_
  rintro K ⟨hCK, hup, hIK, hWK, hWK1, hL, hK0⟩
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  have hσ0 : 0 < c * Real.log K / √(w K) := by positivity
  by_contra hlt
  have hmono := bsV_strictMonoOn_sigma (r := r) hK0 hT hS (mem_Ioi.2 hIK.1) (mem_Ioi.2 hσ0)
    (not_le.1 hlt)
  simp only [hIK.2] at hmono
  -- `exp (−m w) < a exp (−ℓ w)`
  have hA : Real.exp (-m * w K) < a * Real.exp (-ℓ * w K) := by
    have h1 : -Real.log a < (m - ℓ) * w K := by
      have := (div_lt_iff₀ (sub_pos.2 hm1)).1 hWK1
      linarith
    have h2 : Real.exp (-((m - ℓ) * w K)) < a :=
      calc Real.exp (-((m - ℓ) * w K)) < Real.exp (Real.log a) := Real.exp_lt_exp.2 (by linarith)
        _ = a := Real.exp_log ha
    calc Real.exp (-m * w K) = Real.exp (-((m - ℓ) * w K)) * Real.exp (-ℓ * w K) := by
          rw [← Real.exp_add]; ring_nf
      _ < a * Real.exp (-ℓ * w K) := by gcongr
  linarith

/-- **The large-strike `limsup` of implied volatility when the call price decays like
`exp (−ℓ · w)`.** Let `w K / log K → ∞` and let `I` be the implied volatility of `C` at all large
strikes. If `C` is `O(exp (−p · w))` for every `0 < p < ℓ`, and frequently at least a positive
multiple of `exp (−p · w)` for every `p > ℓ`, then
`limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`. -/
theorem limsup_impliedVol_eq (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < S) {C I : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsV K r (I K) S T = C K)
    (hle : ∀ p, 0 < p → p < ℓ → ∃ A, ∀ᶠ K in atTop, C K ≤ A * Real.exp (-p * w K))
    (hge : ∀ p > ℓ, ∃ a > 0, ∃ᶠ K in atTop, a * Real.exp (-p * w K) ≤ C K) :
    limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(2 * T * ℓ) := by
  have hW := tendsto_atTop_of_tendsto_div_log hw
  set L := 1 / √(2 * T * ℓ) with hL
  have hL0 : 0 < L := by positivity
  have hLsq : 1 / (2 * L ^ 2 * T) = ℓ := by
    rw [hL, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hpos : ∀ᶠ K in atTop, 0 < w K ∧ 0 < Real.log K := by
    filter_upwards [hW.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0]
      with K h1 h2 using ⟨h1, h2⟩
  -- the two one-sided statements, normalised
  have key_le (c : ℝ) (hc : L < c) : ∀ᶠ K in atTop, I K * √(w K) / Real.log K ≤ c := by
    have hc0 : 0 < c := hL0.trans hc
    have hcℓ : 1 / (2 * c ^ 2 * T) < ℓ := by
      rw [← hLsq]
      exact one_div_lt_one_div_of_lt (by positivity)
        (by nlinarith [pow_lt_pow_left₀ hc hL0.le two_ne_zero])
    obtain ⟨p, hp1, hp2⟩ := exists_between hcℓ
    obtain ⟨A, hA⟩ := hle p (lt_trans (by positivity) hp1) hp2
    filter_upwards [eventually_impliedVol_le (r := r) hw hc0 hT hS hI hA hp1, hpos]
      with K hK ⟨hWK, hLK⟩
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
    rw [div_le_iff₀ hLK]
    calc I K * √(w K) ≤ c * Real.log K / √(w K) * √(w K) := by gcongr
      _ = c * Real.log K := by field_simp
  have key_ge (c : ℝ) (hc0 : 0 < c) (hc : c < L) :
      ∃ᶠ K in atTop, c ≤ I K * √(w K) / Real.log K := by
    have hcℓ : ℓ < 1 / (2 * c ^ 2 * T) := by
      rw [← hLsq]
      exact one_div_lt_one_div_of_lt (by positivity)
        (by nlinarith [pow_lt_pow_left₀ hc hc0.le two_ne_zero])
    obtain ⟨p, hp1, hp2⟩ := exists_between hcℓ
    obtain ⟨a, ha, hfreq⟩ := hge p hp1
    refine ((frequently_le_impliedVol (r := r) hw hc0 hT hS ha (hℓ.trans hp1) hI hfreq
      hp2).and_eventually hpos).mono ?_
    rintro K ⟨hK, hWK, hLK⟩
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
    rw [le_div_iff₀ hLK]
    calc c * Real.log K = c * Real.log K / √(w K) * √(w K) := by field_simp
      _ ≤ I K * √(w K) := by gcongr
  have hhalf := key_ge (L / 2) (by positivity) (by linarith)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun K ↦ I K * √(w K) / Real.log K :=
    ⟨L + 1, by simpa using key_le (L + 1) (by linarith)⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop fun K ↦ I K * √(w K) / Real.log K :=
    .of_frequently_ge hhalf
  refine le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le hcobdd (key_le c hc))
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  rcases lt_or_ge 0 c with hc0 | hc0
  · exact le_limsup_of_frequently_le (key_ge c hc0 hc) hbdd
  · exact hc0.trans ((le_limsup_of_frequently_le hhalf hbdd).trans' (by positivity))

end MathFin
