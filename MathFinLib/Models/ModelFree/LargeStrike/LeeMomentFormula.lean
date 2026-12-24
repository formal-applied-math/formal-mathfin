/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.LargeStrikeBounds

/-!
# Lee's moment formula, the upper bound: the Black–Scholes call at variance `β·log(K/F)`

Lee's moment formula says that if `p̃` is the supremum of the `p` with `𝔼[S_T^{1+p}] < ∞`, then the
implied total variance at large strikes satisfies
`limsup I(K)²T / log(K/F) = ψ(p̃)`, with `ψ(p) = 2 − 4(√(p² + p) − p)`.
This file proves the half that needs no probability: a call price `O(K^{−p})` caps the implied
variance (`eventually_impliedVol_sq_le`). The reason is the sharp exponent of the Black–Scholes call
at total variance `β x`, `x = log(K/F) → ∞`:

  `bsCallFormula ≥ S η v φ(x/(νv) − νv/2)`, `v² = βx`, `ν = 1 − η`
  (`mul_gaussianPDFReal_le_bsCallFormula_sharp`),

and `(x/(νv) − νv/2)² = x(1/b − 1 + b/4)` with `b = ν²β`. This is below `2p x` exactly when
`b > ψ(p)` (`sq_two_sub_lt_of_leeSlope_lt`), so the Black–Scholes call along `β x` eventually
exceeds `exp(−p x)`.

## Main definitions

* `leeSlope`: Lee's function `ψ(p) = 2 − 4(√(p² + p) − p)`.

## Main results

* `mul_gaussianPDFReal_le_bsCallFormula_sharp`: for `v² ≤ 2k`, `S η v φ(k/((1−η)v) − (1−η)v/2) ≤
bsCallFormula`, the
  sharp form of `mul_gaussianPDFReal_le_bsCallFormula` (which has `+ v/2`).
* `leeSlope_pos`, `leeSlope_lt_two`, `sq_two_sub_lt_of_leeSlope_lt`: the algebra of `ψ`.
* `eventually_impliedVol_sq_le`: if `C K ≤ A K^{−p}` eventually, `p > 0`, and `I` is the implied
  volatility, then for every `β > ψ(p)`, `I(K)² T ≤ β log(K/S) − rTβ` eventually.

## References

* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]
* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010]

## Tags

Lee moment formula, implied volatility, extreme strikes, Black–Scholes call asymptotics,
moment index, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter ProbabilityTheory Real Set
open scoped Topology

/-- **Lee's function** `ψ(p) = 2 − 4(√(p² + p) − p)`: the largest slope `β` of the implied total
variance against log-moneyness when `𝔼[S_T^{1+p}]` is finite. -/
noncomputable def leeSlope (p : ℝ) : ℝ := 2 - 4 * (√(p ^ 2 + p) - p)

theorem leeSlope_lt_two {p : ℝ} (hp : 0 < p) : leeSlope p < 2 := by
  have : p < √(p ^ 2 + p) := Real.lt_sqrt hp.le |>.2 (by linarith)
  unfold leeSlope
  linarith

theorem leeSlope_pos {p : ℝ} (hp : 0 < p) : 0 < leeSlope p := by
  have : √(p ^ 2 + p) < p + 1 / 2 := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  unfold leeSlope
  linarith

/-- For `ψ(p) < b < 2`, `(2 − b)² < 8pb`, that is `(x/(νv) − νv/2)² < 2p x` at `b = ν²β`: the
quadratic `b² − (4 + 8p)b + 4` has the roots `2 + 4p ∓ 4√(p² + p)`. -/
theorem sq_two_sub_lt_of_leeSlope_lt {p b : ℝ} (hp : 0 < p) (h1 : leeSlope p < b) (h2 : b < 2) :
    (2 - b) ^ 2 < 8 * p * b := by
  have hs2 : √(p ^ 2 + p) ^ 2 = p ^ 2 + p := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(p ^ 2 + p) := Real.sqrt_nonneg _
  have h1' : 0 < b - (2 + 4 * p - 4 * √(p ^ 2 + p)) := by unfold leeSlope at h1; linarith
  have h2' : 0 < (2 + 4 * p + 4 * √(p ^ 2 + p)) - b := by linarith
  nlinarith [mul_pos h1' h2']

/-- **The sharp lower bound of the Black–Scholes call at a large strike.** With
`k = log(K/S) − rT`, `v = σ√T` and `v² ≤ 2k`, for every `0 < η < 1`,
`S η v φ(k/((1−η)v) − (1−η)v/2) ≤ bsCallFormula`: the vega on `[(1−η)σ, σ]` is at least
`S φ(k/((1−η)v) − (1−η)v/2) √T`, because `|d₁| = k/v' − v'/2` decreases in `v'`. -/
theorem mul_gaussianPDFReal_le_bsCallFormula_sharp {K r σ S T η : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ :
  0 < σ)
    (hT : 0 < T) (hv : (σ * √T) ^ 2 ≤ 2 * (Real.log (K / S) - r * T)) (hη : 0 < η)
    (hη1 : η < 1) :
    S * (η * (σ * √T)) *
        gaussianPDFReal 0 1 ((Real.log (K / S) - r * T) / ((1 - η) * (σ * √T)) -
          (1 - η) * (σ * √T) / 2) ≤ bsCallFormula K r σ S T := by
  set k := Real.log (K / S) - r * T with hk_def
  set D := k / ((1 - η) * (σ * √T)) - (1 - η) * (σ * √T) / 2 with hD
  have hs : 0 < √T := Real.sqrt_pos.2 hT
  have hn : 0 < σ * √T := mul_pos hσ hs
  have hk : 0 ≤ k := by nlinarith [sq_nonneg (σ * √T)]
  have ha : 0 < (1 - η) * σ := mul_pos (by linarith) hσ
  have hab : (1 - η) * σ ≤ σ := by nlinarith
  have hderiv (s : ℝ) (hs' : s ∈ interior (Icc ((1 - η) * σ) σ)) :
      S * gaussianPDFReal 0 1 D * √T ≤ deriv (fun s ↦ bsCallFormula K r s S T) s := by
    rw [interior_Icc] at hs'
    have hs0 : 0 < s := ha.trans hs'.1
    rw [(hasDerivAt_bsCallFormula_sigma (r := r) hK hS hs0 hT).deriv, bsVega]
    have hm : 0 < s * √T := mul_pos hs0 hs
    have hm1 : (1 - η) * (σ * √T) ≤ s * √T := by nlinarith [hs'.1]
    have hm2 : s * √T ≤ σ * √T := by nlinarith [hs'.2]
    have hlow : k / (σ * √T) - σ * √T / 2 ≤ k / (s * √T) - s * √T / 2 := by
      have : k / (σ * √T) ≤ k / (s * √T) := div_le_div_of_nonneg_left hk hm hm2
      linarith
    have hnn : 0 ≤ k / (σ * √T) - σ * √T / 2 := by
      rw [sub_nonneg, le_div_iff₀ hn]
      nlinarith [hv]
    have hup : k / (s * √T) - s * √T / 2 ≤ D := by
      have : k / (s * √T) ≤ k / ((1 - η) * (σ * √T)) :=
        div_le_div_of_nonneg_left hk (by nlinarith) hm1
      linarith
    have hle : gaussianPDFReal 0 1 D ≤ gaussianPDFReal 0 1 (bsd1 S K r s T) := by
      refine gaussianPDFReal_zero_one_le_of_abs_le ?_
      rw [bsd1_eq_neg_sub S K r hs0.ne' hT, abs_neg, ← hk_def,
        abs_of_nonneg (hnn.trans hlow), abs_of_nonneg (hnn.trans (hlow.trans hup))]
      exact hup
    gcongr
  have hcont : ContinuousOn (fun s ↦ bsCallFormula K r s S T) (Icc ((1 - η) * σ) σ) :=
    (bsCallFormula_continuousOn_sigma (r := r) hK hT hS).mono fun s hs' ↦ ha.trans_le hs'.1
  have hdiff : DifferentiableOn ℝ (fun s ↦ bsCallFormula K r s S T) (interior (Icc ((1 - η) * σ) σ))
    := by
    intro s hs'
    rw [interior_Icc] at hs'
    exact (hasDerivAt_bsCallFormula_sigma (r := r) hK hS (ha.trans hs'.1)
      hT).differentiableAt.differentiableWithinAt
  have hmvt := (convex_Icc ((1 - η) * σ) σ).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderiv
    ((1 - η) * σ) (left_mem_Icc.2 hab) σ (right_mem_Icc.2 hab) hab
  have h0 : 0 ≤ bsCallFormula K r ((1 - η) * σ) S T := bsCallFormula_nonneg_of_pos hS hK ha hT
  calc S * (η * (σ * √T)) * gaussianPDFReal 0 1 D
      = S * gaussianPDFReal 0 1 D * √T * (σ - (1 - η) * σ) := by ring
    _ ≤ bsCallFormula K r σ S T - bsCallFormula K r ((1 - η) * σ) S T := hmvt
    _ ≤ bsCallFormula K r σ S T := by linarith

/-- The square of the Gaussian argument at the sharp bound: for `m² = b x`,
`(x/m − m/2)² = x(1/b − 1 + b/4)`. -/
theorem sq_div_sub_eq {x m b : ℝ} (hb : 0 < b) (hm : 0 < m) (hm2 : m ^ 2 = b * x) (hx : 0 < x) :
    (x / m - m / 2) ^ 2 = x * (1 / b - 1 + b / 4) := by
  have h1 : x / m * m = x := div_mul_cancel₀ x hm.ne'
  have h2 : (x / m - m / 2) ^ 2 = (x / m) ^ 2 - x + m ^ 2 / 4 := by
    linear_combination (-1 : ℝ) * h1
  rw [h2, div_pow, hm2]
  field_simp

/-- **The Black–Scholes call along the curve `σ = √(βx/T)` decays like `exp(−q x)`** with `q < p`
whenever `ψ(p) < β < 2`: there are `q < p` and `c > 0` such that for every `K > 0` with
`x = log(K/S) − rT ≥ 1`, `c · exp(−q x) ≤ bsCallFormula K r √(βx/T) S T`. -/
theorem exists_exp_le_bsCallFormula_curve {S r T p β : ℝ} (hS : 0 < S) (hT : 0 < T) (hp : 0 < p)
    (hβ : leeSlope p < β) (hβ2 : β < 2) :
    ∃ q c : ℝ, 0 < c ∧ q < p ∧ ∀ K : ℝ, 0 < K → 1 ≤ Real.log (K / S) - r * T →
      c * Real.exp (-q * (Real.log (K / S) - r * T)) ≤
        bsCallFormula K r (√(β * (Real.log (K / S) - r * T) / T)) S T := by
  have hψ0 := leeSlope_pos hp
  have hβ0 : 0 < β := hψ0.trans hβ
  set b := (leeSlope p + β) / 2 with hb
  have hb1 : leeSlope p < b := by rw [hb]; linarith
  have hb2 : b < β := by rw [hb]; linarith
  have hb0 : 0 < b := hψ0.trans hb1
  have hE := sq_two_sub_lt_of_leeSlope_lt hp hb1 (hb2.trans hβ2)
  set E := 1 / b - 1 + b / 4 with hEdef
  have hE2 : E < 2 * p := by
    have : E = (2 - b) ^ 2 / (4 * b) := by rw [hEdef]; field_simp; ring
    rw [this, div_lt_iff₀ (by positivity)]
    linarith
  set ν := √(b / β) with hν
  have hν0 : 0 < ν := Real.sqrt_pos.2 (by positivity)
  have hν2 : ν ^ 2 = b / β := Real.sq_sqrt (by positivity)
  have hν1 : ν < 1 := (Real.sqrt_lt' one_pos).2 (by rw [one_pow, div_lt_one hβ0]; exact hb2)
  have hη0 : 0 < 1 - ν := by linarith
  have hη1 : 1 - ν < 1 := by linarith
  have hc₁0 : 0 < S * (1 - ν) * √β * (√(2 * π))⁻¹ := by positivity
  refine ⟨E / 2, S * (1 - ν) * √β * (√(2 * π))⁻¹, hc₁0, by linarith, fun K hK0 hx1 ↦ ?_⟩
  set x := Real.log (K / S) - r * T with hxdef
  have hx0 : 0 < x := by linarith
  set σβ := √(β * x / T) with hσβ
  have hσβ0 : 0 < σβ := Real.sqrt_pos.2 (by positivity)
  have hn2 : (σβ * √T) ^ 2 = β * x := by
    rw [mul_pow, hσβ, Real.sq_sqrt (by positivity), Real.sq_sqrt hT.le]
    field_simp
  have hn0 : 0 < σβ * √T := mul_pos hσβ0 (Real.sqrt_pos.2 hT)
  have hv : (σβ * √T) ^ 2 ≤ 2 * x := by rw [hn2]; nlinarith
  have hlow : S * ((1 - ν) * (σβ * √T)) * gaussianPDFReal 0 1
      (x / (ν * (σβ * √T)) - ν * (σβ * √T) / 2) ≤ bsCallFormula K r σβ S T := by
    have := mul_gaussianPDFReal_le_bsCallFormula_sharp (r := r) hS hK0 hσβ0 hT hv hη0 hη1
    rw [show 1 - (1 - ν) = ν by ring] at this
    exact this
  have hm2 : (ν * (σβ * √T)) ^ 2 = b * x := by
    rw [mul_pow, hν2, hn2]; field_simp
  have hD2 := sq_div_sub_eq hb0 (mul_pos hν0 hn0) hm2 hx0
  have hφ : gaussianPDFReal 0 1 (x / (ν * (σβ * √T)) - ν * (σβ * √T) / 2) =
      (√(2 * π))⁻¹ * Real.exp (-(x * E / 2)) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [hD2, neg_div]
  rw [hφ] at hlow
  have hsqrt : √β ≤ σβ * √T := by
    rw [← Real.sqrt_sq hn0.le, hn2]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc S * (1 - ν) * √β * (√(2 * π))⁻¹ * Real.exp (-(E / 2) * x)
      = (S * (1 - ν) * √β) * ((√(2 * π))⁻¹ * Real.exp (-(x * E / 2))) := by ring_nf
    _ ≤ S * ((1 - ν) * (σβ * √T)) * ((√(2 * π))⁻¹ * Real.exp (-(x * E / 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ bsCallFormula K r σβ S T := hlow

/-- **A call price `O(K^{−p})` caps the implied variance (Lee's upper bound).** If the call price
`C K ≤ A · exp(−p log K)` eventually, `p > 0`, and `I K` is the implied volatility, then for every
`β > ψ(p)` eventually `I(K)² T ≤ β (log(K/S) − rT)`: the Black–Scholes call at total variance
`β x`, `x = log(K/S) − rT`, is eventually above `exp(−p log K)`. -/
theorem eventually_impliedVol_sq_le {S r T p : ℝ} (hS : 0 < S) (hT : 0 < T) (hp : 0 < p)
    {C I : ℝ → ℝ} {A : ℝ} (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsCallFormula K r (I K) S T = C K)
    (hC : ∀ᶠ K in atTop, C K ≤ A * Real.exp (-p * Real.log K)) {β : ℝ}
    (hβ : leeSlope p < β) :
    ∀ᶠ K in atTop, I K ^ 2 * T ≤ β * (Real.log (K / S) - r * T) := by
  have hlog : Tendsto (fun K : ℝ ↦ Real.log (K / S)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hS)
  have hx : Tendsto (fun K ↦ Real.log (K / S) - r * T) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(r * T)) hlog
  have hψ2 := leeSlope_lt_two hp
  suffices key : ∀ β, leeSlope p < β → β < 2 →
      ∀ᶠ K in atTop, I K ^ 2 * T ≤ β * (Real.log (K / S) - r * T) by
    have h := key (min β ((leeSlope p + 2) / 2)) (lt_min hβ (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    filter_upwards [h, hx.eventually_ge_atTop 0] with K hK hx0
    exact hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0)
  intro β hβ hβ2
  obtain ⟨q, c, hc, hq, hcurve⟩ := exists_exp_le_bsCallFormula_curve (r := r) hS hT hp hβ hβ2
  have hdecay : Tendsto (fun K ↦ A * Real.exp (-p * (Real.log S + r * T)) *
      Real.exp (-(p - q) * (Real.log (K / S) - r * T))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (hx.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.2 hq)))).const_mul
        (A * Real.exp (-p * (Real.log S + r * T)))
    simpa using this
  filter_upwards [hI, hC, hdecay.eventually (gt_mem_nhds hc), hx.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with K hIK hCK hdec hx1 hK0
  set x := Real.log (K / S) - r * T with hxdef
  have hlogK : Real.log K = x + (Real.log S + r * T) := by
    rw [hxdef, Real.log_div hK0.ne' hS.ne']; ring
  have hσ0 : 0 < √(β * x / T) := Real.sqrt_pos.2 (by
    have : 0 < x := by linarith
    have hβ0 := (leeSlope_pos hp).trans hβ
    positivity)
  have hstrict : C K < bsCallFormula K r (√(β * x / T)) S T := by
    calc C K ≤ A * Real.exp (-p * Real.log K) := hCK
      _ = A * Real.exp (-p * (Real.log S + r * T)) * Real.exp (-(p - q) * x) *
            Real.exp (-q * x) := by
          have : -p * (x + (Real.log S + r * T)) =
              -p * (Real.log S + r * T) + (-(p - q) * x + -q * x) := by ring
          rw [hlogK, this, Real.exp_add, Real.exp_add]
          ring
      _ < c * Real.exp (-q * x) := mul_lt_mul_of_pos_right hdec (Real.exp_pos _)
      _ ≤ bsCallFormula K r (√(β * x / T)) S T := hcurve K hK0 hx1
  have hIlt : I K < √(β * x / T) :=
    ((strictMonoOn_bsCallFormula_sigma (r := r) hK0 hT hS).lt_iff_lt (mem_Ioi.2 hIK.1)
      (mem_Ioi.2 hσ0)).1 (hIK.2.symm ▸ hstrict)
  have hx0 : 0 < x := by linarith
  have hβ0 := (leeSlope_pos hp).trans hβ
  calc I K ^ 2 * T ≤ (√(β * x / T)) ^ 2 * T :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hIK.1.le hIlt.le 2) hT.le
    _ = β * x := by rw [Real.sq_sqrt (by positivity)]; field_simp

end MathFinLib
