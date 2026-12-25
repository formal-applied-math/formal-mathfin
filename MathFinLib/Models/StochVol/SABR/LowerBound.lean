/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.SABR.Subsolution

/-!
# Lower bound for the right tail of absorbed SABR: the choice of the order

The bound `Tube.Valid.half_le` holds for every valid tube, at every level `k` that its window
reaches. With
`(1 - β) k = ν² (1 - ρ²) T ξ⁶` the choice

`l = ξ⁶ + 3 |ρ| √(b / (1 - ρ²)) ξ³ + κ ξ²`, `q = ξ⁴`

reaches `k` at a cost of at most `c₋ k² + c_{3/2} k ^ (3 / 2) + O(ξ⁸)`, and `ξ⁸` is of order
`k ^ (4 / 3)`. The term of order `ξ³` in `l` offsets the loss of `3 g₀` in the speed of the radius.

The formal calculation of Cao and Huang has a tube of width `l ^ (-5 / 8)` and an error
`O(l ^ (5 / 4))` in the principal eigenvalue, which would give `O(k ^ (5 / 4))` in the tail. Here
the width is `ξ⁻⁴`, of order `l ^ (-2 / 3)`, and the error proved is `O(k ^ (4 / 3))`.

The width `1 / q` balances two errors. To keep the ratio in the tube costs a rate of order `q²`
(`InTube.tubeConst`), and in the tube the rate falls short of its supremum by a term of order
`l² / q` (`InTube.fibreRate_ge`). With `l` of order `ξ⁶` the two agree at `q = ξ⁴`, and both are of
order `ξ⁸`. The term `κ ξ²` in `l` pays for the error `K₂ (1 + l / q) T` in the logarithm of the
radius.

## Main definitions

* `Tube.order`, `Tube.ofScale`: the order `l` and the tube at the scale `ξ`.

## Main results

* `IsAbsorbedSABR.tail_lower_bound`:
  `exp (-(c₋ k² + c_{3/2} k ^ (3 / 2)) - C k ^ (4 / 3)) ≤ P(F_T > f₀ eᵏ)` for large `k`.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Conjecture 8.1

## Tags

SABR model, tail asymptotics, subsolution, MSC 60J60, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MathFinLib.PowerDiffusion

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

namespace Tube

/-- The constant `√(b / (1 - ρ²))`, the value of `s̄ √l` at every scale. -/
def centerConst (β ρ : ℝ) : ℝ := √(singularDrift β / (1 - (-ρ) ^ 2))

/-- The order `l` at the scale `ξ`. -/
def order (β ρ κ ξ : ℝ) : ℝ := ξ ^ 6 + 3 * (-ρ * centerConst β ρ) * ξ ^ 3 + κ * ξ ^ 2

/-- The tube at the scale `ξ`. -/
def ofScale (β ρ ν α f₀ κ ξ : ℝ) : Tube where
  β := β
  ρ := ρ
  ν := ν
  α := α
  f₀ := f₀
  l := order β ρ κ ξ
  q := ξ ^ 4
  sb := centerConst β ρ / √(order β ρ κ ξ)

section Order

variable {β ρ κ ξ : ℝ}

private lemma centerConst_pos (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < 1 - (-ρ) ^ 2) :
    0 < centerConst β ρ := Real.sqrt_pos.2 (div_pos (singularDrift_pos hβ hβ1) hr)

theorem centerConst_sq (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < 1 - (-ρ) ^ 2) :
    (1 - (-ρ) ^ 2) * centerConst β ρ ^ 2 = singularDrift β := by
  rw [centerConst, Real.sq_sqrt (div_pos (singularDrift_pos hβ hβ1) hr).le,
    mul_div_cancel₀ _ hr.ne']

variable (hB : 0 ≤ -ρ * centerConst β ρ) (hκ : 0 ≤ κ) (hξ : 1 ≤ ξ)

include hB hκ hξ

private lemma pow_le_order : ξ ^ 6 ≤ order β ρ κ ξ := by
  have hξ0 : 0 ≤ ξ := by linarith
  rw [order]
  have h1 : 0 ≤ 3 * (-ρ * centerConst β ρ) * ξ ^ 3 := by positivity
  have h2 : 0 ≤ κ * ξ ^ 2 := by positivity
  linarith

private lemma order_le : order β ρ κ ξ ≤ (1 + 3 * (-ρ * centerConst β ρ) + κ) * ξ ^ 6 := by
  have h1 : ξ ^ 3 ≤ ξ ^ 6 := pow_le_pow_right₀ hξ (by norm_num)
  have h2 : ξ ^ 2 ≤ ξ ^ 6 := pow_le_pow_right₀ hξ (by norm_num)
  rw [order]
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (-ρ * centerConst β ρ)),
    mul_le_mul_of_nonneg_left h2 hκ]

private lemma cube_le_sqrt_order : ξ ^ 3 ≤ √(order β ρ κ ξ) := by
  have hξ0 : 0 ≤ ξ := by linarith
  refine Real.le_sqrt_of_sq_le ((pow_le_order hB hκ hξ).trans' (le_of_eq ?_))
  ring

private lemma sqrt_order_le : √(order β ρ κ ξ) ≤ ξ ^ 3 + (3 * (-ρ * centerConst β ρ) + κ) := by
  have hξ0 : 0 ≤ ξ := by linarith
  set B := -ρ * centerConst β ρ
  rw [Real.sqrt_le_left (by positivity), order]
  have h1 : κ * ξ ^ 2 ≤ κ * ξ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hξ (by norm_num)) hκ
  have h2 : 0 ≤ (3 * B + κ) * ξ ^ 3 := by positivity
  have e : (ξ ^ 3 + (3 * B + κ)) ^ 2
      = ξ ^ 6 + (3 * B * ξ ^ 3 + κ * ξ ^ 3) + (3 * B + κ) * ξ ^ 3 + (3 * B + κ) ^ 2 := by ring
  rw [e]
  linarith [sq_nonneg (3 * B + κ)]

end Order

variable {β ρ ν α f₀ κ ξ T : ℝ}

/-- The term `g₀` at the scale `ξ`. -/
private lemma g₀_ofScale (hl : 0 < order β ρ κ ξ) : (ofScale β ρ ν α f₀ κ ξ).g₀
    = (1 - (-ρ) ^ 2) * (-ρ * centerConst β ρ) * √(order β ρ κ ξ) := by
  have h1 : √(order β ρ κ ξ) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have h2 : √(order β ρ κ ξ) ^ 2 = order β ρ κ ξ := Real.sq_sqrt hl.le
  change -ρ * (1 - (-ρ) ^ 2) * order β ρ κ ξ * (centerConst β ρ / √(order β ρ κ ξ)) = _
  field_simp
  rw [h2]
  ring

/-- The parameters are admissible at every large scale. -/
theorem exists_valid (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν)
    (hα : 0 < α) (hf₀ : 0 < f₀) (hκ : 0 ≤ κ) :
    ∃ Ξ, ∀ ξ ≥ Ξ, (ofScale β ρ ν α f₀ κ ξ).Valid := by
  have hr : 0 < 1 - (-ρ) ^ 2 := by nlinarith
  have hb := singularDrift_pos hβ hβ1
  have hc := centerConst_pos hβ hβ1 hr
  have hc2 := centerConst_sq hβ hβ1 hr
  have hp : 0 ≤ -ρ := neg_nonneg.2 hρ0
  have hB : 0 ≤ -ρ * centerConst β ρ := mul_nonneg hp hc.le
  set c := centerConst β ρ with hcdef
  set b := singularDrift β with hbdef
  set s := ratio β ν α ![f₀, 0, 0] with hs
  have hs0 : 0 < s := ratio_pos hβ1 hν hα hf₀
  set L := 1 + (3 * (-ρ * c) + κ)
  have hL : 0 < L := by positivity
  refine ⟨1 + c / s + 2 * L / c + (4 * (-ρ * c) + 2 * b / (1 - (-ρ) ^ 2)), fun ξ hξ ↦ ?_⟩
  have e1 : 0 ≤ c / s := by positivity
  have e2 : 0 ≤ 2 * L / c := by positivity
  have e3 : 0 ≤ 4 * (-ρ * c) + 2 * b / (1 - (-ρ) ^ 2) := by positivity
  have hξ1 : 1 ≤ ξ := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hl1 := pow_le_order (β := β) hB hκ hξ1
  have hl0 : 0 < order β ρ κ ξ := (by positivity : 0 < ξ ^ 6).trans_le hl1
  have hw1 := cube_le_sqrt_order (β := β) hB hκ hξ1
  have hw2 := sqrt_order_le (β := β) hB hκ hξ1
  have hww : √(order β ρ κ ξ) ^ 2 = order β ρ κ ξ := Real.sq_sqrt hl0.le
  have hξ3 : ξ ≤ ξ ^ 3 := le_self_pow₀ hξ1 (by norm_num)
  set w := √(order β ρ κ ξ) with hw
  have hw0 : 0 < w := by linarith
  refine ⟨hβ, hβ1, hρ1, hρ0, hν, hα, hf₀, ⟨hp, show -ρ < 1 by linarith, hb, div_pos hc hw0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change (1 - (-ρ) ^ 2) * order β ρ κ ξ * (c / w) ^ 2 = b
    rw [← hww, ← hc2]
    field_simp
  · change c / w ≤ s
    rw [div_le_comm₀ hw0 hs0]
    linarith
  · exact one_le_pow₀ hξ1
  · exact (pow_le_pow_right₀ hξ1 (by norm_num)).trans hl1
  · change 2 ≤ ξ ^ 4 * (c / w)
    have h1 : w ≤ L * ξ ^ 3 := by
      have h2 : 1 ≤ ξ ^ 3 := one_le_pow₀ hξ1
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * (-ρ * c) + κ)
      change w ≤ (1 + (3 * (-ρ * c) + κ)) * ξ ^ 3
      linarith
    have h4 : 2 * L ≤ ξ * c := by
      rw [← div_le_iff₀ hc]
      linarith
    rw [mul_div_assoc', le_div_iff₀ hw0]
    calc 2 * w ≤ 2 * (L * ξ ^ 3) := by gcongr
      _ = 2 * L * ξ ^ 3 := by ring
      _ ≤ ξ * c * ξ ^ 3 := by gcongr
      _ = ξ ^ 4 * c := by ring
  · change 2 * (order β ρ κ ξ * (-ρ * (1 - (-ρ) ^ 2) * order β ρ κ ξ * (c / w)))
      + b * order β ρ κ ξ ≤ (1 - (-ρ) ^ 2) * order β ρ κ ξ ^ 2 / 2
    have h1 : -ρ * (1 - (-ρ) ^ 2) * order β ρ κ ξ * (c / w) = (1 - (-ρ) ^ 2) * (-ρ * c) * w := by
      rw [← hww]
      field_simp
    have h2 : 4 * (-ρ * c) + 2 * b / (1 - (-ρ) ^ 2) ≤ w := by linarith
    have h3 : (1 - (-ρ) ^ 2) * (4 * (-ρ * c)) + 2 * b ≤ (1 - (-ρ) ^ 2) * w := by
      have h4 := mul_le_mul_of_nonneg_left h2 hr.le
      rwa [mul_add, mul_div_cancel₀ _ hr.ne'] at h4
    have h5 : 1 ≤ w := by linarith
    have h6 := mul_le_mul_of_nonneg_left h3 hw0.le
    have h7 : 2 * ((1 - (-ρ) ^ 2) * (-ρ * c) * w) + b ≤ (1 - (-ρ) ^ 2) * w ^ 2 / 2 := by
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 hl0.le
    rw [h1]
    rw [hww] at h8
    linarith

/-- The saturating term `∫₀ᵀ exp (-ξ⁴ t) dt` is at most `1 / ξ⁴`, whatever the maturity. -/
theorem saturation_le (hξ : 0 < ξ) :
    (1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4 ≤ 1 / ξ ^ 4 := by
  gcongr
  linarith [Real.exp_pos (-ξ ^ 4 * T)]

/-- The accumulated error in the logarithm of the radius is of order `ξ²`. -/
private lemma saturation_order_le (hB : 0 ≤ -ρ * centerConst β ρ) (hκ : 0 ≤ κ) (hξ1 : 1 ≤ ξ)
    (hT : 0 ≤ T) :
    (1 + order β ρ κ ξ / ξ ^ 4) * T
      + order β ρ κ ξ * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4)
      ≤ T + (ξ ^ 2 + (3 * (-ρ * centerConst β ρ) + κ)) * (T + 1) := by
  have hξ0 : 0 < ξ := by linarith
  have hl0 : 0 < order β ρ κ ξ :=
    (by positivity : 0 < ξ ^ 6).trans_le (pow_le_order (β := β) hB hκ hξ1)
  have e : order β ρ κ ξ = ξ ^ 6 + 3 * (-ρ * centerConst β ρ) * ξ ^ 3 + κ * ξ ^ 2 := rfl
  set B := -ρ * centerConst β ρ
  have hlq : order β ρ κ ξ / ξ ^ 4 ≤ ξ ^ 2 + (3 * B + κ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ξ ^ 3 ≤ ξ ^ 4 := pow_le_pow_right₀ hξ1 (by norm_num)
    have h2 : ξ ^ 2 ≤ ξ ^ 4 := pow_le_pow_right₀ hξ1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * B)
    have h4 := mul_le_mul_of_nonneg_left h2 hκ
    rw [e]
    linarith
  have h1 := mul_le_mul_of_nonneg_left (saturation_le (T := T) hξ0) hl0.le
  have h2 := mul_le_mul_of_nonneg_right hlq (by linarith : 0 ≤ T + 1)
  have h3 : order β ρ κ ξ * (1 / ξ ^ 4) = order β ρ κ ξ / ξ ^ 4 := by ring
  linarith

/-- The factor `s̄ / (2 + s̄)` costs a logarithm of the scale. -/
private lemma log_factor_ge (hB : 0 ≤ -ρ * centerConst β ρ) (hc : 0 < centerConst β ρ) (hκ : 0 ≤ κ)
    (hξ1 : 1 ≤ ξ) :
    -(Real.log (1 + 2 * (1 + (3 * (-ρ * centerConst β ρ) + κ)) / centerConst β ρ) + 3 * ξ)
      ≤ Real.log (centerConst β ρ / √(order β ρ κ ξ)
        / (2 + centerConst β ρ / √(order β ρ κ ξ))) := by
  have hξ0 : 0 < ξ := by linarith
  have hw0 : 0 < √(order β ρ κ ξ) :=
    (by positivity : 0 < ξ ^ 3).trans_le (cube_le_sqrt_order hB hκ hξ1)
  have hw2 := sqrt_order_le hB hκ hξ1
  set c := centerConst β ρ
  set B := -ρ * c
  set L := 1 + (3 * B + κ) with hL
  set w := √(order β ρ κ ξ)
  have hξ3 : 1 ≤ ξ ^ 3 := one_le_pow₀ hξ1
  have h1 : w ≤ L * ξ ^ 3 := by
    have h3 := mul_le_mul_of_nonneg_left hξ3 (by positivity : 0 ≤ 3 * B + κ)
    rw [hL]
    linarith
  have h2 : (c / w / (2 + c / w))⁻¹ = 1 + 2 * w / c := by field_simp; ring
  have h4 : 1 + 2 * w / c ≤ (1 + 2 * L / c) * ξ ^ 3 := by
    have h5 : 2 * w / c ≤ 2 * (L * ξ ^ 3) / c := by gcongr
    have h6 : 2 * (L * ξ ^ 3) / c = 2 * L / c * ξ ^ 3 := by ring
    linarith
  have h7 := Real.log_le_log (by positivity) h4
  rw [← h2, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h7
  have h8 := Real.log_le_sub_one_of_pos hξ0
  push_cast at h7
  linarith

/-- An edge of the window: the difference of the exponents. -/
theorem A₀_sub_A (D : Tube) (m t : ℝ) : D.A₀ t - D.A m t = Real.log 4 + m * D.n₀
    + m * (D.ν ^ 2 * D.slope * t) + D.ν ^ 2 * D.K₂ * ((1 + D.l / D.q) * t
      + D.l * ((1 - Real.exp (-D.q * t)) / D.q)) := by
  rw [A₀, A, growth, growth]
  ring

/-- **Every large scale reaches its level** if the coefficient of `ξ²` in the order is large. -/
theorem exists_reach (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν)
    (hα : 0 < α) (hf₀ : 0 < f₀) (hT : 0 < T) (x₀ : ℝ) :
    ∃ κ ≥ 0, ∃ Ξ, ∀ ξ ≥ Ξ, (ofScale β ρ ν α f₀ κ ξ).Valid ∧
      x₀ + ν ^ 2 * (1 - (-ρ) ^ 2) * T * ξ ^ 6
        ≤ (ofScale β ρ ν α f₀ κ ξ).A (-1) T - (ofScale β ρ ν α f₀ κ ξ).A₀ T
          + Real.log ((ofScale β ρ ν α f₀ κ ξ).sb / (2 + (ofScale β ρ ν α f₀ κ ξ).sb)) := by
  have hr : 0 < 1 - (-ρ) ^ 2 := by nlinarith
  have hc := centerConst_pos hβ hβ1 hr
  have hp : 0 ≤ -ρ := neg_nonneg.2 hρ0
  have hB : 0 ≤ -ρ * centerConst β ρ := mul_nonneg hp hc.le
  set K := InTube.slopeConst (-ρ) (singularDrift β) (ratio β ν α ![f₀, 0, 0]) with hK
  set n := Real.log (radiusSq β ρ ν α ![f₀, 0, 0]) / 2 with hn
  have hKT : 0 ≤ K := InTube.slopeConst_nonneg (singularDrift_pos hβ hβ1).le
    (ratio_pos hβ1 hν hα hf₀).le hr
  set κ := (ν ^ 2 * K * (T + 1) + 1) / (ν ^ 2 * (1 - (-ρ) ^ 2) * T) with hκdef
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨Ξ, hΞ⟩ := exists_valid (κ := κ) hβ hβ1 hρ1 hρ0 hν hα hf₀ hκ
  set c := centerConst β ρ with hcdef
  set B := -ρ * c with hBdef
  set L := 1 + (3 * B + κ) with hL
  have hL0 : 0 < L := by positivity
  set M := x₀ + Real.log 4 - n + ν ^ 2 * (1 - (-ρ) ^ 2) * T * (3 * B * (3 * B + κ))
    + ν ^ 2 * K * (T + (3 * B + κ) * (T + 1)) + Real.log (1 + 2 * L / c)
  refine ⟨κ, hκ, max Ξ (max 4 M), fun ξ hξ ↦ ⟨hΞ ξ ((le_max_left _ _).trans hξ), ?_⟩⟩
  have hξ4 : 4 ≤ ξ := (le_max_left _ _).trans ((le_max_right _ _).trans hξ)
  have hξM : M ≤ ξ := (le_max_right _ _).trans ((le_max_right _ _).trans hξ)
  have hξ1 : 1 ≤ ξ := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hD := hΞ ξ ((le_max_left _ _).trans hξ)
  have hl1 := pow_le_order (β := β) hB hκ hξ1
  have hl0 : 0 < order β ρ κ ξ := (by positivity : 0 < ξ ^ 6).trans_le hl1
  have hw1 := cube_le_sqrt_order (β := β) hB hκ hξ1
  have hw2 := sqrt_order_le (β := β) hB hκ hξ1
  have hg := g₀_ofScale (ν := ν) (α := α) (f₀ := f₀) hl0
  have herr := saturation_order_le hB hκ hξ1 hT.le
  have hlog := log_factor_ge hB hc hκ hξ1
  have hgap := A₀_sub_A (ofScale β ρ ν α f₀ κ ξ) (-1) T
  have hslope : (ofScale β ρ ν α f₀ κ ξ).slope
      = (1 - (-ρ) ^ 2) * order β ρ κ ξ - 3 * ((1 - (-ρ) ^ 2) * B * √(order β ρ κ ξ)) := by
    rw [slope, hg]
    rfl
  rw [hslope] at hgap
  change _ = Real.log 4 + -1 * n + -1 * (ν ^ 2 * _ * T)
    + ν ^ 2 * K * ((1 + order β ρ κ ξ / ξ ^ 4) * T
    + order β ρ κ ξ * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4)) at hgap
  change _ ≤ _ + Real.log (c / √(order β ρ κ ξ) / (2 + c / √(order β ρ κ ξ)))
  have h1 := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ ν ^ 2 * K)
  have h2 := mul_le_mul_of_nonneg_left hw2
    (by positivity : 0 ≤ ν ^ 2 * (1 - (-ρ) ^ 2) * T * (3 * B))
  have h3 : ν ^ 2 * (1 - (-ρ) ^ 2) * T * κ = ν ^ 2 * K * (T + 1) + 1 := by
    rw [hκdef, mul_div_cancel₀ _ (by positivity : ν ^ 2 * (1 - (-ρ) ^ 2) * T ≠ 0)]
  have h4 : order β ρ κ ξ = ξ ^ 6 + 3 * B * ξ ^ 3 + κ * ξ ^ 2 := rfl
  have h5 : ν ^ 2 * ((1 - (-ρ) ^ 2) * order β ρ κ ξ
      - 3 * ((1 - (-ρ) ^ 2) * B * √(order β ρ κ ξ))) * T
      = ν ^ 2 * (1 - (-ρ) ^ 2) * T * ξ ^ 6 + ν ^ 2 * (1 - (-ρ) ^ 2) * T * (3 * B) * ξ ^ 3
        + (ν ^ 2 * (1 - (-ρ) ^ 2) * T * κ) * ξ ^ 2
        - ν ^ 2 * (1 - (-ρ) ^ 2) * T * (3 * B) * √(order β ρ κ ξ) := by
    rw [h4]
    ring
  rw [h3] at h5
  rw [h5] at hgap
  have h6 : M + 3 * ξ ≤ ξ ^ 2 := by nlinarith
  have h7 : M = x₀ + Real.log 4 - n + ν ^ 2 * (1 - (-ρ) ^ 2) * T * (3 * B * (3 * B + κ))
    + ν ^ 2 * K * (T + (3 * B + κ) * (T + 1)) + Real.log (1 + 2 * L / c) := rfl
  rw [h7] at h6
  linarith

/-- The cost at the scale `ξ` is at most
`ν² T ((1 - ρ²) ξ¹² / 2 + 2 |ρ| √((1 - ρ²) b) ξ⁹) + O(ξ⁸)`. -/
theorem exists_cost_le (hρ0 : ρ ≤ 0) (hT : 0 < T) (hκ : 0 ≤ κ) :
    ∃ C, ∀ ξ ≥ 1, (ofScale β ρ ν α f₀ κ ξ).Valid →
      (ofScale β ρ ν α f₀ κ ξ).A₀ T + (ofScale β ρ ν α f₀ κ ξ).l
          * ((ofScale β ρ ν α f₀ κ ξ).A₀ T - (ofScale β ρ ν α f₀ κ ξ).A 1 T)
        ≤ ν ^ 2 * T * ((1 - (-ρ) ^ 2) * ξ ^ 12 / 2
            + 2 * ((1 - (-ρ) ^ 2) * (-ρ * centerConst β ρ)) * ξ ^ 9) + C * ξ ^ 8 := by
  have hB : 0 ≤ -ρ * centerConst β ρ := mul_nonneg (neg_nonneg.2 hρ0) (Real.sqrt_nonneg _)
  set B := -ρ * centerConst β ρ with hBdef
  set r := 1 - (-ρ) ^ 2 with hr
  set L := 1 + 3 * B + κ with hL
  set k₁ := 5 * singularDrift β + 1 + ratio β ν α ![f₀, 0, 0] + ratio β ν α ![f₀, 0, 0] ^ 2
  set k₂ := InTube.slopeConst (-ρ) (singularDrift β) (ratio β ν α ![f₀, 0, 0])
  set k₃ := InTube.tubeConst (singularDrift β) (ratio β ν α ![f₀, 0, 0]) ν
  refine ⟨ν ^ 2 * T * (r / 2 * ((3 * B) ^ 2 + 2 * κ + 2 * (3 * B) * κ + κ ^ 2)) + k₃ * T
    + L * Real.log 4 + ν ^ 2 * (k₁ + k₂) * (L * T + L ^ 2 * (T + 1)), fun ξ hξ1 hD ↦ ?_⟩
  have hξ0 : 0 < ξ := by linarith
  have hr0 : 0 < r := hD.param.r_pos
  have hl1 := pow_le_order (β := β) hB hκ hξ1
  have hl2 := order_le (β := β) hB hκ hξ1
  have hl0 : 0 < order β ρ κ ξ := (by positivity : 0 < ξ ^ 6).trans_le hl1
  have hw1 := cube_le_sqrt_order (β := β) hB hκ hξ1
  have hg := g₀_ofScale (ν := ν) (α := α) (f₀ := f₀) hl0
  rw [← hr, ← hBdef] at hg
  have hk₂ : 0 ≤ k₂ := InTube.slopeConst_nonneg hD.param.hb.le hD.param.s₀_pos.le hD.param.r_pos
  have hs : 0 < ratio β ν α ![f₀, 0, 0] := hD.param.s₀_pos
  have hb : 0 < singularDrift β := hD.param.hb
  have hk₁ : 0 < k₁ := by positivity
  have hL0 : 0 < L := by positivity
  have p1 : ξ ^ 6 ≤ ξ ^ 8 := pow_le_pow_right₀ hξ1 (by norm_num)
  have p2 : ξ ^ 5 ≤ ξ ^ 8 := pow_le_pow_right₀ hξ1 (by norm_num)
  have p3 : ξ ^ 4 ≤ ξ ^ 8 := pow_le_pow_right₀ hξ1 (by norm_num)
  have h4 : order β ρ κ ξ = ξ ^ 6 + 3 * B * ξ ^ 3 + κ * ξ ^ 2 := rfl
  have hl8 : order β ρ κ ξ ≤ L * ξ ^ 8 := hl2.trans (by gcongr)
  have hlq : order β ρ κ ξ ^ 2 / ξ ^ 4 ≤ L ^ 2 * ξ ^ 8 := by
    rw [div_le_iff₀ (by positivity)]
    calc order β ρ κ ξ ^ 2 ≤ (L * ξ ^ 6) ^ 2 := by gcongr
      _ = _ := by ring
  have hlE : order β ρ κ ξ ^ 2 * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4) ≤ L ^ 2 * ξ ^ 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left (saturation_le hξ0) (sq_nonneg _))
      (le_of_eq_of_le ?_ hlq)
    ring
  -- the cost as a polynomial in the order
  have hcost : (ofScale β ρ ν α f₀ κ ξ).A₀ T + (ofScale β ρ ν α f₀ κ ξ).l
        * ((ofScale β ρ ν α f₀ κ ξ).A₀ T - (ofScale β ρ ν α f₀ κ ξ).A 1 T)
      = ν ^ 2 * T * (r * order β ρ κ ξ ^ 2 / 2 - r * B * (order β ρ κ ξ * √(order β ρ κ ξ)))
        + k₃ * T * ξ ^ 8 + order β ρ κ ξ * Real.log 4
        + ν ^ 2 * (k₁ + k₂) * (order β ρ κ ξ * T + order β ρ κ ξ ^ 2 / ξ ^ 4 * T
          + order β ρ κ ξ ^ 2 * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4)) := by
    rw [A₀_sub_A, A₀, growth, c₀, slope, hg]
    change -(order β ρ κ ξ * _) + (k₃ * (ξ ^ 4) ^ 2 - ν ^ 2 * (r * order β ρ κ ξ ^ 2 / 2
        - 2 * (order β ρ κ ξ * (r * B * √(order β ρ κ ξ))))
      + ν ^ 2 * k₁ * (order β ρ κ ξ + order β ρ κ ξ ^ 2 / ξ ^ 4)) * T
      + ν ^ 2 * k₁ * order β ρ κ ξ ^ 2 * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4)
      + order β ρ κ ξ * (Real.log 4 + 1 * _
        + 1 * (ν ^ 2 * (r * order β ρ κ ξ - 3 * (r * B * √(order β ρ κ ξ))) * T)
        + ν ^ 2 * k₂ * ((1 + order β ρ κ ξ / ξ ^ 4) * T
          + order β ρ κ ξ * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4))) = _
    ring
  have hmain : r * order β ρ κ ξ ^ 2 / 2 - r * B * (order β ρ κ ξ * √(order β ρ κ ξ))
      ≤ r * ξ ^ 12 / 2 + 2 * (r * B) * ξ ^ 9
        + r / 2 * ((3 * B) ^ 2 + 2 * κ + 2 * (3 * B) * κ + κ ^ 2) * ξ ^ 8 := by
    have h1 : ξ ^ 9 ≤ order β ρ κ ξ * √(order β ρ κ ξ) := by
      calc ξ ^ 9 = ξ ^ 6 * ξ ^ 3 := by ring
        _ ≤ _ := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r * B)
    have h3 : r * order β ρ κ ξ ^ 2 / 2 = r * ξ ^ 12 / 2 + 3 * (r * B) * ξ ^ 9
        + r / 2 * ((3 * B) ^ 2 * ξ ^ 6 + 2 * κ * ξ ^ 8 + 2 * (3 * B) * κ * ξ ^ 5
          + κ ^ 2 * ξ ^ 4) := by
      rw [h4]
      ring
    have h5 : (3 * B) ^ 2 * ξ ^ 6 + 2 * κ * ξ ^ 8 + 2 * (3 * B) * κ * ξ ^ 5 + κ ^ 2 * ξ ^ 4
        ≤ ((3 * B) ^ 2 + 2 * κ + 2 * (3 * B) * κ + κ ^ 2) * ξ ^ 8 := by
      have a1 := mul_le_mul_of_nonneg_left p1 (sq_nonneg (3 * B))
      have a2 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 2 * (3 * B) * κ)
      have a3 := mul_le_mul_of_nonneg_left p3 (sq_nonneg κ)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ r / 2)
    rw [h3]
    linarith
  rw [hcost]
  have t1 := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ ν ^ 2 * T)
  have t2 := mul_le_mul_of_nonneg_right hl8 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have t3 : order β ρ κ ξ * T + order β ρ κ ξ ^ 2 / ξ ^ 4 * T
      + order β ρ κ ξ ^ 2 * ((1 - Real.exp (-ξ ^ 4 * T)) / ξ ^ 4)
      ≤ (L * T + L ^ 2 * (T + 1)) * ξ ^ 8 := by
    have a1 := mul_le_mul_of_nonneg_right hl8 hT.le
    have a2 := mul_le_mul_of_nonneg_right hlq hT.le
    linarith
  have t4 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ ν ^ 2 * (k₁ + k₂))
  linarith

end Tube

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}
  {h : IsBrownianFamily ![Z, Z'] ℱ μ} {hZc : ∀ ω, Continuous fun t ↦ Z t ω}
  {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}

/-- **Lower bound for the right tail.** For `ρ ∈ (-1, 0]` and large `k`,
`P(F_T > f₀ eᵏ) ≥ exp (-(c₋ k² + c_{3/2} k ^ (3 / 2)) - C k ^ (4 / 3))`. -/
theorem IsAbsorbedSABR.tail_lower_bound (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ)
    (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α) (hf₀ : 0 < f₀) (hT : 0 < T) :
    ∃ C K₀ : ℝ, ∀ k ≥ K₀,
      Real.exp (-(leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ))
        - C * k ^ (4 / 3 : ℝ)) ≤ μ.real {ω | f₀ * Real.exp k < F T ω} := by
  have hT' : (0 : ℝ) < T := hT
  have hr : 0 < 1 - (-ρ) ^ 2 := by nlinarith
  have hb1 : 0 < 1 - β := by linarith
  have hb := singularDrift_pos hβ0 hβ1
  obtain ⟨κ, hκ, Ξ, hΞ⟩ := Tube.exists_reach hβ0 hβ1 hρ1 hρ0 hν hα hf₀ hT'
    (Real.log (lamperti β ![f₀, 0, 0]))
  obtain ⟨C, hC⟩ := Tube.exists_cost_le (β := β) (ν := ν) (α := α) (f₀ := f₀) hρ0 hT' hκ
  -- the scale of a level
  set a := (1 - β) / (ν ^ 2 * (1 - (-ρ) ^ 2) * T) with ha
  have ha0 : 0 < a := by positivity
  set m := max 1 Ξ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  refine ⟨(|C| + Real.log 2) * a ^ (4 / 3 : ℝ), m ^ 6 / a, fun k hk ↦ ?_⟩
  have hak : m ^ 6 ≤ a * k := by rwa [ge_iff_le, div_le_iff₀' ha0] at hk
  have hk0 : 0 < k := by
    have : 0 < a * k := (by positivity : 0 < m ^ 6).trans_le hak
    exact pos_of_mul_pos_right this ha0.le
  set ξ := (a * k) ^ (1 / 6 : ℝ) with hξ
  have hξ6 : ξ ^ 6 = a * k := by
    rw [hξ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hξ0 : 0 ≤ ξ := by positivity
  have hmξ : m ≤ ξ := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hξ0 ?_
    rwa [hξ6]
  have hξ1 : 1 ≤ ξ := hm1.trans hmξ
  have hξ8 : ξ ^ 8 = a ^ (4 / 3 : ℝ) * k ^ (4 / 3 : ℝ) := by
    rw [← Real.mul_rpow ha0.le hk0.le, hξ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  obtain ⟨hD, hreach⟩ := hΞ ξ ((le_max_right _ _).trans hmξ)
  have hak' : (1 - β) * k = ν ^ 2 * (1 - (-ρ) ^ 2) * T * ξ ^ 6 := by
    rw [hξ6, ha, ← mul_assoc, mul_div_cancel₀ _
      (by positivity : ν ^ 2 * (1 - (-ρ) ^ 2) * (T : ℝ) ≠ 0)]
  rw [← hak'] at hreach
  have hhalf := hD.half_le hF hZc' hreach
  have hcost := hC ξ hξ1 hD
  -- the exponent at this order
  have hex := exponent_eq (T := T) (l := a * k) (by nlinarith) hρ0 hβ0 hβ1 hν hT' hk0
    (by rw [ha, neg_sq]; ring)
  have hk32 := rpow_three_halves hk0.le
  have hs3 : √(ξ ^ 6) = ξ ^ 3 := by
    rw [show ξ ^ 6 = (ξ ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hrb : (1 - (-ρ) ^ 2) * Tube.centerConst β ρ
      = √(1 - (-ρ) ^ 2) * √(singularDrift β) := by
    rw [Tube.centerConst, Real.sqrt_div hb.le, mul_div_assoc', div_eq_iff (Real.sqrt_pos.2 hr).ne']
    linear_combination -√(singularDrift β) * Real.mul_self_sqrt hr.le
  have hmain : ν ^ 2 * T * ((1 - (-ρ) ^ 2) * ξ ^ 12 / 2
      + 2 * ((1 - (-ρ) ^ 2) * (-ρ * Tube.centerConst β ρ)) * ξ ^ 9)
      = leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ) := by
    rw [hk32, ← hex, ← neg_sq ρ, ← hξ6, hs3, hak',
      show (1 - (-ρ) ^ 2) * (-ρ * Tube.centerConst β ρ)
        = -ρ * ((1 - (-ρ) ^ 2) * Tube.centerConst β ρ) by ring, hrb]
    ring
  rw [hmain] at hcost
  set P := μ.real {ω | f₀ * Real.exp k < F T ω}
  have hP : 1 / 2 ≤ Real.exp (leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)
      + C * ξ ^ 8) * P := hhalf.trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcost) measureReal_nonneg
  have h2 : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [h2, ← div_le_iff₀' (Real.exp_pos _), ← Real.exp_sub] at hP
  refine (Real.exp_le_exp.2 ?_).trans hP
  have h3 : 1 ≤ ξ ^ 8 := one_le_pow₀ hξ1
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.log_nonneg one_le_two)
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ ξ ^ 8)
  have h6 : (|C| + Real.log 2) * a ^ (4 / 3 : ℝ) * k ^ (4 / 3 : ℝ)
      = |C| * ξ ^ 8 + Real.log 2 * ξ ^ 8 := by rw [hξ8]; ring
  rw [h6]
  linarith

end MathFinLib.SABR
