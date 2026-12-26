/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.StochVol.SABR.Model
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The fibre rate of absorbed SABR with nonpositive correlation

For the SABR forward `F` with exponent `β`, volatility of volatility `ν` and correlation `-p`, the
ratio `s = ν X / a` of the Lamperti coordinate `X = F ^ (1 - β) / (1 - β)` to the volatility `a` is
an autonomous diffusion. Cao and Huang use that the logarithmic radius
`log √(X² + 2 p X a / ν + (a / ν)²)` is Gaussian given the path of `s`, so that its exponential
moment of order `l` grows at the rate `ν² * fibreRate p b l s` with `b = β / (2 (1 - β))`. That is
not proved here. The library uses `fibreRate` only as the drift rate of `N ^ (l / 2)`, with `N` the
squared radius (`hasIto_radius`).

This file has the deterministic part of the upper bound on the right tail: a bound for the rate,
uniform in `s > 0`, with the term of order `l ^ (3 / 2)` that the singular drift produces, and the
value of the exponent `l n - ν² T * rate` at `l = n / (ν² (1 - p²) T)`, with the constants written
in terms of the log-moneyness `k`. The last section has the deterministic part of the lower bound:
the rate, its slope in `l` and the drift of the ratio in a tube of width `1 / q` around a moving
centre.

The reduction to this rate and the constants are those of Cao and Huang, Section 8.1. The reduction
of the generator is exact there; the localization in a tube and the constants are obtained by a
formal calculation.

## Main definitions

* `leadingCoeff`, `singularCoeff`: the constants of `k²` and `k ^ (3 / 2)` in the right tail.
* `fibreRate`: the growth rate of the moment of order `l` at the ratio `s`.
* `TubeParam`, `InTube`: the relations between order, width and centre, and a point of the tube.

## Main results

* `div_quadratic_le`: `(A - B / s) / (1 + 2 p s + s²) ≤ A + 4 p B - 2 √(2 p B) √A`.
* `fibreRate_le`: the explicit bound on the rate, uniform in `s`.
* `exponent_eq`: the two leading terms are `c₋ k²` and `c_{3/2} k^{3/2}`.
* `InTube.fibreRate_ge`: in the tube the rate is maximal up to an explicit error.
* `InTube.bump_drift_nonneg`: the drift of the bump is not below a multiple of the bump.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Section 8.1

## Tags

SABR model, tail asymptotics, supersolution, MSC 60J60, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.SABR

open MathFinLib.PowerDiffusion

/-- The coefficient `(1 - β)² / (2 ν² T (1 - ρ²))` of `k²` in `-log P(F_T > f₀ eᵏ)`, for `ρ ≤ 0`.
For `ρ > 0` the tail is heavier: the coefficient there is `(1 - β)² / (2 ν² T)` (Cao and Huang,
Theorem 1.1). -/
noncomputable def leadingCoeff (β ν ρ T : ℝ) : ℝ := (1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2))

/-- The coefficient `√(2 β) (1 - β) |ρ| / (ν (1 - ρ²) √T)` of `k ^ (3 / 2)` in
`-log P(F_T > f₀ eᵏ)`, for `ρ ≤ 0`. It vanishes for `ρ = 0`. -/
noncomputable def singularCoeff (β ν ρ T : ℝ) : ℝ :=
  √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √T)

theorem leadingCoeff_pos {β ν ρ T : ℝ} (hβ1 : β < 1) (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hT : 0 < T) :
    0 < leadingCoeff β ν ρ T := by
  have h1 : 0 < 1 - β := sub_pos.2 hβ1
  have h2 : 0 < 1 - ρ ^ 2 := sub_pos.2 hρ
  rw [leadingCoeff]
  positivity

theorem singularCoeff_pos {β ν ρ T : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hρ : ρ ^ 2 < 1) (hρ0 : ρ ≠ 0)
    (hν : 0 < ν) (hT : 0 < T) : 0 < singularCoeff β ν ρ T := by
  have h1 : 0 < 1 - β := sub_pos.2 hβ1
  have h2 : 0 < 1 - ρ ^ 2 := sub_pos.2 hρ
  have h3 : 0 < |ρ| := abs_pos.2 hρ0
  rw [singularCoeff]
  positivity

/-- The exponential growth rate, over `ν²`, of the moment of order `l` at the ratio `s`. -/
noncomputable def fibreRate (p b l s : ℝ) : ℝ :=
  ((1 - p ^ 2) * l ^ 2 / 2 - b * l - b * p * l / s) / (1 + 2 * p * s + s ^ 2)

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
  norm_num

/-- An upper bound, uniform in `s > 0`, for `(A - B / s) / (1 + 2 p s + s²)`, by completing the
square. -/
theorem div_quadratic_le {A B p s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) (hs : 0 < s) :
    (A - B / s) / (1 + 2 * p * s + s ^ 2) ≤ A + 4 * p * B - 2 * √(2 * p * B) * √A := by
  rcases hp.eq_or_lt with rfl | hp
  · have h : 0 ≤ B / s := div_nonneg hB hs.le
    rw [div_le_iff₀ (by positivity)]
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero]
    nlinarith [mul_nonneg hA (sq_nonneg s)]
  have hu : √A ^ 2 = A := Real.sq_sqrt hA
  have hv : √(2 * p * B) ^ 2 = 2 * p * B := Real.sq_sqrt (by positivity)
  set u := √A
  set v := √(2 * p * B)
  have hM : A + 4 * p * B - 2 * v * u = (u - v) ^ 2 + v ^ 2 := by linear_combination -hu - 2 * hv
  rw [hM, div_le_iff₀ (by positivity)]
  have key : 2 * p * s * (((u - v) ^ 2 + v ^ 2) * (1 + 2 * p * s) - (A - B / s))
      = ((u - v) * (2 * p * s) - v) ^ 2 + v ^ 2 * (2 * p * s) ^ 2 := by
    have : 2 * p * s * (B / s) = v ^ 2 := by rw [hv]; field_simp
    linear_combination this + 2 * p * s * hu
  have h1 : 0 ≤ ((u - v) ^ 2 + v ^ 2) * (1 + 2 * p * s) - (A - B / s) := by
    refine nonneg_of_mul_nonneg_right (a := 2 * p * s) ?_ (by positivity)
    rw [key]; positivity
  nlinarith [mul_nonneg (add_nonneg (sq_nonneg (u - v)) (sq_nonneg v)) (sq_nonneg s)]

/-- The rate is at most `r² l² / 2 - 2 p r √b l^{3/2}` up to an explicit error of order `l`, where
`r = √(1 - p²)`, uniformly in the ratio `s`. -/
theorem fibreRate_le {p b l s : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hb : 0 < b) (hs : 0 < s)
    (hl : 2 * b ≤ (1 - p ^ 2) * l) :
    fibreRate p b l s ≤ (1 - p ^ 2) * l ^ 2 / 2 - 2 * p * √(1 - p ^ 2) * √b * (l * √l)
      + (4 * p ^ 2 - 1) * b * l + 4 * p * b * √b * √l / √(1 - p ^ 2) := by
  have hr : 0 < 1 - p ^ 2 := by nlinarith
  have hl0 : 0 < l := by
    by_contra h
    nlinarith [mul_nonneg hr.le (neg_nonneg.2 (not_lt.1 h))]
  have hA : 0 ≤ (1 - p ^ 2) * l ^ 2 / 2 - b * l := by nlinarith
  refine (div_quadratic_le hA (by positivity : 0 ≤ b * p * l) hp hs).trans ?_
  set r := √(1 - p ^ 2)
  have hr2 : r ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hr.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hb2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hl2 : √l ^ 2 = l := Real.sq_sqrt hl0.le
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsl : 0 < √l := Real.sqrt_pos.2 hl0
  -- the lower bound `√(1 - x) ≥ 1 - x` in the form needed for the product of the two roots
  have hroot : p * r * √b * (l * √l) - 2 * p * b * √b * √l / r
      ≤ √(2 * p * (b * p * l)) * √((1 - p ^ 2) * l ^ 2 / 2 - b * l) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have e1 : p * r * √b * (l * √l) - 2 * p * b * √b * √l / r
        = p * √b * √l * ((r ^ 2 * l - 2 * b) / r) := by field_simp
    have e2 : 2 * p * (b * p * l) * ((1 - p ^ 2) * l ^ 2 / 2 - b * l)
        = p ^ 2 * b * l * (l * (r ^ 2 * l - 2 * b)) := by rw [hr2]; ring
    rw [e1, e2, mul_pow, mul_pow, mul_pow, hb2, hl2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0 : 0 ≤ r ^ 2 * l - 2 * b := by rw [hr2]; linarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg h0 hb.le]
  have e3 : 4 * p * b * √b * √l / r = 2 * (2 * p * b * √b * √l / r) := by ring
  rw [e3]
  nlinarith [hroot]

/-- **The two leading terms.** At `l = (1 - β) k / (ν² (1 - ρ²) T)` the exponent
`l (1 - β) k - ν² T K(l)`, with the two leading terms of `fibreRate_le` for `K(l)`, is
`c₋ k² + c_{3/2} k^{3/2}`. -/
theorem exponent_eq {β ν ρ T k l : ℝ} (hρ1 : ρ ^ 2 < 1) (hρ0 : ρ ≤ 0) (hβ : 0 < β) (hβ1 : β < 1)
    (hν : 0 < ν) (hT : 0 < T) (hk : 0 < k) (hl : l = (1 - β) * k / (ν ^ 2 * (1 - ρ ^ 2) * T)) :
    l * ((1 - β) * k) - ν ^ 2 * T * ((1 - ρ ^ 2) * l ^ 2 / 2
        - 2 * -ρ * √(1 - ρ ^ 2) * √(singularDrift β) * (l * √l))
      = leadingCoeff β ν ρ T * k ^ 2 + singularCoeff β ν ρ T * (k * √k) := by
  rw [leadingCoeff, singularCoeff, singularDrift, abs_of_nonpos hρ0]
  have hr : 0 < 1 - ρ ^ 2 := by linarith
  have hb1 : 0 < 1 - β := by linarith
  have hroots : √(1 - ρ ^ 2) * √(β / (2 * (1 - β))) * √l = √(2 * β) * √k / (2 * ν * √T) := by
    rw [← Real.sqrt_mul hr.le, ← Real.sqrt_mul (by positivity), hl]
    have : (1 - ρ ^ 2) * (β / (2 * (1 - β))) * ((1 - β) * k / (ν ^ 2 * (1 - ρ ^ 2) * T))
        = (2 * β) * k / ((2 * ν) ^ 2 * T) := by field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * β) k,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * ν) ^ 2) T,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ν)]
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have e : ν ^ 2 * T * (2 * -ρ * √(1 - ρ ^ 2) * √(β / (2 * (1 - β))) * (l * √l))
      = ν ^ 2 * T * (2 * -ρ * l * (√(2 * β) * √k / (2 * ν * √T))) := by rw [← hroots]; ring
  rw [mul_sub, e, hl]
  field_simp
  ring

/-! ### The rate in a narrow moving tube -/

noncomputable section Tube

/-- The relations between the order `l`, the inverse width `q` of the tube and its final centre
`s̄` (`sb`). They hold for large `l` when `q ≤ l` and `q / √l` is large. -/
structure TubeParam (p b s₀ l q sb : ℝ) : Prop where
  hp : 0 ≤ p
  hp1 : p < 1
  hb : 0 < b
  hsb : 0 < sb
  center : (1 - p ^ 2) * l * sb ^ 2 = b
  le_start : sb ≤ s₀
  one_le : 1 ≤ q
  le_order : q ≤ l
  two_le : 2 ≤ q * sb
  rate_nonneg : 2 * (l * (p * (1 - p ^ 2) * l * sb)) + b * l ≤ (1 - p ^ 2) * l ^ 2 / 2

/-- The ratio `s` is in the tube at the time `t` with `exp (-q t) = E`. -/
structure InTube (s₀ q sb E s : ℝ) : Prop where
  nonneg : 0 ≤ E
  le_one : E ≤ 1
  mem : |s - (sb + (s₀ - sb) * E)| ≤ 1 / q

variable {p b s₀ l q sb E s ν : ℝ}

namespace TubeParam

theorem q_pos (P : TubeParam p b s₀ l q sb) : 0 < q := by linarith [P.one_le]

theorem l_pos (P : TubeParam p b s₀ l q sb) : 0 < l := P.q_pos.trans_le P.le_order

theorem r_pos (P : TubeParam p b s₀ l q sb) : 0 < 1 - p ^ 2 := by nlinarith [P.hp, P.hp1]

theorem s₀_pos (P : TubeParam p b s₀ l q sb) : 0 < s₀ := P.hsb.trans_le P.le_start

private lemma width_le (P : TubeParam p b s₀ l q sb) : 1 / q ≤ sb / 2 := by
  rw [div_le_iff₀ P.q_pos]
  linarith [P.two_le]

end TubeParam

namespace InTube

theorem half_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) : sb / 2 ≤ s := by
  have h1 := (abs_le.1 h.mem).1
  nlinarith [P.width_le, mul_nonneg (sub_nonneg.2 P.le_start) h.nonneg]

theorem pos (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) : 0 < s := by
  linarith [h.half_le P, P.hsb]

private lemma sub_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    s - sb ≤ s₀ * E + 1 / q := by
  have h1 := (abs_le.1 h.mem).2
  nlinarith [mul_nonneg P.hsb.le h.nonneg]

private lemma neg_width_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    -(1 / q) ≤ s - sb := by
  have h1 := (abs_le.1 h.mem).1
  nlinarith [mul_nonneg (sub_nonneg.2 P.le_start) h.nonneg]

private lemma abs_sub_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    |s - sb| ≤ s₀ * E + 1 / q :=
  abs_le.2 ⟨by linarith [h.neg_width_le P, mul_nonneg P.s₀_pos.le h.nonneg], h.sub_le P⟩

theorem le_three_mul_start (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    s ≤ 3 * s₀ := by
  have h1 := (abs_le.1 h.mem).2
  nlinarith [P.width_le, P.le_start, P.hsb,
    mul_nonneg (sub_nonneg.2 P.le_start) (sub_nonneg.2 h.le_one)]

/-- In the tube `l s²` is bounded once the centre has moved. -/
private lemma mul_sq_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    l * s ^ 2 ≤ 8 * b / (1 - p ^ 2) + 2 * s₀ ^ 2 * (l * E) := by
  have h1 : s ≤ 2 * sb + s₀ * E := by linarith [h.sub_le P, P.width_le, P.hsb]
  have h2 : s ^ 2 ≤ 8 * sb ^ 2 + 2 * s₀ ^ 2 * E := by
    have h3 : s ^ 2 ≤ (2 * sb + s₀ * E) ^ 2 := pow_le_pow_left₀ (h.pos P).le h1 2
    have h4 : E ^ 2 ≤ E := by nlinarith [h.nonneg, h.le_one]
    nlinarith [sq_nonneg (2 * sb - s₀ * E), mul_le_mul_of_nonneg_left h4 (sq_nonneg s₀)]
  have h5 : l * sb ^ 2 = b / (1 - p ^ 2) := by
    rw [eq_div_iff P.r_pos.ne', ← P.center]
    ring
  calc l * s ^ 2 ≤ l * (8 * sb ^ 2 + 2 * s₀ ^ 2 * E) := mul_le_mul_of_nonneg_left h2 P.l_pos.le
    _ = 8 * (l * sb ^ 2) + 2 * s₀ ^ 2 * (l * E) := by ring
    _ = _ := by rw [h5]; ring

private lemma sq_div_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    (s - sb) ^ 2 / s ≤ s₀ * E + 1 / q := by
  have hs := h.pos P
  have h0 : 0 ≤ s₀ * E := mul_nonneg P.s₀_pos.le h.nonneg
  have hq : 0 < 1 / q := one_div_pos.2 P.q_pos
  rw [div_le_iff₀ hs]
  rcases le_total 0 (s - sb) with hd | hd
  · nlinarith [h.sub_le P, P.hsb]
  · nlinarith [h.neg_width_le P, h.half_le P, P.width_le]

/-- **The rate in the tube.** It is at least `(1 - p²) l² / 2 - 2 H₀` with `H₀ = p (1 - p²) l² s̄`,
the order of the supremum, up to an error that is small once the centre has moved. -/
theorem fibreRate_ge (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    (1 - p ^ 2) * l ^ 2 / 2 - 2 * (l * (p * (1 - p ^ 2) * l * sb))
      - (5 * b + 1 + s₀ + s₀ ^ 2) * (l + l ^ 2 / q + l ^ 2 * E) ≤ fibreRate p b l s := by
  have hs := h.pos P
  have hl := P.l_pos
  have hr := P.r_pos
  have hp := P.hp
  have hr1 : 1 - p ^ 2 ≤ 1 := by nlinarith
  have hb := P.hb
  have hH : 0 ≤ p * (1 - p ^ 2) * l * sb := by have := P.hsb; positivity
  set z := 2 * p * s + s ^ 2 with hz
  have hz0 : 0 ≤ z := by positivity
  set N := (1 - p ^ 2) * l ^ 2 / 2 - b * l - b * p * l / s with hN
  -- the numerator is nonnegative
  have hbs : b * p * l / s ≤ 2 * (l * (p * (1 - p ^ 2) * l * sb)) := by
    rw [div_le_iff₀ hs, ← P.center]
    nlinarith [mul_le_mul_of_nonneg_left (h.half_le P)
      (by have := P.hsb; positivity : 0 ≤ 2 * (l * (p * (1 - p ^ 2) * l * sb)))]
  have hN0 : 0 ≤ N := by linarith [P.rate_nonneg]
  have h1 : N * (1 - z) ≤ fibreRate p b l s := by
    rw [fibreRate, show 1 + 2 * p * s + s ^ 2 = 1 + z by ring, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hN0 (sq_nonneg z)]
  have h2 : (1 - p ^ 2) * l ^ 2 / 2 - b * l - b * p * l / s - (1 - p ^ 2) * l ^ 2 / 2 * z
      ≤ N * (1 - z) := by
    have : 0 ≤ (b * l + b * p * l / s) * z := by positivity
    rw [hN]
    linarith
  -- the completed square
  have h3 : b * p * l / s + (1 - p ^ 2) * l ^ 2 / 2 * z
      = 2 * (l * (p * (1 - p ^ 2) * l * sb)) + p * (1 - p ^ 2) * l ^ 2 * ((s - sb) ^ 2 / s)
        + (1 - p ^ 2) / 2 * l * (l * s ^ 2) := by
    rw [hz, ← P.center]
    field_simp
    ring
  have h4 : p * (1 - p ^ 2) * l ^ 2 * ((s - sb) ^ 2 / s) ≤ l ^ 2 * (s₀ * E + 1 / q) := by
    have h5 : p * (1 - p ^ 2) ≤ 1 := by nlinarith [P.hp1]
    have h6 : 0 ≤ (s - sb) ^ 2 / s := by positivity
    calc p * (1 - p ^ 2) * l ^ 2 * ((s - sb) ^ 2 / s)
        ≤ 1 * l ^ 2 * ((s - sb) ^ 2 / s) := by gcongr
      _ ≤ 1 * l ^ 2 * (s₀ * E + 1 / q) := by gcongr; exact h.sq_div_le P
      _ = _ := by ring
  have h5 : (1 - p ^ 2) / 2 * l * (l * s ^ 2) ≤ 4 * b * l + s₀ ^ 2 * (l ^ 2 * E) := by
    calc (1 - p ^ 2) / 2 * l * (l * s ^ 2)
        ≤ (1 - p ^ 2) / 2 * l * (8 * b / (1 - p ^ 2) + 2 * s₀ ^ 2 * (l * E)) := by
          gcongr; exact h.mul_sq_le P
      _ = 4 * b * l + (1 - p ^ 2) * (s₀ ^ 2 * (l ^ 2 * E)) := by field_simp; ring
      _ ≤ 4 * b * l + 1 * (s₀ ^ 2 * (l ^ 2 * E)) := by
          have := h.nonneg
          gcongr
      _ = _ := by ring
  have h6 : 0 ≤ l ^ 2 * E := mul_nonneg (sq_nonneg l) h.nonneg
  have h7 : 0 < l ^ 2 / q := div_pos (by positivity) P.q_pos
  have h8 : l ^ 2 * (s₀ * E + 1 / q) = s₀ * (l ^ 2 * E) + l ^ 2 / q := by ring
  have hs₀ := P.s₀_pos
  have e : (5 * b + 1 + s₀ + s₀ ^ 2) * (l + l ^ 2 / q + l ^ 2 * E)
      = (5 * b * l + l ^ 2 / q + s₀ * (l ^ 2 * E) + s₀ ^ 2 * (l ^ 2 * E))
        + ((1 + s₀ + s₀ ^ 2) * l + (5 * b + s₀ + s₀ ^ 2) * (l ^ 2 / q)
          + (5 * b + 1) * (l ^ 2 * E)) := by ring
  have h9 : 0 ≤ (1 + s₀ + s₀ ^ 2) * l + (5 * b + s₀ + s₀ ^ 2) * (l ^ 2 / q)
      + (5 * b + 1) * (l ^ 2 * E) := by positivity
  rw [e]
  linarith

/-- The constant of `abs_slope_sub_le`. -/
def slopeConst (p b s₀ : ℝ) : ℝ :=
  4 + (4 * s₀ + 2 * s₀ ^ 2 + (2 + 3 * s₀) ^ 2 * (2 + b) * (2 * s₀ ^ 2))
    + ((1 + b) * (1 + 3 * s₀ * (2 + 3 * s₀)) + 8 * b / (1 - p ^ 2) + b * (2 + 3 * s₀)
      + (2 + 3 * s₀) ^ 2 * ((2 + b) * (8 * b / (1 - p ^ 2)) + 3 * b * s₀))

theorem slopeConst_nonneg (hb : 0 ≤ b) (hs₀ : 0 ≤ s₀) (hr : 0 < 1 - p ^ 2) :
    0 ≤ slopeConst p b s₀ := by
  rw [slopeConst]
  positivity

/-- **The slope of the rate in the order `l`.** The value `(1 - p²) l - 3 g₀` with
`g₀ = p (1 - p²) l s̄` is the same for the whole tube up to the error. -/
theorem abs_slope_sub_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) {κ : ℝ}
    (hκ : |κ| ≤ 1 + b) :
    |((1 - p ^ 2) * l + κ - b * p / s) / (1 + 2 * p * s + s ^ 2)
      - ((1 - p ^ 2) * l - 3 * (p * (1 - p ^ 2) * l * sb))|
      ≤ slopeConst p b s₀ * (1 + l / q + l * E) := by
  have hs := h.pos P
  have hl := P.l_pos
  have hl1 : 1 ≤ l := P.one_le.trans P.le_order
  have hr := P.r_pos
  have hp := P.hp
  have hp1 := P.hp1
  have hr1 : 1 - p ^ 2 ≤ 1 := by nlinarith
  have hb := P.hb
  have hsb := P.hsb
  have hs₀ := P.s₀_pos
  have hq := P.q_pos
  have hE := h.nonneg
  have hs3 := h.le_three_mul_start P
  set c := 2 + 3 * s₀ with hc
  set z := 2 * p * s + s ^ 2 with hz
  set B := 8 * b / (1 - p ^ 2) with hB
  have hB0 : 0 < B := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hzs : z ≤ s * c := by rw [hz, hc]; nlinarith
  have hls := h.mul_sq_le P
  set Y := B + 2 * s₀ ^ 2 * (l * E) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hs2 : s ^ 2 ≤ Y := (le_mul_of_one_le_left (sq_nonneg s) hl1).trans hls
  set n := (1 - p ^ 2) * l + κ - b * p / s with hn
  have hbs : b * p / s ≤ b / s := by gcongr; nlinarith
  have hbs0 : 0 ≤ b * p / s := by positivity
  have hn1 : |n| ≤ l + (1 + b) + b / s := by
    have := abs_le.1 hκ
    rw [hn, abs_le]
    constructor <;> nlinarith [mul_pos hr hl]
  -- the quadratic remainder of `1 / (1 + z)`
  have e1 : n / (1 + 2 * p * s + s ^ 2) = n - n * z + n * z ^ 2 / (1 + z) := by
    rw [show 1 + 2 * p * s + s ^ 2 = 1 + z by ring]
    field_simp
    ring
  have t1 : |n * z ^ 2 / (1 + z)| ≤ c ^ 2 * ((2 + b) * Y + 3 * b * s₀) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_pos (by positivity : 0 < 1 + z)]
    calc |n| * z ^ 2 / (1 + z) ≤ |n| * z ^ 2 := div_le_self (by positivity) (by linarith)
      _ ≤ (l + (1 + b) + b / s) * (s * c) ^ 2 := by gcongr
      _ = c ^ 2 * (l * s ^ 2 + (1 + b) * s ^ 2 + b * s) := by field_simp
      _ ≤ c ^ 2 * (Y + (1 + b) * Y + b * (3 * s₀)) := by gcongr
      _ = _ := by ring
  -- the main terms
  have hg : 3 * (p * (1 - p ^ 2) * l * sb) - b * p / s - 2 * p * (1 - p ^ 2) * l * s
      = (b * p / (s * sb) - 2 * p * (1 - p ^ 2) * l) * (s - sb) := by
    rw [← P.center]
    field_simp
    ring
  have t2 : |3 * (p * (1 - p ^ 2) * l * sb) - b * p / s - 2 * p * (1 - p ^ 2) * l * s|
      ≤ 4 * l * (s₀ * E + 1 / q) := by
    rw [hg, abs_mul]
    refine mul_le_mul ?_ (h.abs_sub_le P) (abs_nonneg _) (mul_nonneg zero_le_four hl.le)
    have h1 : b * p / (s * sb) ≤ 2 * l := by
      rw [div_le_iff₀ (by positivity), ← P.center]
      have h2 := mul_le_mul_of_nonneg_left (h.half_le P) (by positivity : 0 ≤ 2 * l * sb)
      have h3 : (1 - p ^ 2) * p ≤ 1 := by nlinarith only [hp1, hp, hr1]
      linarith only [h2, mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ l * sb ^ 2)]
    have h4 : 0 ≤ b * p / (s * sb) := by positivity
    have h5 : p * (1 - p ^ 2) * l ≤ l :=
      mul_le_of_le_one_left hl.le (by nlinarith only [hp1, hr, hr1])
    have h6 : 0 ≤ p * (1 - p ^ 2) * l := mul_nonneg (mul_nonneg hp hr.le) hl.le
    clear_value n z Y B c
    rw [abs_le]
    constructor <;> linarith only [h1, h4, h5, h6]
  have t3 : |κ * (1 - z)| ≤ (1 + b) * (1 + 3 * s₀ * c) := by
    rw [abs_mul]
    refine mul_le_mul hκ ?_ (abs_nonneg _) (by positivity)
    have h1 : z ≤ 3 * s₀ * c := hzs.trans (mul_le_mul_of_nonneg_right hs3 (by positivity))
    rw [abs_le]
    constructor <;> linarith only [h1, hz0]
  have t4 : (1 - p ^ 2) * (l * s ^ 2) ≤ Y := by
    have h1 := mul_nonneg hl.le (sq_nonneg s)
    nlinarith only [h1, hls, hr1]
  have t5 : b * p * (2 * p + s) ≤ b * c := by
    have : p * (2 * p + s) ≤ c := by rw [hc]; nlinarith only [hp, hp1, hs, hs3]
    calc b * p * (2 * p + s) = b * (p * (2 * p + s)) := by ring
      _ ≤ b * c := by gcongr
  have t5' : 0 ≤ b * p * (2 * p + s) := by positivity
  have t4' : 0 ≤ (1 - p ^ 2) * (l * s ^ 2) := by positivity
  have e2 : n / (1 + 2 * p * s + s ^ 2) - ((1 - p ^ 2) * l - 3 * (p * (1 - p ^ 2) * l * sb))
      = (3 * (p * (1 - p ^ 2) * l * sb) - b * p / s - 2 * p * (1 - p ^ 2) * l * s)
        + κ * (1 - z) - (1 - p ^ 2) * (l * s ^ 2) + b * p * (2 * p + s)
        + n * z ^ 2 / (1 + z) := by
    rw [e1]
    have : b * p / s * z = b * p * (2 * p + s) := by rw [hz]; field_simp
    rw [hn]
    linear_combination this
  have hfin : |n / (1 + 2 * p * s + s ^ 2)
      - ((1 - p ^ 2) * l - 3 * (p * (1 - p ^ 2) * l * sb))|
      ≤ 4 * l * (s₀ * E + 1 / q) + (1 + b) * (1 + 3 * s₀ * c) + Y + b * c
        + c ^ 2 * ((2 + b) * Y + 3 * b * s₀) := by
    rw [e2]
    have a1 := abs_le.1 t1
    have a2 := abs_le.1 t2
    have a3 := abs_le.1 t3
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, t4, t4', t5, t5', hY0]
  refine hfin.trans ?_
  -- collect the coefficients of `1`, `l / q` and `l E`
  set c₁ := 4 * s₀ + 2 * s₀ ^ 2 + c ^ 2 * (2 + b) * (2 * s₀ ^ 2) with hc₁
  set c₂ := (1 + b) * (1 + 3 * s₀ * c) + B + b * c + c ^ 2 * ((2 + b) * B + 3 * b * s₀) with hc₂
  have hc0 : 0 < c := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hlE : 0 ≤ l * E := by positivity
  have hlq : 0 ≤ l / q := by positivity
  have e3 : 4 * l * (s₀ * E + 1 / q) + (1 + b) * (1 + 3 * s₀ * c) + Y + b * c
        + c ^ 2 * ((2 + b) * Y + 3 * b * s₀) = 4 * (l / q) + c₁ * (l * E) + c₂ := by
    rw [hY, hc₁, hc₂]
    ring
  have e4 : slopeConst p b s₀ = 4 + c₁ + c₂ := rfl
  rw [e3, e4]
  linarith only [mul_nonneg hc₁0 hlq, mul_nonneg hc₂0 hlq, mul_nonneg hc₂0 hlE, hlE, hc₁0]

/-- The constant of the drift of `s - c` in the tube. -/
def driftConst (b s₀ ν : ℝ) : ℝ := ν ^ 2 * (3 * s₀ + 1 + b) + s₀

/-- The constant of the cost `K₃ q²` of keeping the ratio in the tube. -/
def tubeConst (b s₀ ν : ℝ) : ℝ :=
  4 * driftConst b s₀ ν ^ 2 / ν ^ 2 + 8 * driftConst b s₀ ν + 8 * ν ^ 2 * (1 + 3 * s₀) ^ 2

/-- The drift of the distance of the ratio from the centre is at most of order `q`. -/
private lemma abs_drift_le (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) :
    |ν ^ 2 * (s + p - b / s) + q * ((s₀ - sb) * E)| ≤ driftConst b s₀ ν * q := by
  have hs := h.pos P
  have hq := P.one_le
  have hs₀ := P.s₀_pos
  have hb := P.hb
  have h1 : b / s ≤ b * q := by
    rw [div_le_iff₀ hs]
    have : 1 ≤ q * s := by nlinarith [h.half_le P, P.two_le]
    nlinarith
  have h0 : 0 ≤ b / s := by positivity
  have h2 : 0 ≤ (s₀ - sb) * E := mul_nonneg (sub_nonneg.2 P.le_start) h.nonneg
  have h3 : (s₀ - sb) * E ≤ s₀ := by
    nlinarith [h.le_one, P.hsb, mul_nonneg (sub_nonneg.2 P.le_start) (sub_nonneg.2 h.le_one)]
  have h4 : |s + p - b / s| ≤ (3 * s₀ + 1 + b) * q := by
    have := h.le_three_mul_start P
    have := P.hp1
    have := P.hp
    rw [abs_le]
    constructor <;> nlinarith
  calc |ν ^ 2 * (s + p - b / s) + q * ((s₀ - sb) * E)|
      ≤ |ν ^ 2 * (s + p - b / s)| + |q * ((s₀ - sb) * E)| := abs_add_le _ _
    _ ≤ ν ^ 2 * ((3 * s₀ + 1 + b) * q) + q * s₀ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_nonneg (by positivity :
          0 ≤ q * ((s₀ - sb) * E))]
        gcongr
    _ = _ := by rw [driftConst]; ring

/-- **The bump is a subsolution at the cost `K₃ q²`.** For `x = q (s - c)`, `|x| ≤ 1`, the drift of
`(1 - x²)²` plus `K₃ q² (1 - x²)²` is nonnegative. -/
theorem bump_drift_nonneg (P : TubeParam p b s₀ l q sb) (h : InTube s₀ q sb E s) (hν : 0 < ν)
    {x : ℝ} (hx : x ^ 2 ≤ 1) :
    0 ≤ -4 * x * (1 - x ^ 2) * (q * (ν ^ 2 * (s + p - b / s) + q * ((s₀ - sb) * E)))
      + (12 * x ^ 2 - 4) / 2 * (q ^ 2 * (ν ^ 2 * (1 + 2 * p * s + s ^ 2)))
      + tubeConst b s₀ ν * q ^ 2 * (1 - x ^ 2) ^ 2 := by
  have hs := h.pos P
  have hq := P.q_pos
  have hp := P.hp
  have hs₀ := P.s₀_pos
  have hb := P.hb
  set δ := ν ^ 2 * (s + p - b / s) + q * ((s₀ - sb) * E) with hδ
  set K := driftConst b s₀ ν with hK
  have hK0 : 0 < K := by rw [hK, driftConst]; positivity
  have hd : |δ| ≤ K * q := h.abs_drift_le P
  set Q := 1 + 2 * p * s + s ^ 2 with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith [mul_nonneg hp hs.le, sq_nonneg s]
  have hQm : Q ≤ (1 + 3 * s₀) ^ 2 := by
    have h1 := h.le_three_mul_start P
    have h2 : Q ≤ (1 + s) ^ 2 := by rw [hQ]; nlinarith [P.hp1]
    exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  set y := 1 - x ^ 2 with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hy1 : y ≤ 1 := by rw [hy]; linarith [sq_nonneg x]
  have hx1 : |x| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
  -- the first-order term
  have h1 : -(4 * y * (K * q ^ 2)) ≤ -4 * x * y * (q * δ) := by
    have h2 : |x * δ| ≤ K * q := by
      rw [abs_mul]
      calc |x| * |δ| ≤ 1 * (K * q) := by gcongr
        _ = _ := one_mul _
    have h3 := (abs_le.1 h2).2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * y * q)
    nlinarith
  have e : (12 * x ^ 2 - 4) / 2 = 4 - 6 * y := by rw [hy]; ring
  rw [e]
  have hT : tubeConst b s₀ ν = 4 * K ^ 2 / ν ^ 2 + 8 * K + 8 * ν ^ 2 * (1 + 3 * s₀) ^ 2 := rfl
  have hν2 : 0 < ν ^ 2 := by positivity
  rcases le_total y (1 / 2) with hle | hge
  · -- near the edge the second derivative is positive
    have h2 : q ^ 2 * ν ^ 2 ≤ (4 - 6 * y) * (q ^ 2 * (ν ^ 2 * Q)) := by
      have : 1 ≤ (4 - 6 * y) * Q := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q ^ 2 * ν ^ 2)]
    have h3 : 4 * K ^ 2 / ν ^ 2 * q ^ 2 * y ^ 2 ≤ tubeConst b s₀ ν * q ^ 2 * y ^ 2 := by
      rw [hT]
      gcongr
      have : 0 ≤ 8 * K + 8 * ν ^ 2 * (1 + 3 * s₀) ^ 2 := by positivity
      linarith
    have h4 : 0 ≤ q ^ 2 * (2 * K * y / ν - ν) ^ 2 := by positivity
    have h5 : q ^ 2 * (2 * K * y / ν - ν) ^ 2
        = 4 * K ^ 2 / ν ^ 2 * q ^ 2 * y ^ 2 - 4 * y * (K * q ^ 2) + q ^ 2 * ν ^ 2 := by
      field_simp
      ring
    linarith
  · -- in the middle the bump is bounded below
    have h2 : -(2 * (q ^ 2 * (ν ^ 2 * (1 + 3 * s₀) ^ 2)))
        ≤ (4 - 6 * y) * (q ^ 2 * (ν ^ 2 * Q)) := by
      have h3 : q ^ 2 * (ν ^ 2 * Q) ≤ q ^ 2 * (ν ^ 2 * (1 + 3 * s₀) ^ 2) := by gcongr
      have h4 : 0 ≤ q ^ 2 * (ν ^ 2 * Q) := by positivity
      have h5 := mul_nonneg h4 (by linarith only [hy1] : 0 ≤ 6 - 6 * y)
      linarith only [h3, h5]
    have h3 : (8 * K + 8 * ν ^ 2 * (1 + 3 * s₀) ^ 2) * q ^ 2 * y ^ 2
        ≤ tubeConst b s₀ ν * q ^ 2 * y ^ 2 := by
      rw [hT]
      gcongr
      have : 0 ≤ 4 * K ^ 2 / ν ^ 2 := by positivity
      linarith
    have h4 : 1 / 4 ≤ y ^ 2 := by nlinarith only [hge]
    have h5 : y / 2 ≤ y ^ 2 := by nlinarith only [hge]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 8 * K * q ^ 2)
    have h7 := mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ 8 * ν ^ 2 * (1 + 3 * s₀) ^ 2 * q ^ 2)
    linarith only [h1, h2, h3, h6, h7]

end InTube
end Tube

end MathFinLib.SABR
