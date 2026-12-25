/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: the leading term of the SABR tail as a proxy for a far digital

A desk models a forward rate by SABR, absorbed at zero, with negative correlation. It sells digital
calls: one unit is paid at `T` if the forward is above the strike `f₀ eᵏ`. Take the first term of
the tail expansion alone, `exp (-c₋ k²)` with `c₋ = (1 - β)² / (2 ν² T (1 - ρ²))`, as a proxy for a
far digital. It is a tail estimate, not a quoted price. By which factor does it exceed the model
price far from the money?

The factor has no bound, and no exponential in `k` bounds it: for every `c` the proxy is more than
`e ^ (c k)` times the model price once the strike is far enough (`leadingWing_exceeds`). The reason
is the next term. The logarithm of the factor is `c_{3/2} k ^ (3 / 2)` up to `O(k ^ (4 / 3))`
(`log_leadingWing_sub_log_price`), with `c_{3/2} = √(2 β) (1 - β) |ρ| / (ν (1 - ρ²) √T)`.

**Illustrative.** `β = 1 / 2`, `ρ = -1 / 2`, `ν = 1` and `T = 1` give `c₋ = 1 / 6` and
`c_{3/2} = 1 / 3` (`desk_coefficients`). The missing term alone is a factor between `1.39` and `1.4`
at `k = 1`, a strike of `2.7` times the forward, and between `14` and `15` at `k = 4`, a strike of
`55` times the forward (`missing_factor_one`, `missing_factor_four`). `desk_checked` states the
conclusion for a forward of 4% and an initial volatility parameter of `1 / 25` on a space that
carries the model.

## What the library supplies

* `MathFinLib.SABR.price_digitalCall_isBigO`: the price of the digital call for far strikes.
* `MathFinLib.SABR.price_digitalCall_eq`: the price is the probability that the forward is above the
  strike.
* `MathFinLib.SABR.exists_space_isAbsorbedSABR`: some probability space carries the model.

## Limits

The numbers at `k = 1` and `k = 4` are the size of one term of an expansion for `k → ∞`. They are
not bounds on the error of the proxy at these strikes: the constant in `O(k ^ (4 / 3))` is not
computed. Multiplying the proxy by `exp (-c_{3/2} k ^ (3 / 2))` removes this term, and what remains
may still grow. The numéraire is `1`, and the price is the expectation under the law of the model;
that the forward is a martingale under it is not proved.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Conjecture 8.1

## Tags

SABR model, digital call, far strikes, tail asymptotics, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open MathFinLib MathFinLib.Contracts MathFinLib.SABR MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

namespace MathFinLib.Examples.FarStrikeDigital

/-- The proxy for the digital call with strike `f₀ eᵏ`: the leading term of the tail alone. -/
noncomputable def leadingWing (β ν ρ T k : ℝ) : ℝ := Real.exp (-(leadingCoeff β ν ρ T * k ^ 2))

section Model

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}
  {hβ' : 0 ≤ β} {hρ : |ρ| ≤ 1}

/-- **The error of the proxy, in logarithms.** It is `c_{3/2} k ^ (3 / 2)` up to
`O(k ^ (4 / 3))`. -/
theorem log_leadingWing_sub_log_price (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ ≤ 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F)
    {M : Market Unit Ω} (hN : M.IsMoneyMarket 0) (hM : M.asset () T = F T) :
    (fun k : ℝ ↦ Real.log (leadingWing β ν ρ T k)
        - Real.log (M.price μ (digitalCall (f₀ * Real.exp k) T))
        - singularCoeff β ν ρ T * k ^ (3 / 2 : ℝ)) =O[atTop] fun k ↦ k ^ (4 / 3 : ℝ) := by
  refine (price_digitalCall_isBigO h hZc hZc' hβ hβ1 hρ1 hρ0 hν hα hf₀ hT hF hN hM).congr_left
    fun k ↦ ?_
  rw [leadingWing, Real.log_exp]
  ring

/-- **The proxy is too high by more than any exponential factor.** For every `c`, once the strike is
far enough, the proxy is more than `e ^ (c k)` times the model price. -/
theorem leadingWing_exceeds (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 < β) (hβ1 : β < 1) (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hν : 0 < ν) (hα : 0 < α)
    (hf₀ : 0 < f₀) (hT : 0 < T)
    (hF : IsAbsorbedSABR h hZc hβ' hρ ν α f₀ T F)
    {M : Market Unit Ω} (hN : M.IsMoneyMarket 0) (hM : M.asset () T = F T) (c : ℝ) :
    ∀ᶠ k in atTop, Real.exp (c * k) * M.price μ (digitalCall (f₀ * Real.exp k) T)
      < leadingWing β ν ρ T k := by
  have hs := singularCoeff_pos hβ hβ1 (by nlinarith) hρ0.ne hν (NNReal.coe_pos.2 hT)
  set s := singularCoeff β ν ρ T
  obtain ⟨C, hC⟩ :=
    (log_leadingWing_sub_log_price h hZc hZc' hβ hβ1 hρ1 hρ0.le hν hα hf₀ hT hF hN hM).bound
  -- the term of order `3 / 2` beats those of orders `4 / 3` and `1`
  have hlim : Tendsto (fun k : ℝ ↦ |C| * k ^ (-(1 / 6) : ℝ) + |c| * k ^ (-(1 / 2) : ℝ)) atTop
      (nhds (|C| * 0 + |c| * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).const_mul _).add
      ((tendsto_rpow_neg_atTop (by norm_num)).const_mul _)
  rw [mul_zero, mul_zero, add_zero] at hlim
  filter_upwards [hC, hlim.eventually_lt_const hs, eventually_gt_atTop 0] with k h1 h2 hk
  have h3 := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hk (3 / 2))
  rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hk, ← Real.rpow_add hk] at h3
  norm_num at h3
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)] at h1
  have h4 := (abs_le.1 h1).1
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hk.le (4 / 3))
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self c) hk.le
  rcases (price_digitalCall_eq hF hN hM (f₀ * Real.exp k) ▸ measureReal_nonneg :
    0 ≤ M.price μ (digitalCall (f₀ * Real.exp k) T)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact Real.exp_pos _
  · have hw : 0 < leadingWing β ν ρ T k := Real.exp_pos _
    rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) h0) hw,
      Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp]
    linarith

end Model

/-! ### The desk's numbers -/

/-- At `β = 1 / 2`, `ρ = -1 / 2`, `ν = 1` and `T = 1` the coefficients are `1 / 6` and `1 / 3`. -/
theorem desk_coefficients :
    leadingCoeff (1 / 2) 1 (-(1 / 2)) 1 = 1 / 6 ∧ singularCoeff (1 / 2) 1 (-(1 / 2)) 1 = 1 / 3 := by
  constructor
  · norm_num [leadingCoeff]
  · norm_num [singularCoeff, abs_of_neg]

/-- At `k = 1` the missing term is a factor between `1.39` and `1.4`. -/
theorem missing_factor_one : 1.39 < Real.exp (1 / 3 * (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
    Real.exp (1 / 3 * (1 : ℝ) ^ (3 / 2 : ℝ)) < 1.4 := by
  have h : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.one_rpow, mul_one]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le ?_
    rw [h]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [h]
    exact Real.exp_one_lt_d9.trans (by norm_num)

/-- At `k = 4` the missing term is a factor between `14` and `15`. -/
theorem missing_factor_four : 14 < Real.exp (1 / 3 * (4 : ℝ) ^ (3 / 2 : ℝ)) ∧
    Real.exp (1 / 3 * (4 : ℝ) ^ (3 / 2 : ℝ)) < 15 := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h : Real.exp (1 / 3 * 8) ^ 3 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  rw [h4]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le ?_
    rw [h]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [h]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num)

/-- **The conclusion for a forward of 4%.** Some space carries the model with `β = 1 / 2`,
`ρ = -1 / 2`, `ν = 1`, `T = 1`, `f₀ = α = 1 / 25`, and there, for each `c`, the proxy
`exp (-k² / 6)` exceeds the probability of `F_T > f₀ eᵏ` by more than the factor `e ^ (c k)` once
`k` is large enough. -/
theorem desk_checked :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 mΩ) (Z Z' F : ℝ≥0 → Ω → ℝ) (h : IsBrownianFamily ![Z, Z'] ℱ μ)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω),
      IsAbsorbedSABR h hZc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num [abs_of_neg] : |(-(1 / 2) : ℝ)| ≤ 1) 1 (1 / 25) (1 / 25) 1 F ∧
      ∀ c : ℝ, ∀ᶠ k in atTop, Real.exp (c * k) * μ.real {ω | 1 / 25 * Real.exp k < F 1 ω}
        < Real.exp (-(k ^ 2 / 6)) := by
  obtain ⟨Ω, mΩ, μ, hμ, ℱ, Z, Z', F, h, hZc, hZc', hF⟩ := exists_space_isAbsorbedSABR
    (β := 1 / 2) (ρ := -(1 / 2)) (f₀ := 1 / 25) (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg]) 1 (1 / 25) (by norm_num) 1
  refine ⟨Ω, mΩ, μ, hμ, ℱ, Z, Z', F, h, hZc, hF, fun c ↦ ?_⟩
  let M : Market Unit Ω :=
    { P := μ, 𝓕 := ℱ, asset := fun _ ↦ F, numeraire := fun _ _ ↦ 1
      numeraire_pos := fun _ _ ↦ one_pos
      asset_adapted := fun _ ↦ hF.adapted
      numeraire_adapted := fun _ ↦ stronglyMeasurable_const }
  have hN : M.IsMoneyMarket 0 := ⟨fun _ _ ↦ by simp [M]⟩
  have hq := leadingWing_exceeds h hZc hZc' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) one_pos hF hN rfl c
  filter_upwards [hq] with k hk
  rw [price_digitalCall_eq hF hN rfl, leadingWing, NNReal.coe_one,
    desk_coefficients.1] at hk
  convert hk using 2
  ring

end MathFinLib.Examples.FarStrikeDigital
