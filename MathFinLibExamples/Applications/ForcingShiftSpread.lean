/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What a permanent shift in the rate forcing does to a zero-coupon spread

A Hull–White short rate `dr = (θ(t) − κr) dt + σ dW` starts at `3%`, reverts at speed `κ = 0.2`,
has volatility `1%` and rising forcing `θ(t) = 0.006 + 0.001 t`. A second scenario adds
`0.002` to the forcing for ever, which raises the level the rate reverts to by `1%`. How far
apart are the two four-year zero-coupon yields one year from now, on the same driving noise?

The short rate at year one is higher by `0.002·B(1)`, where `B(τ) = (1 − e^{−κτ})/κ`
(`shortRate_shift`). The bond price formula then gives the price ratio
`exp(−0.002·((4 − B(4))/κ + B(4) B(1)))` almost surely (`bondPrice_shift`), so the yield spread
is deterministic. It is between `40` and `47` basis points, well short of the `100` basis points
by which the reversion level moved (`yieldSpread_bounds`).

## Scope

The parameters are illustrative. Each scenario is read under its own pricing measure, represented
on the same probability space and driven by the same Brownian motion. No calibration to a market
curve is made, and nothing is said about how likely the shift is.

## What the library supplies

* `MathFinLib.Contracts.bondPrice_hullWhite`: the zero-coupon bond price at a future date.
* `MathFinLib.HullWhite.shortRate` and `bondA`: the short rate and the affine coefficient.

## References

* [J. Hull and A. White, *Pricing interest-rate-derivative securities*][HullWhite1990]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3.1

## Tags

Hull–White model, zero-coupon spread, mean reversion, forcing shift, scenario analysis,
MSC 91G30, JEL E43, JEL G12
-/

@[expose] public section

namespace MathFinLib.Examples.ForcingShiftSpread

open MeasureTheory ProbabilityTheory Real MathFinLib MathFinLib.Contracts
open scoped NNReal

/-- The rising baseline forcing. -/
noncomputable def forcing (s : ℝ) : ℝ := 0.006 + 0.001 * s

/-- The forcing raised by `0.002` at every date. -/
noncomputable def shifted (s : ℝ) : ℝ := forcing s + 0.002

theorem continuous_forcing : Continuous forcing := by unfold forcing; fun_prop

theorem continuous_shifted : Continuous shifted := continuous_forcing.add continuous_const

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The shift of the short rate.** On every path the shifted scenario's short rate at `t` is the
baseline rate plus `0.002·B(t)`. -/
theorem shortRate_shift (hB : IsPreBrownianReal B μ) (t : ℝ≥0) (ω : Ω) :
    HullWhite.shortRate hB shifted 0.2 0.01 0.03 (by norm_num) t ω
      = HullWhite.shortRate hB forcing 0.2 0.01 0.03 (by norm_num) t ω
        + 0.002 * vasicekBondB 0.2 t := by
  have hexp : ∫ s in (0 : ℝ)..t, rexp (0.2 * s) = (rexp (0.2 * t) - 1) / 0.2 := by
    rw [intervalIntegral.integral_comp_mul_left (f := rexp) (by norm_num), integral_exp]
    simp [div_eq_inv_mul]
  have hint : Continuous fun s : ℝ ↦ rexp (0.2 * s) * forcing s := by
    unfold forcing; fun_prop
  have hsplit : ∫ s in (0 : ℝ)..t, rexp (0.2 * s) * shifted s
      = (∫ s in (0 : ℝ)..t, rexp (0.2 * s) * forcing s)
        + (rexp (0.2 * t) - 1) / 0.2 * 0.002 := by
    simp only [shifted, mul_add]
    rw [intervalIntegral.integral_add (hint.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const, hexp]
  have hinv : rexp (-(0.2 * t)) * rexp (0.2 * t) = 1 := by rw [← exp_add]; simp
  simp only [HullWhite.shortRate, HullWhite.deterministic, vasicekBondB, hsplit]
  linear_combination (0.002 / 0.2) * hinv

/-- The affine coefficient of the shifted forcing, seen from year one over four years. -/
theorem bondA_shift :
    HullWhite.bondA (fun s ↦ shifted (1 + s)) 0.01 0.2 4
      = HullWhite.bondA (fun s ↦ forcing (1 + s)) 0.01 0.2 4
        * rexp (-(0.002 * ((4 - vasicekBondB 0.2 4) / 0.2))) := by
  have hmass : ∫ s in (0 : ℝ)..4, vasicekBondB 0.2 (4 - s) = (4 - vasicekBondB 0.2 4) / 0.2 :=
    integral_vasicekIntegratedKernel 0.2 4 (by norm_num)
  have h1 : Continuous fun s : ℝ ↦ forcing (1 + s) * vasicekBondB 0.2 (4 - s) := by
    unfold forcing vasicekBondB; fun_prop
  have h2 : Continuous fun s : ℝ ↦ 0.002 * vasicekBondB 0.2 (4 - s) := by
    unfold vasicekBondB; fun_prop
  simp only [HullWhite.bondA, shifted, add_mul]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hmass, ← exp_add]
  congr 1
  ring

/-- The exponent separating the two bond prices. -/
noncomputable def priceExponent : ℝ :=
  0.002 * ((4 - vasicekBondB 0.2 4) / 0.2 + vasicekBondB 0.2 4 * vasicekBondB 0.2 1)

/-- The price at year one, in the scenario with forcing `θ`, of one unit paid at year five. -/
noncomputable def price (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (θ : ℝ → ℝ) : Ω → ℝ :=
  bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
    (shortRateDiscount (HullWhite.integratedRate hB θ 0.2 0.01 0.03 (by norm_num))) 1 5

/-- **The repricing**: almost surely the shifted scenario's bond is the baseline bond times
`exp(−0.002·((4 − B(4))/κ + B(4) B(1)))`. -/
theorem bondPrice_shift [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) :
    ∀ᵐ ω ∂μ, 0 < price μ hB hBm forcing ω ∧
      price μ hB hBm shifted ω = price μ hB hBm forcing ω * rexp (-priceExponent) := by
  filter_upwards [bondPrice_hullWhite hB hBm continuous_forcing 0.2 0.01 0.03 (by norm_num)
      (t := 1) (T := 5) (by norm_num),
    bondPrice_hullWhite hB hBm continuous_shifted 0.2 0.01 0.03 (by norm_num)
      (t := 1) (T := 5) (by norm_num)] with ω h₁ h₂
  have h4 : (((5 : ℝ≥0) - 1 : ℝ≥0) : ℝ) = 4 := by
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  rw [h4, NNReal.coe_one] at h₁ h₂
  simp only [price]
  rw [h₁, h₂]
  refine ⟨mul_pos (exp_pos _) (exp_pos _), ?_⟩
  rw [bondA_shift, shortRate_shift, priceExponent, NNReal.coe_one, mul_assoc, mul_assoc,
    ← exp_add, ← exp_add]
  congr 2
  ring

/-- A four-year spread between `40` and `47` basis points. -/
theorem priceExponent_bounds : 0.0040 < priceExponent / 4 ∧ priceExponent / 4 < 0.0047 := by
  have bound (x : ℝ) (hx : |x| ≤ 1) := abs_le.1 (exp_bound (n := 8) hx (by norm_num))
  have h₁ := bound (-0.2) (by norm_num [abs_of_neg])
  have h₄ := bound (-0.8) (by norm_num [abs_of_neg])
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h₁ h₄
  have e₁ : 0.8187 < rexp (-(1 / 5)) ∧ rexp (-(1 / 5)) < 0.8188 :=
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have e₄ : 0.4492 < rexp (-(4 / 5)) ∧ rexp (-(4 / 5)) < 0.4495 :=
    ⟨by linarith [h₄.1], by linarith [h₄.2]⟩
  have b₁ : vasicekBondB 0.2 1 = 5 * (1 - rexp (-(1 / 5))) := by
    rw [vasicekBondB]; norm_num; ring
  have b₄ : vasicekBondB 0.2 4 = 5 * (1 - rexp (-(4 / 5))) := by
    rw [vasicekBondB]; norm_num; ring
  have r₁ : 0.906 < vasicekBondB 0.2 1 ∧ vasicekBondB 0.2 1 < 0.9065 := by
    rw [b₁]; constructor <;> linarith [e₁.1, e₁.2]
  have r₄ : 2.75 < vasicekBondB 0.2 4 ∧ vasicekBondB 0.2 4 < 2.756 := by
    rw [b₄]; constructor <;> linarith [e₄.1, e₄.2]
  have lo : 2.75 * 0.906 < vasicekBondB 0.2 4 * vasicekBondB 0.2 1 :=
    mul_lt_mul'' r₄.1 r₁.1 (by norm_num) (by norm_num)
  have hi : vasicekBondB 0.2 4 * vasicekBondB 0.2 1 < 2.756 * 0.9065 :=
    mul_lt_mul'' r₄.2 r₁.2 (by linarith [r₄.1]) (by linarith [r₁.1])
  unfold priceExponent
  norm_num only at lo hi r₄ ⊢
  constructor <;> linarith only [lo, hi, r₄.1, r₄.2]

/-- **The spread**: almost surely the four-year yield at year one is higher in the shifted
scenario by between `40` and `47` basis points. -/
theorem yieldSpread_bounds [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) :
    ∀ᵐ ω ∂μ,
      let spread := -log (price μ hB hBm shifted ω) / 4 - -log (price μ hB hBm forcing ω) / 4
      0.0040 < spread ∧ spread < 0.0047 := by
  filter_upwards [bondPrice_shift hB hBm] with ω h
  have hs : -log (price μ hB hBm shifted ω) / 4 - -log (price μ hB hBm forcing ω) / 4
      = priceExponent / 4 := by
    rw [h.2, log_mul h.1.ne' (exp_pos _).ne', log_exp]
    ring
  simp only [hs]
  exact priceExponent_bounds

end MathFinLib.Examples.ForcingShiftSpread
