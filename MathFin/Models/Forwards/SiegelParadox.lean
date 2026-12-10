/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.Forwards.FxForwardParity

/-!
# Siegel's paradox: the reciprocal of a lognormal rate

If the terminal exchange rate `S_T` is lognormal under the domestic risk-neutral measure, the
reciprocal rate `1/S_T`, the price of a domestic unit in foreign currency, is lognormal with the
sign of the noise flipped and the drift `σ² − r`. Its mean is therefore not the reciprocal of the
forward: the forward in one currency is a martingale mean, but its reciprocal is not that of the
other, and the gap is the convexity correction `e^{σ²T}` (Jensen).

## Main results

* `inv_bsTerminal`: `1 / S_T(z)` is the terminal price of the model with spot `1/S_0`, rate
  `σ² − r` and driver `−z`.
* `integral_inv_bsTerminal`: `𝔼[1/S_T] = (1/S_0) e^{(σ² − r)T}`.
* `siegel_paradox`: `𝔼[S_T] · 𝔼[1/S_T] = e^{σ²T}`, and this exceeds `1`.
* `integral_inv_bsTerminal_eq_inv_mul`: `𝔼[1/S_T] = e^{σ²T} / 𝔼[S_T]`, the convexity correction
  to the reciprocal forward; `inv_integral_lt_integral_inv` is the strict Jensen gap.
* `integral_inv_bsTerminal_fx`: the same with the covered-interest-parity forward `fxForward`.

## References

* [Siegel, *Risk, interest rates and the forward exchange*][Siegel1972]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull]

## Tags

Siegel's paradox, reciprocal exchange rate, convexity correction, Jensen gap, lognormal,
foreign exchange, MSC 91G20, JEL F31
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory

/-- The reciprocal of the lognormal terminal price is the terminal price of the model with spot
`S_0⁻¹`, rate `σ² − r` and driver `−z`. -/
theorem inv_bsTerminal (S_0 r σ T z : ℝ) :
    (bsTerminal S_0 r σ T z)⁻¹ = bsTerminal S_0⁻¹ (σ ^ 2 - r) σ T (-z) := by
  rw [bsTerminal, bsTerminal, mul_inv, ← Real.exp_neg]
  exact congrArg _ (congrArg _ (by ring))

/-- **The mean of the reciprocal lognormal rate**: under `LognormalHyp`,
`𝔼[1/S_T] = (1/S_0) e^{(σ² − r)T}`, the forward of the model `inv_bsTerminal` with the driver
`−Z`, which is again a standard normal. -/
theorem integral_inv_bsTerminal {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 r σ T : ℝ} {Z : Ω → ℝ} (h : LognormalHyp Q S_0 r σ T Z) :
    ∫ ω, (bsTerminal S_0 r σ T (Z ω))⁻¹ ∂Q = S_0⁻¹ * Real.exp ((σ ^ 2 - r) * T) := by
  have hZ : HasLaw (fun ω ↦ -Z ω) (gaussianReal 0 1) Q :=
    HasLaw.comp ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩ h.Z_law
  simp only [inv_bsTerminal]
  exact expected_terminal_eq_forward ⟨inv_pos.2 h.S_0_pos, h.σ_pos, h.T_pos, hZ⟩

/-- **Siegel's paradox**: for a lognormal `S_T`, `𝔼[S_T] · 𝔼[1/S_T] = e^{σ²T}`, which is
strictly greater than `1`, whereas `1 · 1 = 1` would hold for a constant. -/
theorem siegel_paradox {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 r σ T : ℝ} {Z : Ω → ℝ} (h : LognormalHyp Q S_0 r σ T Z) :
    (∫ ω, bsTerminal S_0 r σ T (Z ω) ∂Q) * ∫ ω, (bsTerminal S_0 r σ T (Z ω))⁻¹ ∂Q =
        Real.exp (σ ^ 2 * T) ∧
      1 < Real.exp (σ ^ 2 * T) := by
  refine ⟨?_, ?_⟩
  · rw [expected_terminal_eq_forward h, integral_inv_bsTerminal h,
      mul_mul_mul_comm, mul_inv_cancel₀ h.S_0_pos.ne', one_mul, ← Real.exp_add]
    exact congrArg _ (by ring)
  · rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (mul_pos (pow_pos h.σ_pos 2) h.T_pos)

/-- **The convexity correction to the reciprocal forward**: `𝔼[1/S_T] = e^{σ²T} / 𝔼[S_T]`. -/
theorem integral_inv_bsTerminal_eq_inv_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 r σ T : ℝ} {Z : Ω → ℝ} (h : LognormalHyp Q S_0 r σ T Z) :
    ∫ ω, (bsTerminal S_0 r σ T (Z ω))⁻¹ ∂Q =
      (∫ ω, bsTerminal S_0 r σ T (Z ω) ∂Q)⁻¹ * Real.exp (σ ^ 2 * T) := by
  rw [← (siegel_paradox h).1, ← mul_assoc, inv_mul_cancel₀, one_mul]
  rw [expected_terminal_eq_forward h]
  exact (mul_pos h.S_0_pos (Real.exp_pos _)).ne'

/-- **The strict Jensen gap**: the reciprocal of the mean of `S_T` lies strictly below the mean
of `1/S_T`. -/
theorem inv_integral_lt_integral_inv {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 r σ T : ℝ} {Z : Ω → ℝ} (h : LognormalHyp Q S_0 r σ T Z) :
    (∫ ω, bsTerminal S_0 r σ T (Z ω) ∂Q)⁻¹ < ∫ ω, (bsTerminal S_0 r σ T (Z ω))⁻¹ ∂Q := by
  rw [integral_inv_bsTerminal_eq_inv_mul h, expected_terminal_eq_forward h]
  exact lt_mul_of_one_lt_right (inv_pos.2 (mul_pos h.S_0_pos (Real.exp_pos _)))
    (siegel_paradox h).2

/-- **Siegel's paradox for an exchange rate**: with domestic and foreign rates `r_d, r_f`, the
expected reciprocal rate under the domestic risk-neutral measure is `e^{σ²T}` times the reciprocal
of the covered-interest-parity forward `fxForward`. -/
theorem integral_inv_bsTerminal_fx {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S r_d r_f σ T : ℝ} {Z : Ω → ℝ}
    (h : LognormalHyp Q S (r_d - r_f) σ T Z) :
    ∫ ω, (bsTerminal S (r_d - r_f) σ T (Z ω))⁻¹ ∂Q =
      (fxForward S r_d r_f T)⁻¹ * Real.exp (σ ^ 2 * T) := by
  rw [integral_inv_bsTerminal_eq_inv_mul h, expected_terminal_eq_forward h, fxForward]

end MathFin
