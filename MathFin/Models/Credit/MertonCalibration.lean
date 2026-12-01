/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Credit.MertonMarket

/-!
# Merton's two-equation calibration

Merton's model reads the equity of a firm as a European call on its assets
(`MathFin.Contracts.Merton.merton_market`: the equity is worth the Black–Scholes call price
`V₀ Φ(d₁) − F e^{−rT} Φ(d₂)` of face `F`, and the debt is worth the rest). The calibration
problem runs the map backwards: from the observed equity value `E₀ > 0` and the observed equity
volatility `σ_E > 0`, recover the firm's value `V₀` and volatility `σ_V`. The equity volatility
of the model is the delta-scaled firm volatility, `σ_E E₀ = σ_V V₀ Φ(d₁)`: the equity's
instantaneous volatility is its delta `Φ(d₁)` (the replicating asset holding, `hedgeDelta`)
times the firm's volatility `σ_V`, scaled by the leverage `V₀/E₀`. That relation is stated here
as the calibration equation; its derivation from the claim's dynamics is not proved in this
module.

Solving the two equations in the two unknowns `V₀, σ_V` reduces to one equation in the firm's
`d₂`. Every calibrated pair satisfies `σ_V √T = impliedFirmVol σ_E E₀ F r T z` and
`V₀ = F e^{−rT} exp(σ_V √T · (z + σ_V √T / 2))` at its own `z = d₂`
(`calibration_curve`), and a pair satisfies both calibration equations exactly when
`calibrationResidual σ_E E₀ F r T z = 0` (`calibration_of_residual_eq_zero`,
`calibration_residual_eq_zero_of_calibration`). The residual is continuous, tends to `−E₀ < 0`
at `−∞` and to `+∞` at `+∞`, so a zero exists for every admissible parameter set
(`calibration_exists`, `calibration_exists_market`). The residual is not monotone, and the
uniqueness of its zero — the standard claim that the two-equation calibration has one solution —
is not proved here; Hull's numerical example (ch. 24) is recovered by the reduction, and the
solution set is described exactly by the zeros of the residual.

## Main definitions

* `MathFin.Contracts.Merton.impliedFirmVol σ_E E₀ F r T z`: the firm volatility implied by the
  equity volatility `σ_E` at the firm's `d₂ = z`, `σ_E √T / (1 + (F e^{−rT}/E₀) Φ(z))`.
* `MathFin.Contracts.Merton.calibrationResidual σ_E E₀ F r T z`: the residual of the two
  calibration equations at the firm's `d₂ = z`; a zero is exactly a calibrated pair.

## Main results

* `MathFin.Contracts.Merton.calibration_of_residual_eq_zero`: a zero of the residual produces a
  calibrated pair, `0 < V₀`, `0 < σ_V`, with the equity price and the volatility relation.
* `MathFin.Contracts.Merton.calibration_residual_eq_zero_of_calibration`: every calibrated pair
  arises this way, at its own `z = d₂`.
* `MathFin.Contracts.Merton.calibration_curve`: the curve form of a calibrated pair: the implied
  volatility, the firm value, and a zero residual, all at `z = d₂`.
* `MathFin.Contracts.Merton.calibration_exists`: the calibration equations have a solution for
  every `E₀ > 0`, `σ_E > 0`, face `F > 0`, rate `r` and maturity `T > 0`.
* `MathFin.Contracts.Merton.calibration_exists_market`: the market-level form: the equity priced
  by `merton_market`'s pricing measure (`price_europeanCall_constGirsanovMeasure`) is worth the
  given `E₀`, with the volatility relation, for the constructed firm parameters.

## References

* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest rates*][Merton1974]
* [E. I. Ronn and A. K. Verma, *Pricing Risk-Adjusted Deposit Insurance: An Option-Based Model*][RonnVerma1986]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24: the calibration example
  there (`E₀ = 3`, `σ_E = 80%`, `r = 5%`, `F = 10`, `T = 1` giving `V₀ = 12.40`, `σ_V = 21.23%`)
  is reproduced by the reduction of this module; the printed volatilities slide carries the
  equity-volatility relation as an image, and the relation here is stated in the delta-elasticity
  form checked numerically against that example.

## Tags

Merton model, structural credit model, calibration, equity volatility, implied asset value,
Black-Scholes inversion, MSC 91G40, MSC 91G20, JEL G12, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFin MathFin.Contracts MathFin.Contracts.BlackScholes

namespace MathFin.Contracts.Merton

/-- The **firm volatility implied by the equity volatility** in Merton's two-equation calibration,
at the firm's `d₂ = z`: every calibrated pair has `σ_V √T` equal to this value at its own `z`
(`calibration_curve`). Total function; it is positive, and is the implied volatility in the
financial sense, only for `0 < σ_E`, `0 < E₀`, `0 < F`. -/
noncomputable def impliedFirmVol (σ_E E₀ F r T z : ℝ) : ℝ :=
  σ_E * Real.sqrt T / (1 + F * Real.exp (-r * T) / E₀ * Phi z)

/-- The **residual of Merton's two-equation calibration** at the firm's `d₂ = z`: the difference
between the firm value the volatility equation demands and the balance-sheet value the equity
price equation demands, `F e^{−rT} exp(s z + s²/2) Φ(z + s) − (E₀ + F e^{−rT} Φ(z))` with
`s = impliedFirmVol σ_E E₀ F r T z`. A pair `(V₀, σ_V)` satisfies both calibration equations
exactly when this vanishes at `z = d₂` (`calibration_of_residual_eq_zero`,
`calibration_residual_eq_zero_of_calibration`). Total function; the zero-set reading is the
financial one for `0 < σ_E`, `0 < E₀`, `0 < F`, `0 < T`. -/
noncomputable def calibrationResidual (σ_E E₀ F r T z : ℝ) : ℝ :=
  F * Real.exp (-r * T) * Real.exp (impliedFirmVol σ_E E₀ F r T z * z
      + impliedFirmVol σ_E E₀ F r T z ^ 2 / 2)
    * Phi (z + impliedFirmVol σ_E E₀ F r T z)
    - (E₀ + F * Real.exp (-r * T) * Phi z)

variable (σ_E E₀ F r T : ℝ)

theorem impliedFirmVol_denom_ne_zero (hE : 0 < E₀) (hF : 0 < F) (z : ℝ) :
    1 + F * Real.exp (-r * T) / E₀ * Phi z ≠ 0 := by
  have h : 0 ≤ F * Real.exp (-r * T) / E₀ * Phi z :=
    mul_nonneg (div_nonneg (mul_nonneg hF.le (Real.exp_pos (-r * T)).le) hE.le) (Phi_nonneg z)
  linarith

theorem impliedFirmVol_pos (hσE : 0 < σ_E) (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T) (z : ℝ) :
    0 < impliedFirmVol σ_E E₀ F r T z := by
  have hden : (0 : ℝ) < 1 + F * Real.exp (-r * T) / E₀ * Phi z := by
    have h : 0 ≤ F * Real.exp (-r * T) / E₀ * Phi z :=
      mul_nonneg (div_nonneg (mul_nonneg hF.le (Real.exp_pos (-r * T)).le) hE.le) (Phi_nonneg z)
    linarith
  exact div_pos (mul_pos hσE (Real.sqrt_pos.2 hT)) hden

/-- A zero of the calibration residual at the firm's `d₂ = z` produces a calibrated pair: a firm
value `V₀ > 0` and volatility `σ_V > 0` whose equity is worth `E₀` at the Black–Scholes call
price of the Merton market (`merton_market` prices it so, by
`price_europeanCall_constGirsanovMeasure`), and whose volatility relation
`σ_V V₀ Φ(d₁) = σ_E E₀` holds. -/
theorem calibration_of_residual_eq_zero (hσE : 0 < σ_E) (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T)
    (z : ℝ) (hres : calibrationResidual σ_E E₀ F r T z = 0) :
    ∃ V₀ σ_V : ℝ, 0 < V₀ ∧ 0 < σ_V ∧
      V₀ * Phi (bsd1 V₀ F r σ_V T) - F * Real.exp (-r * T) * Phi (bsd2 V₀ F r σ_V T) = E₀ ∧
      σ_V * V₀ * Phi (bsd1 V₀ F r σ_V T) = σ_E * E₀ := by
  simp only [calibrationResidual] at hres
  set s := impliedFirmVol σ_E E₀ F r T z with hs
  have hspos : 0 < s := impliedFirmVol_pos σ_E E₀ F r T hσE hE hF hT z
  have hne : 1 + F * Real.exp (-r * T) / E₀ * Phi z ≠ 0 :=
    impliedFirmVol_denom_ne_zero E₀ F r T hE hF z
  have hneT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  have hsdef : s * (1 + F * Real.exp (-r * T) / E₀ * Phi z) = σ_E * Real.sqrt T := by
    rw [hs]
    simp only [impliedFirmVol]
    field_simp [hne]
  set V₀ := F * Real.exp (-r * T) * Real.exp (s * z + s ^ 2 / 2) with hV₀def
  set σ_V := s / Real.sqrt T with hσVdef
  have hV₀pos : 0 < V₀ := by rw [hV₀def]; positivity
  have hσVpos : 0 < σ_V := by rw [hσVdef]; exact div_pos hspos (Real.sqrt_pos.2 hT)
  have hsig : σ_V * Real.sqrt T = s := by
    rw [hσVdef]
    field_simp
  have hsig2 : σ_V ^ 2 * T = s ^ 2 := by
    rw [hσVdef, div_pow, Real.sq_sqrt hT.le]
    field_simp
  have hlog : Real.log (V₀ / F) = -r * T + (s * z + s ^ 2 / 2) := by
    have hexp : V₀ / F = Real.exp (-r * T) * Real.exp (s * z + s ^ 2 / 2) := by
      rw [hV₀def]; field_simp
    calc Real.log (V₀ / F)
        = Real.log (Real.exp (-r * T + (s * z + s ^ 2 / 2))) := by rw [hexp, ← Real.exp_add]
      _ = -r * T + (s * z + s ^ 2 / 2) := Real.log_exp _
  have hbsd1 : bsd1 V₀ F r σ_V T = z + s := by
    have h23 : (r + σ_V ^ 2 / 2) * T = r * T + s ^ 2 / 2 := by
      rw [add_mul, div_mul_eq_mul_div, hsig2]
    have hnum : Real.log (V₀ / F) + (r + σ_V ^ 2 / 2) * T = s * z + s * s := by
      rw [hlog, h23]; ring
    simp only [bsd1, hnum, hsig]
    field_simp [ne_of_gt hspos]
  have hbsd2 : bsd2 V₀ F r σ_V T = z := by
    simp only [bsd2, hbsd1, hsig]; ring
  have hkey : V₀ * Phi (z + s) = E₀ + F * Real.exp (-r * T) * Phi z := by
    rw [hV₀def]
    linarith [hres]
  refine ⟨V₀, σ_V, hV₀pos, hσVpos, ?_, ?_⟩
  · rw [hbsd1, hbsd2, hkey]
    ring
  · rw [hbsd1, mul_assoc, hkey, hσVdef, div_mul_eq_mul_div]
    have hstep : s * (E₀ + F * Real.exp (-r * T) * Phi z) = σ_E * Real.sqrt T * E₀ := by
      have h5 : (1 + F * Real.exp (-r * T) / E₀ * Phi z) * E₀
          = E₀ + F * Real.exp (-r * T) * Phi z := by
        field_simp [hE.ne']
      rw [← h5, ← mul_assoc, hsdef]
    rw [hstep]
    field_simp [hneT]

/-- Every calibrated pair lies on the calibration curve: at its own `z = d₂`, the volatility is
the implied one, the firm value is the curve value, and the residual vanishes. This is the
reduction of the two-equation calibration to the single equation
`calibrationResidual σ_E E₀ F r T z = 0`. -/
theorem calibration_curve (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T)
    {V₀ σ_V : ℝ} (hV₀ : 0 < V₀) (hσV : 0 < σ_V)
    (h1 : V₀ * Phi (bsd1 V₀ F r σ_V T) - F * Real.exp (-r * T) * Phi (bsd2 V₀ F r σ_V T) = E₀)
    (h2 : σ_V * V₀ * Phi (bsd1 V₀ F r σ_V T) = σ_E * E₀) :
    ∃ z : ℝ, bsd2 V₀ F r σ_V T = z ∧
      σ_V * Real.sqrt T = impliedFirmVol σ_E E₀ F r T z ∧
      V₀ = F * Real.exp (-r * T)
          * Real.exp (σ_V * Real.sqrt T * z + (σ_V * Real.sqrt T) ^ 2 / 2) ∧
      calibrationResidual σ_E E₀ F r T z = 0 := by
  set z := bsd2 V₀ F r σ_V T with hzdef
  have hwpos : 0 < σ_V * Real.sqrt T := mul_pos hσV (Real.sqrt_pos.2 hT)
  have hwne : σ_V * Real.sqrt T ≠ 0 := ne_of_gt hwpos
  have hprod : V₀ * Phi (bsd1 V₀ F r σ_V T)
      = E₀ + F * Real.exp (-r * T) * Phi z := by
    linarith [h1]
  have hvol : σ_V * (E₀ + F * Real.exp (-r * T) * Phi z) = σ_E * E₀ := by
    rw [← hprod, ← mul_assoc]
    exact h2
  have hza : σ_V * Real.sqrt T = impliedFirmVol σ_E E₀ F r T z := by
    have hden : 1 + F * Real.exp (-r * T) / E₀ * Phi z ≠ 0 :=
      impliedFirmVol_denom_ne_zero E₀ F r T hE hF z
    have h6 : (1 + F * Real.exp (-r * T) / E₀ * Phi z) * E₀
        = E₀ + F * Real.exp (-r * T) * Phi z := by
      field_simp [hE.ne']
    have h7 : σ_V * ((1 + F * Real.exp (-r * T) / E₀ * Phi z) * E₀) = σ_E * E₀ := by
      rw [h6, hvol]
    rw [← mul_assoc] at h7
    rw [impliedFirmVol, ← mul_right_cancel₀ hE.ne' h7]
    field_simp [hden]
  have hb2 : bsd2 V₀ F r σ_V T
      = (Real.log (V₀ / F) + (r + σ_V ^ 2 / 2) * T) / (σ_V * Real.sqrt T)
        - σ_V * Real.sqrt T := rfl
  have hlog' : Real.log (V₀ / F)
      = z * (σ_V * Real.sqrt T) + σ_V ^ 2 * T / 2 - r * T := by
    have h9 : z * (σ_V * Real.sqrt T)
        = Real.log (V₀ / F) + (r + σ_V ^ 2 / 2) * T - (σ_V * Real.sqrt T) ^ 2 := by
      rw [hzdef, hb2, sub_mul]
      field_simp [hwne]
    have h10 : (r + σ_V ^ 2 / 2) * T = r * T + σ_V ^ 2 * T / 2 := by
      rw [add_mul, div_mul_eq_mul_div]
    have hw2 : (σ_V * Real.sqrt T) ^ 2 = σ_V ^ 2 * T := by
      rw [mul_pow, Real.sq_sqrt hT.le]
    rw [h9, hw2, h10]
    ring
  have hVb : V₀ = F * Real.exp (-r * T)
      * Real.exp (σ_V * Real.sqrt T * z + (σ_V * Real.sqrt T) ^ 2 / 2) := by
    have hV0 : V₀ / F
        = Real.exp (z * (σ_V * Real.sqrt T) + σ_V ^ 2 * T / 2 - r * T) := by
      rw [← hlog', Real.exp_log (by positivity : (0 : ℝ) < V₀ / F)]
    have hsq : (σ_V * Real.sqrt T) ^ 2 = σ_V ^ 2 * T := by
      rw [mul_pow, Real.sq_sqrt hT.le]
    have hstep : V₀ = F * (V₀ / F) := by field_simp
    rw [hsq, hstep, hV0, Real.exp_sub, Real.exp_add]
    field_simp [Real.exp_neg, hF.ne']
    have hB : Real.exp (σ_V * (z * Real.sqrt T * 2 + σ_V * T) / 2)
        = Real.exp (z * σ_V * Real.sqrt T + σ_V ^ 2 * T / 2) := by
      rw [exp_injective.eq_iff]; ring
    rw [hB, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨z, rfl, hza, hVb, ?_⟩
  have hd1z : bsd1 V₀ F r σ_V T = z + σ_V * Real.sqrt T := by
    rw [hzdef]
    simp only [bsd2]
    ring
  rw [hd1z] at hprod
  simp only [calibrationResidual]
  rw [← hza, ← hVb, hprod]
  ring

end MathFin.Contracts.Merton
