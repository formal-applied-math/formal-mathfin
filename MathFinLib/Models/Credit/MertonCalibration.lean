/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.MertonMarket
public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# Merton's two-equation calibration

Merton's model reads the equity of a firm as a European call on its assets
(`MathFinLib.Contracts.Merton.merton_market`: the equity is worth the Black–Scholes call price
`V₀ Φ(d₁) − F e^{−rT} Φ(d₂)` of face `F`, and the debt is worth the rest). The calibration
problem runs the map backwards: from the observed equity value `E₀ > 0` and the observed equity
volatility `σ_E > 0`, recover the firm's value `V₀` and volatility `σ_V`. The equity volatility
of the model is the delta-scaled firm volatility, `σ_E E₀ = σ_V V₀ Φ(d₁)`: the equity's
instantaneous volatility is its delta `Φ(d₁)` (the replicating asset holding, `hedgeDelta`)
times the firm's volatility `σ_V`, scaled by the leverage `V₀/E₀`. That relation is stated here
as the calibration equation; `MertonEquityDynamics` derives it from the actual equity
process under both the physical and pricing measures.

Solving the two equations in the two unknowns `V₀, σ_V` reduces to one equation in the firm's
`d₂`. Every calibrated pair satisfies `σ_V √T = impliedFirmVol σ_E E₀ F r T z` and
`V₀ = F e^{−rT} exp(σ_V √T · (z + σ_V √T / 2))` at its own `z = d₂`
(`calibration_curve`), and the calibrated pairs are exactly the curve points whose `z = d₂` is
a zero of the residual (`calibration_of_residual_eq_zero`, `calibration_curve`). The residual is
continuous, tends to `−E₀ < 0` at `−∞` and is eventually positive at `+∞`, so a zero exists for
every admissible parameter set (`calibration_exists`, `calibration_exists_market`).
`MertonCalibrationUniqueness` proves uniqueness by a positive integrating factor and a strict
Gaussian Mills-ratio inequality; monotonicity of the original residual is not required. This module
supplies the existence proof and the exact reduction of calibrated pairs to residual zeros.

## Main definitions

* `MathFinLib.Contracts.Merton.impliedFirmVol σ_E E₀ F r T z`: the total firm volatility implied
  by the
  equity volatility `σ_E` at the firm's `d₂ = z`, `σ_E √T / (1 + (F e^{−rT}/E₀) Φ(z))`.
* `MathFinLib.Contracts.Merton.calibrationResidual σ_E E₀ F r T z`: the residual of the two
  calibration equations at the firm's `d₂ = z`; a zero is exactly a calibrated pair.

## Main results

* `MathFinLib.Contracts.Merton.impliedFirmVol_pos`: the implied firm volatility is positive.
* `MathFinLib.Contracts.Merton.calibration_of_residual_eq_zero`: a zero of the residual produces a
  calibrated pair, `0 < V₀`, `0 < σ_V`, with the equity price and the volatility relation.
* `MathFinLib.Contracts.Merton.calibration_curve`: every calibrated pair arises on the curve at its
  own `z = d₂`: the implied volatility, the firm value, and a zero residual.
* `MathFinLib.Contracts.Merton.calibration_exists`: the calibration equations have a solution for
  every `E₀ > 0`, `σ_E > 0`, face `F > 0`, rate `r` and maturity `T > 0`.
* `MathFinLib.Contracts.Merton.calibration_exists_market`: the market-level form: the equity priced
  by `merton_market`'s pricing measure (`price_europeanCall_constGirsanovMeasure`) is worth the
  given `E₀`, with the volatility relation, for the constructed firm parameters.

## References

* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest
  rates*][Merton1974]
* [E. I. Ronn and A. K. Verma, *Pricing Risk-Adjusted Deposit Insurance: An Option-Based
  Model*][RonnVerma1986]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24: the two-equation
  calibration of the model; the equity-volatility relation is stated here in the
  delta-elasticity form Hull prints. Hull's worked example there (`E₀ = 3`, `σ_E = 80%`,
  `r = 5%`, `F = 10`, `T = 1` giving `V₀ = 12.40`, `σ_V = 21.23%`) is not checked here.

## Tags

Merton model, structural credit model, calibration, equity volatility, implied asset value,
Black–Scholes inversion, MSC 91G40, MSC 91G20, JEL G12, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes

namespace MathFinLib.Contracts.Merton

/-- The **total firm volatility `σ_V √T` implied by the equity volatility** in Merton's
two-equation calibration, at the firm's `d₂ = z`: every calibrated pair has `σ_V √T` equal to
this value at its own `z` (`calibration_curve`). The value is the maturity-scaled total
volatility `σ_V √T`, not `σ_V` itself. Total function; it is positive, and is the implied
volatility in the financial sense, only for `0 < σ_E`, `0 < E₀`, `0 < F`, `0 < T`. -/
noncomputable def impliedFirmVol (σ_E E₀ F r T z : ℝ) : ℝ :=
  σ_E * Real.sqrt T / (1 + F * Real.exp (-r * T) / E₀ * Phi z)

/-- The **residual of Merton's two-equation calibration** at the firm's `d₂ = z`: the difference
between the asset-or-nothing value `F e^{−rT} exp(s z + s²/2) Φ(z + s)` that the volatility
equation's curve firm value carries and the asset-or-nothing value `E₀ + F e^{−rT} Φ(z)` that
the equity-price equation demands, with `s = impliedFirmVol σ_E E₀ F r T z` (in these terms
`σ_V V₀ Φ(d₁) = σ_E E₀` reads `V₀ Φ(d₁) = E₀ + F e^{−rT} Φ(z)`). The calibrated pairs are
exactly the curve points whose `z = d₂` is a zero of the residual
(`calibration_of_residual_eq_zero`, `calibration_curve`). Total function; the zero-set reading
is the financial one for `0 < σ_E`, `0 < E₀`, `0 < F`, `0 < T`. -/
noncomputable def calibrationResidual (σ_E E₀ F r T z : ℝ) : ℝ :=
  F * Real.exp (-r * T) * Real.exp (impliedFirmVol σ_E E₀ F r T z * z
      + impliedFirmVol σ_E E₀ F r T z ^ 2 / 2)
    * Phi (z + impliedFirmVol σ_E E₀ F r T z)
    - (E₀ + F * Real.exp (-r * T) * Phi z)

variable (σ_E E₀ F r T : ℝ)

private theorem impliedFirmVol_denom_pos (hE : 0 < E₀) (hF : 0 < F) (z : ℝ) :
    (0 : ℝ) < 1 + F * Real.exp (-r * T) / E₀ * Phi z := by
  have h : 0 ≤ F * Real.exp (-r * T) / E₀ * Phi z :=
    mul_nonneg (div_nonneg (mul_nonneg hF.le (Real.exp_pos (-r * T)).le) hE.le) (Phi_nonneg z)
  linarith

private theorem impliedFirmVol_denom_ne_zero (hE : 0 < E₀) (hF : 0 < F) (z : ℝ) :
    1 + F * Real.exp (-r * T) / E₀ * Phi z ≠ 0 :=
  (impliedFirmVol_denom_pos E₀ F r T hE hF z).ne'

/-- The implied firm volatility is positive: for `0 < σ_E`, `0 < E₀`, `0 < F`, `0 < T` the
denominator `1 + (F e^{−rT}/E₀) Φ(z)` is positive at every `z`, so
`impliedFirmVol σ_E E₀ F r T z > 0`. -/
theorem impliedFirmVol_pos (hσE : 0 < σ_E) (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T) (z : ℝ) :
    0 < impliedFirmVol σ_E E₀ F r T z := by
  have hden := impliedFirmVol_denom_pos E₀ F r T hE hF z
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
      σ_V * V₀ * Phi (bsd1 V₀ F r σ_V T) = σ_E * E₀ ∧
      bsd2 V₀ F r σ_V T = z := by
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
  refine ⟨V₀, σ_V, hV₀pos, hσVpos, ?_, ?_, ?_⟩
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
  · exact hbsd2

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
  have hwne : σ_V * Real.sqrt T ≠ 0 := hwpos.ne'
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

/-! ### Existence of a zero of the residual -/

private theorem continuous_calibrationResidual (σ_E E₀ F r T : ℝ) (hE : 0 < E₀) (hF : 0 < F) :
    Continuous (calibrationResidual σ_E E₀ F r T) := by
  have h : Continuous (impliedFirmVol σ_E E₀ F r T) := by
    have hden : Continuous fun z : ℝ ↦ (1 : ℝ) + F * Real.exp (-r * T) / E₀ * Phi z :=
      continuous_const.add (continuous_const.mul continuous_Phi)
    refine continuous_const.div hden fun z ↦ ?_
    have h3 : 0 ≤ F * Real.exp (-r * T) / E₀ * Phi z :=
      mul_nonneg (div_nonneg (mul_nonneg hF.le (Real.exp_pos (-r * T)).le) hE.le) (Phi_nonneg z)
    linarith
  refine (((continuous_const.mul
    (Real.continuous_exp.comp ((h.mul continuous_id).add
      ((h.pow 2).div continuous_const (fun _ ↦ two_ne_zero))))).mul
    (continuous_Phi.comp (continuous_id.add h)))).sub
    (continuous_const.add (continuous_const.mul continuous_Phi))

private theorem calibrationResidual_tendsto_atBot (σ_E E₀ F r T : ℝ) (hσE : 0 < σ_E)
    (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T) :
    Tendsto (calibrationResidual σ_E E₀ F r T) atBot (𝓝 (-E₀)) := by
  have hc : ∀ x : ℝ, 0 ≤ F * Real.exp (-r * T) / E₀ * Phi x := fun x ↦
    mul_nonneg (div_nonneg (mul_nonneg hF.le (Real.exp_pos (-r * T)).le) hE.le) (Phi_nonneg x)
  have hdenpos : ∀ x : ℝ, (0 : ℝ) < 1 + F * Real.exp (-r * T) / E₀ * Phi x :=
    fun x ↦ impliedFirmVol_denom_pos E₀ F r T hE hF x
  have hspos : ∀ x, 0 < impliedFirmVol σ_E E₀ F r T x :=
    fun x ↦ impliedFirmVol_pos σ_E E₀ F r T hσE hE hF hT x
  have hsγ : ∀ x, impliedFirmVol σ_E E₀ F r T x ≤ σ_E * Real.sqrt T := by
    intro x
    rw [impliedFirmVol, div_le_iff₀ (hdenpos x), mul_add, mul_one]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hσE.le (Real.sqrt_pos.2 hT).le) (hc x))
  set γ := σ_E * Real.sqrt T
  have hbound : ∀ x ≤ 0, F * Real.exp (-r * T) * Real.exp (impliedFirmVol σ_E E₀ F r T x * x
        + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2) * Phi (x + impliedFirmVol σ_E E₀ F r T x)
      ≤ F * Real.exp (-r * T) * Real.exp (γ ^ 2 / 2) * Phi (x + γ) := by
    intro x hx
    have hxx : impliedFirmVol σ_E E₀ F r T x * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hspos x).le hx
    have hsq : impliedFirmVol σ_E E₀ F r T x ^ 2 ≤ γ ^ 2 := by
      nlinarith [hsγ x, (hspos x).le, mul_pos hσE (Real.sqrt_pos.2 hT)]
    have hexp : Real.exp (impliedFirmVol σ_E E₀ F r T x * x
        + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2) ≤ Real.exp (γ ^ 2 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have hPhi : Phi (x + impliedFirmVol σ_E E₀ F r T x) ≤ Phi (x + γ) :=
      strictMono_Phi.monotone (by linarith [hsγ x])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg hF.le (Real.exp_pos (-r * T)).le)) hPhi (Phi_nonneg _)
      (mul_nonneg (mul_nonneg hF.le (Real.exp_pos (-r * T)).le) (Real.exp_pos _).le)
  have hsplit : calibrationResidual σ_E E₀ F r T = fun x ↦
      F * Real.exp (-r * T) * Real.exp (impliedFirmVol σ_E E₀ F r T x * x
          + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2) * Phi (x + impliedFirmVol σ_E E₀ F r T x)
        - (E₀ + F * Real.exp (-r * T) * Phi x) := rfl
  have hshift : Tendsto (fun x : ℝ ↦ x + γ) atBot atBot := by
    intro u hu
    obtain ⟨a, ha⟩ := Filter.mem_atBot_sets.1 hu
    have hev : (∀ᶠ x : ℝ in Filter.atBot, x + γ ∈ u) := by
      rw [Filter.eventually_atBot]
      exact ⟨a - γ, fun b hb ↦ ha (b + γ) (by linarith)⟩
    exact Filter.mem_map.2 hev
  have hupper : Tendsto (fun x ↦ F * Real.exp (-r * T) * Real.exp (γ ^ 2 / 2)
        * Phi (x + γ)) atBot (𝓝 0) := by
    rw [← mul_zero (F * Real.exp (-r * T) * Real.exp (γ ^ 2 / 2))]
    exact (tendsto_Phi_atBot.comp hshift).const_mul _
  have hterm1 : Tendsto (fun x ↦ F * Real.exp (-r * T)
        * Real.exp (impliedFirmVol σ_E E₀ F r T x * x
          + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2) * Phi (x + impliedFirmVol σ_E E₀ F r T x))
      atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : ℝ ↦ (0 : ℝ)) Filter.atBot (𝓝 0) from tendsto_const_nhds) hupper
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg
        (mul_nonneg (mul_nonneg hF.le (Real.exp_pos _).le) (Real.exp_pos _).le)
        (Phi_nonneg _))
      (Filter.eventually_atBot.mpr ⟨0, fun b hb ↦ hbound b hb⟩)
  have hterm2 : Tendsto (fun x ↦ (E₀ : ℝ) + F * Real.exp (-r * T) * Phi x) atBot
      (𝓝 (E₀ + F * Real.exp (-r * T) * 0)) :=
    tendsto_const_nhds.add (tendsto_Phi_atBot.const_mul _)
  rw [hsplit]
  simpa using hterm1.sub hterm2

private theorem eventually_calibrationResidual_pos (σ_E E₀ F r T : ℝ) (hσE : 0 < σ_E)
    (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T) :
    ∀ᶠ x in Filter.atTop, 0 < calibrationResidual σ_E E₀ F r T x := by
  have hdenpos : ∀ x : ℝ, (0 : ℝ) < 1 + F * Real.exp (-r * T) / E₀ * Phi x :=
    fun x ↦ impliedFirmVol_denom_pos E₀ F r T hE hF x
  have hκpos : (0 : ℝ) < F * Real.exp (-r * T) / E₀ :=
    div_pos (mul_pos hF (Real.exp_pos (-r * T))) hE
  have hγpos : (0 : ℝ) < σ_E * Real.sqrt T := mul_pos hσE (Real.sqrt_pos.2 hT)
  set κ := F * Real.exp (-r * T) / E₀
  set γ := σ_E * Real.sqrt T
  have hdpos : (0 : ℝ) < 1 + κ := by linarith
  have hsev : ∀ x, γ / (1 + κ) ≤ impliedFirmVol σ_E E₀ F r T x := by
    intro x
    rw [impliedFirmVol, div_le_iff₀ hdpos, div_mul_eq_mul_div,
      le_div_iff₀ (hdenpos x)]
    have hκΦ : κ * Phi x ≤ κ := by
      have h2 := mul_le_mul_of_nonneg_left (Phi_le_one x) hκpos.le
      rwa [mul_one] at h2
    nlinarith [hκΦ, hγpos.le]
  set M := 4 * (E₀ + F * Real.exp (-r * T)) / (F * Real.exp (-r * T)) with hMdef
  have hMpos : (0 : ℝ) < M := by rw [hMdef]; positivity
  have hΦ2 : ∀ᶠ x in Filter.atTop, (1 : ℝ) / 2 < Phi (x + impliedFirmVol σ_E E₀ F r T x) :=
    tendsto_const_nhds.eventually_lt
      (tendsto_Phi_atTop.comp (tendsto_atTop_mono' Filter.atTop
        (Filter.Eventually.of_forall fun x ↦ le_add_of_nonneg_right
          (impliedFirmVol_pos σ_E E₀ F r T hσE hE hF hT x).le) tendsto_id)) (by norm_num)
  refine ((hΦ2.and (Filter.eventually_ge_atTop (0 : ℝ))).and
    (Filter.eventually_ge_atTop (Real.log M / (γ / (1 + κ))))).mono fun x hx ↦ ?_
  obtain ⟨⟨hΦ, hxn⟩, hX⟩ := hx
  simp only [calibrationResidual]
  have hprod : (γ / (1 + κ)) * x ≤ impliedFirmVol σ_E E₀ F r T x * x :=
    mul_le_mul_of_nonneg_right (hsev x) hxn
  have hexp : (γ / (1 + κ)) * x ≤ impliedFirmVol σ_E E₀ F r T x * x
      + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2 := by
    have h2 : 0 ≤ impliedFirmVol σ_E E₀ F r T x ^ 2 / 2 := by
      have := mul_self_nonneg (impliedFirmVol σ_E E₀ F r T x)
      linarith
    linarith
  have hFt : (0 : ℝ) ≤ F * Real.exp (-r * T) := (mul_pos hF (Real.exp_pos (-r * T))).le
  have hPlow : F * Real.exp (-r * T) * Real.exp ((γ / (1 + κ)) * x)
      ≥ 4 * (E₀ + F * Real.exp (-r * T)) := by
    have h1 : M ≤ Real.exp ((γ / (1 + κ)) * x) := by
      have hγ2 : (0 : ℝ) < γ / (1 + κ) := div_pos hγpos hdpos
      have hstep : (γ / (1 + κ)) * (Real.log M / (γ / (1 + κ)))
          ≤ (γ / (1 + κ)) * x := mul_le_mul_of_nonneg_left hX (le_of_lt hγ2)
      rw [mul_div_cancel₀ (Real.log M) (ne_of_gt hγ2)] at hstep
      rw [← Real.exp_log hMpos]
      exact Real.exp_le_exp.2 hstep
    calc F * Real.exp (-r * T) * Real.exp ((γ / (1 + κ)) * x)
        ≥ F * Real.exp (-r * T) * M := mul_le_mul_of_nonneg_left h1 hFt
      _ = 4 * (E₀ + F * Real.exp (-r * T)) := by
        rw [hMdef]
        have hFne : F * Real.exp (-r * T) ≠ 0 :=
          ne_of_gt (mul_pos hF (Real.exp_pos (-r * T)))
        field_simp [hFne]
  have hterm : F * Real.exp (-r * T) * Real.exp ((γ / (1 + κ)) * x) * (1 / 2)
      ≤ F * Real.exp (-r * T) * Real.exp (impliedFirmVol σ_E E₀ F r T x * x
          + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2) * Phi (x + impliedFirmVol σ_E E₀ F r T x) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hFt)
      (le_of_lt hΦ) (by norm_num)
      (mul_nonneg hFt (Real.exp_pos _).le)
  have hΦxle : F * Real.exp (-r * T) * Phi x ≤ F * Real.exp (-r * T) := by
    have hmul := mul_le_mul_of_nonneg_left (Phi_le_one x)
      (mul_nonneg hF.le (Real.exp_pos (-r * T)).le)
    rwa [mul_one] at hmul
  calc (0 : ℝ)
      < F * Real.exp (-r * T) * Real.exp ((γ / (1 + κ)) * x) * (1 / 2)
          - (E₀ + F * Real.exp (-r * T)) := by linarith
    _ ≤ F * Real.exp (-r * T) * Real.exp (impliedFirmVol σ_E E₀ F r T x * x
          + impliedFirmVol σ_E E₀ F r T x ^ 2 / 2) * Phi (x + impliedFirmVol σ_E E₀ F r T x)
        - (E₀ + F * Real.exp (-r * T) * Phi x) := by linarith

/-- **The two-equation Merton calibration has a solution**: for every equity value `E₀ > 0`,
equity volatility `σ_E > 0`, debt face `F > 0`, rate `r` and maturity `T > 0` there are a firm
value `V₀ > 0` and volatility `σ_V > 0` whose equity is worth `E₀` by the Black–Scholes call
formula and whose volatility relation `σ_V V₀ Φ(d₁) = σ_E E₀` holds. The statement is the closed
form; the market form, with the equity priced in the Merton market, is
`calibration_exists_market`. Every solution is described by `calibration_curve`;
`calibration_existsUnique` in `MertonCalibrationUniqueness` adds uniqueness. -/
theorem calibration_exists (hσE : 0 < σ_E) (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T) :
    ∃ V₀ σ_V : ℝ, 0 < V₀ ∧ 0 < σ_V ∧
      V₀ * Phi (bsd1 V₀ F r σ_V T) - F * Real.exp (-r * T) * Phi (bsd2 V₀ F r σ_V T) = E₀ ∧
      σ_V * V₀ * Phi (bsd1 V₀ F r σ_V T) = σ_E * E₀ := by
  have hcont := continuous_calibrationResidual σ_E E₀ F r T hE hF
  have hneg : ∀ᶠ x in Filter.atBot, calibrationResidual σ_E E₀ F r T x < -E₀ / 2 :=
    (calibrationResidual_tendsto_atBot σ_E E₀ F r T hσE hE hF hT).eventually_lt
      (show Tendsto (fun _ : ℝ ↦ -E₀ / 2) Filter.atBot (𝓝 (-E₀ / 2)) from tendsto_const_nhds)
      (by linarith)
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 hneg
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1
    (eventually_calibrationResidual_pos σ_E E₀ F r T hσE hE hF hT)
  have hab : a ≤ b := by
    rcases le_total a b with h | h
    · exact h
    · linarith [ha b h, hb b le_rfl]
  have h0 : (0 : ℝ) ∈ Set.Icc (calibrationResidual σ_E E₀ F r T a)
      (calibrationResidual σ_E E₀ F r T b) :=
    ⟨by linarith [ha a le_rfl, hE], by linarith [hb b le_rfl]⟩
  obtain ⟨z, -, hz0⟩ := intermediate_value_Icc hab hcont.continuousOn h0
  obtain ⟨V₀, σ_V, hV₀, hσV, h1, h2, -⟩ :=
    calibration_of_residual_eq_zero σ_E E₀ F r T hσE hE hF hT z hz0
  exact ⟨V₀, σ_V, hV₀, hσV, h1, h2⟩

/-- **The market-level calibration**: the firm pair of `calibration_exists` prices the equity at
`E₀` in the Merton market itself — `merton_market` prices the equity at the Black–Scholes call
price (`price_europeanCall_constGirsanovMeasure`), so the constructed firm value and volatility
are the ones the market's pricing measure reads the given equity value off, with the volatility
relation holding. -/
theorem calibration_exists_market {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {F m r σ_E E₀ : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hF : 0 < F) (hE : 0 < E₀) (hσE : 0 < σ_E) (hT : 0 < (T : ℝ)) :
    ∃ V₀ σ : ℝ, 0 < V₀ ∧ 0 < σ ∧
      (market μ hWmeas V₀ m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (europeanCall F T) = E₀ ∧
      σ * V₀ * Phi (bsd1 V₀ F r σ T) = σ_E * E₀ := by
  obtain ⟨V₀, σ, hV₀, hσ, h1, h2⟩ :=
    calibration_exists σ_E E₀ F r (T : ℝ) hσE hE hF hT
  refine ⟨V₀, σ, hV₀, hσ, ?_, h2⟩
  rw [(merton_market hW hWmeas hTH hV₀ hF hσ hT).2.1]
  exact h1

end MathFinLib.Contracts.Merton
