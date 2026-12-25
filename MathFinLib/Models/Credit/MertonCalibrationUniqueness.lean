/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Models.Credit.MertonCalibration
public import MathFinLib.Models.Credit.MertonEquityDynamics
public import MathFinLib.Probability.Gaussian.NormalMillsRatio
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of Merton's two-equation calibration

The positive firm value and volatility solving Merton's equity-price and equity-volatility
equations are unique. The proof uses the existing scalar `calibrationResidual`. With total
firm volatility `s`, asset-or-nothing curve value `A`, and required value `B`, its residual
`R = A - B` satisfies a linear differential identity `R' + q R = D` with `D > 0`.
The strict Gaussian Mills-ratio inequality supplies this positivity. Multiplication by
`exp (integral q)` therefore gives a strictly increasing function with the same zeros.

This argument does not require the original residual to be monotone. The existence theorem
and the exact correspondence with calibrated pairs are those of `MertonCalibration`.

## Main results

* `calibrationResidual_eq_zero_unique`: the calibration residual has at most one zero.
* `calibration_unique`: two positive calibrated firm-value and volatility pairs are equal.
* `calibration_existsUnique`: the positive pair solving both calibration equations exists
  and is unique for positive equity value, equity volatility, debt face, and maturity.
* `calibration_existsUnique_market`: the same unique pair prices equity at its observed value
  in the actual Merton market under the existing Girsanov pricing measure.
* `calibration_existsUnique_market_equityVolatility`: the unique pair matches both the actual
  market price and the initial relative equity diffusion coefficient identified by the dynamics.

## References

* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest
  rates*][Merton1974]
* [E. I. Ronn and A. K. Verma, *Pricing risk-adjusted deposit insurance: an option-based
  model*][RonnVerma1986]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24

## Tags

Merton model, structural credit model, calibration, uniqueness, Mills ratio, integrating
factor, MSC 91G40, MSC 91G20, JEL G12, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes

namespace MathFinLib.Contracts.Merton

variable (σ_E E₀ F r T : ℝ)

/-- The Merton calibration residual has at most one zero for positive observed equity value,
equity volatility, debt face, and maturity. A positive integrating factor makes the residual
strictly increasing; monotonicity of the unweighted residual is not assumed. -/
theorem calibrationResidual_eq_zero_unique (hσE : 0 < σ_E) (hE : 0 < E₀)
    (hF : 0 < F) (hT : 0 < T) {z₁ z₂ : ℝ}
    (hz₁ : calibrationResidual σ_E E₀ F r T z₁ = 0)
    (hz₂ : calibrationResidual σ_E E₀ F r T z₂ = 0) : z₁ = z₂ := by
  let K := F * Real.exp (-r * T)
  let s := impliedFirmVol σ_E E₀ F r T
  let B := fun z : ℝ ↦ E₀ + K * Phi z
  let V := fun z : ℝ ↦ K * Real.exp (s z * z + s z ^ 2 / 2)
  let A := fun z : ℝ ↦ V z * Phi (z + s z)
  let H := fun z : ℝ ↦ K * gaussianPDFReal 0 1 z / B z
  let L := fun z : ℝ ↦ gaussianPDFReal 0 1 (z + s z) / Phi (z + s z)
  let R := calibrationResidual σ_E E₀ F r T
  let q := fun z : ℝ ↦ s z * H z * (z + s z + L z)
  let D := fun z : ℝ ↦ s z * A z * (1 - L z * (z + s z + L z))
  have hK : 0 < K := mul_pos hF (Real.exp_pos _)
  have hBpos (z : ℝ) : 0 < B z :=
    add_pos_of_pos_of_nonneg hE (mul_nonneg hK.le (Phi_nonneg z))
  have hspos (z : ℝ) : 0 < s z :=
    impliedFirmVol_pos σ_E E₀ F r T hσE hE hF hT z
  have hApos (z : ℝ) : 0 < A z :=
    mul_pos (mul_pos hK (Real.exp_pos _)) (Phi_pos _)
  have hRdef (z : ℝ) : R z = A z - B z := rfl
  have hsformula (z : ℝ) : s z = (σ_E * Real.sqrt T * E₀) / B z := by
    have hden : 1 + K / E₀ * Phi z = B z / E₀ := by
      dsimp only [B]
      field_simp [hE.ne']
    change σ_E * Real.sqrt T / (1 + K / E₀ * Phi z) = _
    rw [hden]
    field_simp [hE.ne', (hBpos z).ne']
  have hB (z : ℝ) : HasDerivAt B (K * gaussianPDFReal 0 1 z) z := by
    simpa only [B] using ((hasDerivAt_Phi z).const_mul K).const_add E₀
  have hs (z : ℝ) : HasDerivAt s (-s z * H z) z := by
    have hd := (hasDerivAt_const z (σ_E * Real.sqrt T * E₀)).div
      (hB z) (hBpos z).ne'
    convert hd using 1
    · funext t
      exact hsformula t
    · dsimp only [H]
      rw [hsformula z]
      field_simp [(hBpos z).ne']
      ring
  have hV (z : ℝ) :
      HasDerivAt V (V z * (s z - s z * H z * (z + s z))) z := by
    have hexponent : HasDerivAt (fun t : ℝ ↦ s t * t + s t ^ 2 / 2)
        (s z - s z * H z * (z + s z)) z := by
      convert ((hs z).mul (hasDerivAt_id z)).add ((hs z).pow 2 |>.div_const 2) using 1
      · funext t
        rfl
      · simp only [id_eq]
        ring
    convert hexponent.exp.const_mul K using 1
    dsimp only [V]
    ring
  have hpdf (z : ℝ) :
      V z * gaussianPDFReal 0 1 (z + s z) = K * gaussianPDFReal 0 1 z := by
    dsimp only [V]
    rw [gaussianPDFReal_zero_one_add]
    calc
      _ = K * (Real.exp (s z * z + s z ^ 2 / 2 +
          (-(s z * z) - s z ^ 2 / 2)) * gaussianPDFReal 0 1 z) := by
        conv_rhs => rw [Real.exp_add]
        ring
      _ = _ := by
        rw [show s z * z + s z ^ 2 / 2 +
          (-(s z * z) - s z ^ 2 / 2) = 0 by ring, Real.exp_zero, one_mul]
  have hAL (z : ℝ) : A z * L z = K * gaussianPDFReal 0 1 z := by
    calc A z * L z = V z * gaussianPDFReal 0 1 (z + s z) := by
          dsimp only [A, L]
          field_simp [(Phi_pos (z + s z)).ne']
      _ = K * gaussianPDFReal 0 1 z := hpdf z
  have hBH (z : ℝ) : B z * H z = K * gaussianPDFReal 0 1 z := by
    dsimp only [H]
    field_simp [(hBpos z).ne']
  have hR (z : ℝ) :
      HasDerivAt R (s z * A z * (1 - H z * (z + s z + L z))) z := by
    have hd := ((hV z).mul ((hasDerivAt_Phi (z + s z)).comp z
      ((hasDerivAt_id z).add (hs z)))).sub (hB z)
    change HasDerivAt (fun t : ℝ ↦ V t * Phi (t + s t) - B t) _ z
    convert hd using 1
    · funext t
      rfl
    · have h₁ := hAL z
      have h₂ := hpdf z
      simp only [Function.comp_apply, Pi.add_apply, id_eq]
      dsimp only [A, id_eq] at h₁ ⊢
      linear_combination -(s z * H z) * h₁ + (s z * H z - 1) * h₂
  have hODE (z : ℝ) : HasDerivAt R (D z - q z * R z) z := by
    convert hR z using 1
    dsimp only [D, q]
    rw [hRdef z]
    linear_combination (s z * (z + s z + L z)) * hBH z
      - (s z * (z + s z + L z)) * hAL z
  have hDpos (z : ℝ) : 0 < D z := by
    have hPhi := Phi_pos (z + s z)
    have hstrict := gaussianPDFReal_sq_add_mul_Phi_lt (z + s z)
    have hvariance : 0 < 1 - L z * (z + s z + L z) := by
      have hquot := div_pos (sub_pos.mpr hstrict) (sq_pos_of_pos hPhi)
      convert hquot using 1
      dsimp only [L]
      field_simp [hPhi.ne']
      ring
    exact mul_pos (mul_pos (hspos z) (hApos z)) hvariance
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun z ↦ (hs z).continuousAt
  have hBc : Continuous B := continuous_const.add (continuous_const.mul continuous_Phi)
  have hHc : Continuous H :=
    (continuous_const.mul (continuous_gaussianPDFReal 0 1)).div hBc
      fun z ↦ (hBpos z).ne'
  have hLc : Continuous L :=
    ((continuous_gaussianPDFReal 0 1).comp (continuous_id.add hsc)).div
      (continuous_Phi.comp (continuous_id.add hsc)) fun z ↦ (Phi_pos _).ne'
  have hqc : Continuous q := hsc.mul hHc |>.mul ((continuous_id.add hsc).add hLc)
  let weighted := fun z : ℝ ↦ Real.exp (∫ t in (0 : ℝ)..z, q t) * R z
  have hweighted (z : ℝ) :
      HasDerivAt weighted (Real.exp (∫ t in (0 : ℝ)..z, q t) * D z) z := by
    have hprimitive := intervalIntegral.integral_hasDerivAt_right
      (hqc.intervalIntegrable 0 z)
      hqc.aestronglyMeasurable.stronglyMeasurableAtFilter hqc.continuousAt
    convert hprimitive.exp.mul (hODE z) using 1
    ring
  have hmono : StrictMono weighted := strictMono_of_hasDerivAt_pos hweighted
    fun z ↦ mul_pos (Real.exp_pos _) (hDpos z)
  apply hmono.injective
  simp only [weighted, R, hz₁, hz₂, mul_zero]

/-- Two positive firm-value and volatility pairs satisfying Merton's equity-price and
equity-volatility equations coincide, for every positive observed equity value, equity
volatility, debt face, and maturity, and every real interest rate. -/
theorem calibration_unique (hσE : 0 < σ_E) (hE : 0 < E₀) (hF : 0 < F) (hT : 0 < T)
    {V₁ σ₁ V₂ σ₂ : ℝ} (hV₁ : 0 < V₁) (hσ₁ : 0 < σ₁)
    (hV₂ : 0 < V₂) (hσ₂ : 0 < σ₂)
    (hp₁ : V₁ * Phi (bsd1 V₁ F r σ₁ T)
      - F * Real.exp (-r * T) * Phi (bsd2 V₁ F r σ₁ T) = E₀)
    (hv₁ : σ₁ * V₁ * Phi (bsd1 V₁ F r σ₁ T) = σ_E * E₀)
    (hp₂ : V₂ * Phi (bsd1 V₂ F r σ₂ T)
      - F * Real.exp (-r * T) * Phi (bsd2 V₂ F r σ₂ T) = E₀)
    (hv₂ : σ₂ * V₂ * Phi (bsd1 V₂ F r σ₂ T) = σ_E * E₀) :
    V₁ = V₂ ∧ σ₁ = σ₂ := by
  obtain ⟨z₁, -, hs₁, hcurve₁, hz₁⟩ :=
    calibration_curve σ_E E₀ F r T hE hF hT hV₁ hσ₁ hp₁ hv₁
  obtain ⟨z₂, -, hs₂, hcurve₂, hz₂⟩ :=
    calibration_curve σ_E E₀ F r T hE hF hT hV₂ hσ₂ hp₂ hv₂
  have hz : z₁ = z₂ := calibrationResidual_eq_zero_unique σ_E E₀ F r T
    hσE hE hF hT hz₁ hz₂
  have hσ : σ₁ = σ₂ := by
    apply mul_right_cancel₀ (Real.sqrt_pos.mpr hT).ne'
    rw [hs₁, hs₂, hz]
  refine ⟨?_, hσ⟩
  rw [hcurve₁, hcurve₂, hσ, hz]

/-- Merton's two-equation calibration has exactly one positive firm-value and volatility
pair for every positive equity value, equity volatility, debt face, and maturity, with no
restriction on the real interest rate. -/
theorem calibration_existsUnique (hσE : 0 < σ_E) (hE : 0 < E₀)
    (hF : 0 < F) (hT : 0 < T) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      p.1 * Phi (bsd1 p.1 F r p.2 T)
        - F * Real.exp (-r * T) * Phi (bsd2 p.1 F r p.2 T) = E₀ ∧
      p.2 * p.1 * Phi (bsd1 p.1 F r p.2 T) = σ_E * E₀ := by
  obtain ⟨V, σ, hV, hσ, hp, hv⟩ := calibration_exists σ_E E₀ F r T hσE hE hF hT
  refine ⟨(V, σ), ⟨hV, hσ, hp, hv⟩, ?_⟩
  rintro ⟨V', σ'⟩ ⟨hV', hσ', hp', hv'⟩
  have h := calibration_unique σ_E E₀ F r T hσE hE hF hT
    hV' hσ' hV hσ hp' hv' hp hv
  exact Prod.ext h.1 h.2

/-- The actual Merton market has exactly one positive firm-value and volatility pair whose
equity price under its Girsanov pricing measure is the observed equity value and whose
volatility relation `σ_V V Φ(d₁) = σ_E E₀` holds. -/
theorem calibration_existsUnique_market {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {F m r σ_E E₀ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hF : 0 < F) (hE : 0 < E₀) (hσE : 0 < σ_E) (hT : 0 < (T : ℝ)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (market μ hWmeas p.1 m r p.2).price
        (constGirsanovMeasure hW hWmeas ((m - r) / p.2) H) (europeanCall F T) = E₀ ∧
      p.2 * p.1 * Phi (bsd1 p.1 F r p.2 T) = σ_E * E₀ := by
  obtain ⟨V, σ, hV, hσ, hp, hv⟩ :=
    calibration_exists_market hW hWmeas hTH hF hE hσE hT
  refine ⟨(V, σ), ⟨hV, hσ, hp, hv⟩, ?_⟩
  rintro ⟨V', σ'⟩ ⟨hV', hσ', hp', hv'⟩
  rw [price_europeanCall_constGirsanovMeasure hW hWmeas hTH hV hF hσ hT] at hp
  rw [price_europeanCall_constGirsanovMeasure hW hWmeas hTH hV' hF hσ' hT] at hp'
  have h := calibration_unique σ_E E₀ F r (T : ℝ) hσE hE hF hT
    hV' hσ' hV hσ hp' hv' hp hv
  exact Prod.ext h.1 h.2

/-- The positive firm-value and volatility pair matching the observed market equity price
and initial relative equity diffusion coefficient is unique. The coefficient is `equityVolatility`,
whose physical-measure interpretation is proved by `hasItoDifferential_equity_physical`. -/
theorem calibration_existsUnique_market_equityVolatility {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {F m r σ_E E₀ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hF : 0 < F) (hE : 0 < E₀) (hσE : 0 < σ_E) (hT : 0 < (T : ℝ)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (market μ hWmeas p.1 m r p.2).price
        (constGirsanovMeasure hW hWmeas ((m - r) / p.2) H) (europeanCall F T) = E₀ ∧
      equityVolatility F r p.2 p.1 T = σ_E := by
  obtain ⟨p, ⟨hV, hσ, hprice, hvol⟩, huniq⟩ :=
    calibration_existsUnique_market hW hWmeas (m := m) (r := r) hTH hF hE hσE hT
  have hcoefficient := equityVolatility_mul_market_price hW hWmeas (m := m) (r := r)
    hTH hV hF hσ hT
  rw [hprice, hvol] at hcoefficient
  have hnormalized := mul_right_cancel₀ hE.ne' hcoefficient
  refine ⟨p, ⟨hV, hσ, hprice, hnormalized⟩, ?_⟩
  rintro q ⟨hVq, hσq, hpriceq, hvolq⟩
  apply huniq q
  refine ⟨hVq, hσq, hpriceq, ?_⟩
  have hcoefficientq := equityVolatility_mul_market_price hW hWmeas (m := m) (r := r)
    hTH hVq hF hσq hT
  rw [hpriceq, hvolq] at hcoefficientq
  exact hcoefficientq.symm

end MathFinLib.Contracts.Merton
