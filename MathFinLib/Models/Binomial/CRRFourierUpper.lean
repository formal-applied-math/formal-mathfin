/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Models.Binomial.CRRCalibration
public import MathFinLib.Models.Binomial.CRRCharFun
public import MathFinLib.Models.Binomial.CRRClosedForm
public import MathFinLib.Models.Binomial.CRRDiscreteIto
public import MathFinLib.Pricing.Fourier.StrikePutFourier
public import MathFinLib.Probability.Fourier.GaussianFrequencyIntegrals
public import MathFinLib.Probability.Fourier.SignedRowSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit inverse-step error bound for the recursive CRR call

The CRR row and the Black–Scholes log-return law have explicit characteristic functions.
Above `crrFourierCutoff`, the drift and variance estimates control their difference on the
central frequency band, and the lattice and Gaussian tail estimates control its integral
outside that band. Put–call parity transfers the resulting put bound to the recursive call.
The final bound is uniform in positive spot and proportional to discounted strike.

## Main definitions

* `crrFourierCutoff` is the first permitted step count for the Fourier bound.
* `crrFourierCoefficient` collects the central and tail constants in the price bound.

## Main results

* `crr_fourier_calibration` bounds the signed weight, mean and variance of the CRR row.
* `charFun_crrRow_signed` expresses the CRR characteristic function as a signed-step power.
* `charFun_crrGaussian` gives the characteristic function of the limiting log-return law.
* `abs_binomialPrice_call_sub_bs_le_fourier` bounds the call-price error by a spectral integral.
* `abs_binomialPrice_call_sub_bs_le_inverse_steps` gives the explicit inverse-step call-price bound.

## References

* [J. Cox, S. Ross and M. Rubinstein, *Option pricing*][CoxRossRubinstein1979], §3.
* [D. Leisen and M. Reimer, *Binomial models for option valuation*][LeisenReimer1996],
  for first-order convergence of the CRR call price.

## Tags

Cox–Ross–Rubinstein, European call, Black–Scholes, convergence rate, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

/-- The larger of the calibration cutoff and the two-step cutoff for row damping. -/
noncomputable def crrFourierCutoff (r σ T : ℝ) : ℕ :=
  max 2 (crrCalibrationCutoff r σ T)

/-- On the calibrated row, its actual variance is the uncentered variance multiplied
by one minus the squared bias, and its drift and variance meet the Fourier bounds. -/
theorem crr_fourier_calibration {r σ T : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hT : 0 < T) (hn : crrFourierCutoff r σ T ≤ n) :
    let a := σ * Real.sqrt (crrStep T n)
    let w := 2 * crrProb r σ T n - 1
    let V := σ ^ 2 * T
    let m := (r - σ ^ 2 / 2) * T
    let M := crrCalibrationScale r σ
    let D := crrCalibrationDrift r σ
    2 ≤ n ∧ 0 < a ∧ (n : ℝ) * a ^ 2 = V ∧ |w| ≤ 1 / 2 ∧ |w| ≤ M * a ∧
      |(n : ℝ) * a * w - m| ≤ D * (V ^ 2 / (n : ℝ)) ∧
      V - V * (1 - w ^ 2) ≤ M ^ 2 * (V ^ 2 / (n : ℝ)) ∧
      BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) := by
  intro a w V m M D
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnCal := (le_max_right (2 : ℕ) (crrCalibrationCutoff r σ T)).trans hn
  have hcal := crr_calibration hσ hT hnCal
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hcal.steps_pos
  have hstep : 0 < crrStep T n := div_pos hT hnR
  have ha : 0 < a := mul_pos hσ (Real.sqrt_pos.mpr hstep)
  have hV : 0 < V := mul_pos (pow_pos hσ 2) hT
  have hscale : (n : ℝ) * a ^ 2 = V := by
    dsimp only [a, V]
    rw [mul_pow, Real.sq_sqrt hstep.le, crrStep]
    field_simp [hnR.ne']
  have hw : |w| ≤ 1 / 2 := by
    dsimp only [w]
    rw [abs_le]
    constructor
    · linarith only [hcal.prob_lower]
    · linarith only [hcal.prob_upper]
  have hvarBound : V - V * (1 - w ^ 2) ≤ M ^ 2 * (V ^ 2 / (n : ℝ)) := by
    have h := (le_abs_self _).trans (crr_variance_error_le hσ hT hnCal)
    rw [mul_div_assoc] at h
    calc
      V - V * (1 - w ^ 2) = σ ^ 2 * T - 4 * σ ^ 2 * T * crrProb r σ T n *
          (1 - crrProb r σ T n) := by dsimp only [V, w]; ring
      _ ≤ _ := h
  have hwSquare : w ^ 2 ≤ (M * a) ^ 2 := by
    apply le_of_mul_le_mul_left ?_ hV
    calc
      V * w ^ 2 = V - V * (1 - w ^ 2) := by ring
      _ ≤ M ^ 2 * (V ^ 2 / (n : ℝ)) := hvarBound
      _ = V * (M * a) ^ 2 := by rw [← hscale]; field_simp [hnR.ne']
  have hM : 0 ≤ M := zero_le_one.trans (one_le_crrCalibrationScale r σ)
  have hwSmall : |w| ≤ M * a := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM ha.le)).1
    rwa [sq_abs]
  refine ⟨hn₂, ha, hscale, hw, hwSmall, ?_, hvarBound, hcal.noArb⟩
  simpa only [a, w, m, D, V, crrStep, mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using
    crr_drift_error_le hσ hT hnCal

/-- The actual risk-neutral CRR row has the characteristic function of the signed step
raised to the row length. -/
theorem charFun_crrRow_signed {r σ T : ℝ} {n : ℕ}
    (h₀ : 0 ≤ crrProb r σ T n) (h₁ : crrProb r σ T n ≤ 1) (t : ℝ) :
    charFun (convPow (crrStepMeasure r σ T n) n) t =
      ((Real.cos (σ * Real.sqrt (crrStep T n) * t) : ℂ) +
        (↑((2 * crrProb r σ T n - 1) * Real.sin (σ * Real.sqrt (crrStep T n) * t)) : ℂ) *
          Complex.I) ^ n := by
  have := isProbabilityMeasure_crrStepMeasure h₀ h₁
  simp only [charFun_convPow, charFun_crrStepMeasure t h₀ h₁, crrStepCharFun_eq, crrStep]

/-- The actual Black–Scholes Gaussian law has the corresponding characteristic exponent. -/
theorem charFun_crrGaussian {r σ T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    let m := (r - σ ^ 2 / 2) * T
    let V := σ ^ 2 * T
    charFun (gaussianReal m V.toNNReal) t =
      Complex.exp ((↑(m * t) : ℂ) * Complex.I - ((V * t ^ 2 / 2 : ℝ) : ℂ)) := by
  intro m V
  have hV : 0 ≤ V := mul_nonneg (sq_nonneg σ) hT
  rw [charFun_gaussianReal, Real.coe_toNNReal V hV]
  congr 1
  push_cast
  ring

/-- Positive-frequency characteristic-function discrepancies between the CRR and
Black–Scholes log-return laws bound the recursive call-price error uniformly in spot.
The prefactor is the discounted strike divided by `π`. -/
theorem abs_binomialPrice_call_sub_bs_le_fourier {r σ T S K : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hT : 0 < T) (hS : 0 < S) (hK : 0 < K) (hn : 0 < n)
    (hna : BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)) :
    |binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
        (fun x ↦ max (x - K) 0) n S -
      (S * Phi (bsd1 S K r σ T) - K * Real.exp (-(r * T)) * Phi (bsd2 S K r σ T))| ≤
      K * Real.exp (-(r * T)) * (Real.pi⁻¹ * ∫ t : ℝ in Ioi 0,
        ‖charFun (convPow (crrStepMeasure r σ T n) n) t -
          charFun (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal) t‖ /
            (t * Real.sqrt (1 + t ^ 2))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hRate : crrPerStepRate r T n * (n : ℝ) = r * T := by
    rw [crrPerStepRate, crrStep, mul_assoc, div_mul_cancel₀ _ hnR.ne']
  have hDiscount : -(crrPerStepRate r T n) * (n : ℝ) = -(r * T) := by
    calc
      _ = -(crrPerStepRate r T n * (n : ℝ)) := by ring
      _ = _ := congrArg Neg.neg hRate
  have hForwardDiscount : -(n : ℝ) * crrPerStepRate r T n = -(r * T) := by
    calc
      _ = -(crrPerStepRate r T n * (n : ℝ)) := by ring
      _ = _ := congrArg Neg.neg hRate
  have hp := crrUpProb_mem_Ioo hna
  have hp0 : 0 ≤ crrProb r σ T n := hp.1.le
  have hp1 : crrProb r σ T n ≤ 1 := hp.2.le
  have : IsProbabilityMeasure (crrStepMeasure r σ T n) :=
    isProbabilityMeasure_crrStepMeasure hp0 hp1
  have : IsProbabilityMeasure (convPow (crrStepMeasure r σ T n) n) :=
    convPow_isProbabilityMeasure _ n
  let payoff (x : ℝ) := max (K - x) 0
  have hMeas : Measurable payoff := by dsimp [payoff]; fun_prop
  have hPayoffBound (x : ℝ) (hx : 0 < x) : |payoff x| ≤ K := by
    change |max (K - x) 0| ≤ K
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hx.le) hK.le
  have hBin : binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
      payoff n S = Real.exp (-(r * T)) *
        ∫ x, payoff (S * Real.exp x) ∂(convPow (crrStepMeasure r σ T n) n) := by
    rw [binomialPrice_eq_integral_convPow hp0 hp1 hMeas hPayoffBound n S hS, hDiscount]
  have hBS : Real.exp (-(r * T)) * ∫ x, payoff (S * Real.exp x)
      ∂(gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal) +
        (S - K * Real.exp (-(r * T))) =
      S * Phi (bsd1 S K r σ T) - K * Real.exp (-(r * T)) * Phi (bsd2 S K r σ T) := by
    unfold payoff
    rw [exp_neg_mul_integral_put_gaussian_eq hσ hT hS hK,
      Phi_neg (bsd1 S K r σ T), Phi_neg (bsd2 S K r σ T)]
    ring
  rw [binomialPrice_callPut_parity hna n S, hForwardDiscount, ← hBS,
    add_sub_add_right_eq_sub, hBin, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  let μ := convPow (crrStepMeasure r σ T n) n
  let ν := gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal
  have hμ : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_id_convPow (memLp_id_of_ae_abs_le (crrStepMeasure_ae_abs_le r σ T n)) n).integrable
      one_le_two
  have hν : Integrable (fun x : ℝ ↦ x) ν := by
    have hId : Integrable id ν :=
      (memLp_id_gaussianReal (μ := (r - σ ^ 2 / 2) * T)
        (v := (σ ^ 2 * T).toNNReal) 1).integrable (by norm_num)
    exact hId.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hbound := CDFIndicatorTransform.abs_integral_put_sub_le_spectrum μ ν hμ hν hS hK
  let B := Real.pi⁻¹ * ∫ t : ℝ in Ioi 0, ‖charFun μ t - charFun ν t‖ /
      (t * Real.sqrt (1 + t ^ 2))
  calc
    _ ≤ Real.exp (-(r * T)) * (K * B) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
    _ = _ := by
      change Real.exp (-(r * T)) * (K * B) = K * Real.exp (-(r * T)) * B
      ring

/-- The Fourier coefficient for the CRR call rate, independent of spot and strike.
The four central terms use the evaluated Gaussian half-line moments. -/
noncomputable def crrFourierCoefficient (r σ T : ℝ) : ℝ :=
  let V := σ ^ 2 * T
  let M := crrCalibrationScale r σ
  let D := crrCalibrationDrift r σ
  let κ := 3 * V / (4 * Real.pi ^ 2)
  V ^ 2 * (D * (Real.sqrt Real.pi / (2 * Real.sqrt κ)) +
      (M ^ 2 / 2) * (1 / (2 * κ)) +
      (M / 3) * (Real.sqrt Real.pi / (4 * κ * Real.sqrt κ)) +
      (3 / 16) * (1 / (2 * κ ^ 2))) +
    (8 * V / Real.pi ^ 2) * Real.sqrt (Real.pi / ((3 / 2) * (V / Real.pi ^ 2))) +
    (4 * V / Real.pi ^ 2) * Real.sqrt (Real.pi / (2 * V))

/-- Above the explicit no-arbitrage cutoff, the error of the actual recursive CRR
European call is bounded by the discounted strike times the Fourier coefficient,
divided by π and the step count. The coefficient is uniform in positive spot. -/
theorem abs_binomialPrice_call_sub_bs_le_inverse_steps
    {r σ T S K : ℝ} {n : ℕ} (hσ : 0 < σ) (hT : 0 < T) (hS : 0 < S) (hK : 0 < K)
    (hn : crrFourierCutoff r σ T ≤ n) :
    |binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
        (fun x ↦ max (x - K) 0) n S -
      (S * Phi (bsd1 S K r σ T) - K * Real.exp (-(r * T)) * Phi (bsd2 S K r σ T))| ≤
      K * Real.exp (-(r * T)) * crrFourierCoefficient r σ T / (Real.pi * n) := by
  let a := σ * Real.sqrt (crrStep T n)
  let w := 2 * crrProb r σ T n - 1
  let V := σ ^ 2 * T
  let m := (r - σ ^ 2 / 2) * T
  let M := crrCalibrationScale r σ
  let D := crrCalibrationDrift r σ
  let κ := 3 * V / (4 * Real.pi ^ 2)
  let μ := convPow (crrStepMeasure r σ T n) n
  let ν := gaussianReal m V.toNNReal
  obtain ⟨hn₂, ha, hV, hw, hSmallBias, hMean, hVar, hna⟩ := crr_fourier_calibration hσ hT hn
  have hnpos : 0 < n := by omega
  have hVpos : 0 < V := mul_pos (pow_pos hσ 2) hT
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hM : 0 ≤ M := zero_le_one.trans (one_le_crrCalibrationScale r σ)
  have hD : 0 ≤ D := by dsimp [D, crrCalibrationDrift]; positivity
  have hp := crrUpProb_mem_Ioo hna
  have hp₀ : 0 ≤ crrProb r σ T n := hp.1.le
  have hp₁ : crrProb r σ T n ≤ 1 := hp.2.le
  have : IsProbabilityMeasure (crrStepMeasure r σ T n) :=
    isProbabilityMeasure_crrStepMeasure hp₀ hp₁
  have : IsProbabilityMeasure μ := convPow_isProbabilityMeasure _ _
  have hμ : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_id_convPow (memLp_id_of_ae_abs_le (crrStepMeasure_ae_abs_le r σ T n)) n).integrable
      one_le_two
  have hν : Integrable (fun x : ℝ ↦ x) ν := by
    have hId : Integrable id ν :=
      (memLp_id_gaussianReal (μ := m) (v := V.toNNReal) 1).integrable (by norm_num)
    exact hId.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hCharμ (t : ℝ) : charFun μ t = signedStep w (a * t) ^ n := by
    exact charFun_crrRow_signed hp₀ hp₁ t
  have hCharν (t : ℝ) : charFun ν t = gaussianCharacteristic m V t := by
    exact charFun_crrGaussian (r := r) (σ := σ) hT.le t
  let W := fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2))
  have hEnv := integrableOn_centralFrequencyEnvelope hκ D M
  have hSpec := integral_signedRow_spectrum_le μ ν hμ hν w a V M m D n ha hn₂
    hV hw hSmallBias hMean hVar hD hM hCharμ hCharν hEnv
  have hSpecRate : (∫ t in Ioi (0 : ℝ), W t) ≤ crrFourierCoefficient r σ T / n := by
    refine hSpec.trans_eq ?_
    change (V ^ 2 / n) * (∫ t : ℝ in Ioi 0, centralFrequencyEnvelope D M κ t) +
      (8 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / ((3 / 2) * (V / Real.pi ^ 2))) +
      (4 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / (2 * V)) = _
    rw [integral_Ioi_centralFrequencyEnvelope hκ, gaussianHalfMoment_zero hκ,
      gaussianHalfMoment_one hκ, gaussianHalfMoment_two hκ, gaussianHalfMoment_three hκ]
    unfold crrFourierCoefficient
    dsimp only [D, M, V, κ]
    ring
  calc
    _ ≤ K * Real.exp (-(r * T)) * (Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), W t) :=
      abs_binomialPrice_call_sub_bs_le_fourier hσ hT hS hK hnpos hna
    _ ≤ K * Real.exp (-(r * T)) * (Real.pi⁻¹ * (crrFourierCoefficient r σ T / n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSpecRate (inv_nonneg.mpr Real.pi_pos.le)) (by positivity)
    _ = _ := by ring

end MathFinLib
