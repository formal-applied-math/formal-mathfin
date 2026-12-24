/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Probability.Fourier.GaussianFrequencyIntegrals
public import MathFinLib.Probability.Fourier.SignedRowTail
public import MathFinLib.Probability.Fourier.SignedStepTaylor
public import MathFinLib.Probability.Fourier.SmoothedPutInversion
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integrated characteristic-function error for a signed row

On the central lattice cell, a Gaussian damping factor controls the error from taking the
`n`-th power of the one-step characteristic function. The drift and variance errors bound
the remaining Gaussian comparison. Integration over the central cell and summation over the
tails give an explicit inverse-step bound for the weighted characteristic-function difference.

## Main definitions

* `signedStep` is the characteristic function of a single signed step at the scaled frequency.
* `matchingGaussianStep` is the characteristic function of the Gaussian with matching step moments.
* `gaussianCharacteristic` is the characteristic function for given Gaussian mean and variance.

## Main results

* `norm_signedStep_pow_sub_matchingGaussianStep_pow_le` bounds the central error of the matched row.
* `matchingGaussianStep_pow_eq` expresses the Gaussian step power in terms of the row moments.
* `norm_signedStep_pow_sub_gaussianCharacteristic_le` includes the row mean and variance errors.
* `integrableOn_norm_div_sq` gives integrability of a bounded norm with an inverse-square weight.
* `integral_signedRow_spectrum_le` bounds the weighted spectral integral by a constant over n.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §26, on characteristic functions.

## Tags

characteristic functions, two-point distributions, Gaussian approximation, MSC 60E10, MSC 60F05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set

/-- Characteristic function of a signed two-point step with bias `w`. -/
noncomputable def signedStep (w u : ℝ) : ℂ :=
  (Real.cos u : ℂ) + (w * Real.sin u : ℝ) * Complex.I

/-- Characteristic function of a Gaussian step with the same mean and variance. -/
noncomputable def matchingGaussianStep (w u : ℝ) : ℂ :=
  Complex.exp ((↑(w * u) : ℂ) * Complex.I) * (Real.exp (-(1 - w ^ 2) * u ^ 2 / 2) : ℝ)

private theorem norm_matchingGaussianStep (w u : ℝ) :
    ‖matchingGaussianStep w u‖ = Real.exp (-(1 - w ^ 2) * u ^ 2 / 2) := by
  unfold matchingGaussianStep
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg (Real.exp_nonneg _),
    one_mul]

/-- The centered one-step estimate propagates to the CRR row with the exact inverse-step
coefficient and a Gaussian factor on the central band. -/
theorem norm_signedStep_pow_sub_matchingGaussianStep_pow_le
    (w a t V M : ℝ) (n : ℕ)
    (ha : 0 < a) (hn : 2 ≤ n) (hV : (n : ℝ) * a ^ 2 = V)
    (hw : |w| ≤ 1 / 2) (hSmallBias : |w| ≤ M * a) (hcell : |a * t| ≤ Real.pi / 2)
    (hstep : ‖signedStep w (a * t) - matchingGaussianStep w (a * t)‖ ≤
      |w| * |a * t| ^ 3 / 3 + 3 * |a * t| ^ 4 / 16) :
    ‖signedStep w (a * t) ^ n - matchingGaussianStep w (a * t) ^ n‖ ≤
      V ^ 2 / n * (M * |t| ^ 3 / 3 + 3 * |t| ^ 4 / 16) *
        Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2) := by
  let β := (3 / 2) * (a * t / Real.pi) ^ 2
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hz : ‖signedStep w (a * t)‖ ≤ Real.exp (-β) := by
    have h := norm_signedStepCharFun_pow_le_gaussian w (a * t) 0 1 hw (by simpa using hcell)
    simpa [signedStep, β, neg_mul] using h
  have hq : ‖matchingGaussianStep w (a * t)‖ ≤ Real.exp (-β) := by
    rw [norm_matchingGaussianStep]
    apply Real.exp_le_exp.mpr
    have hw2 : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w) hw 2
    have hp2 : (2 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 2
    have hp : (3 / 2 : ℝ) / Real.pi ^ 2 ≤ (1 - w ^ 2) / 2 := calc
      _ ≤ (3 / 2 : ℝ) / 2 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
      _ ≤ _ := by linarith
    have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg (a * t))
    dsimp only [β]
    rw [div_pow]
    linarith only [show (3 / 2 : ℝ) * ((a * t) ^ 2 / Real.pi ^ 2) ≤
      (1 - w ^ 2) * (a * t) ^ 2 / 2 from by convert hh using 1 <;> ring]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdamp : Real.exp (-β) ^ (n - 1) ≤
      Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -((n : ℝ) / 2 * β) := by
        have he := mul_le_mul_of_nonneg_right hn1 hβ
        linarith only [he]
      _ = _ := by dsimp [β]; rw [← hV]; ring
  have hscale : (n : ℝ) * a ^ 4 = V ^ 2 / n := by
    rw [← hV]
    field_simp [hnR.ne']
  have hpoly : (n : ℝ) * ‖signedStep w (a * t) - matchingGaussianStep w (a * t)‖ ≤
      V ^ 2 / n * (M * |t| ^ 3 / 3 + 3 * |t| ^ 4 / 16) := by
    apply (mul_le_mul_of_nonneg_left hstep hnR.le).trans
    rw [abs_mul, abs_of_pos ha]
    have hlocal : |w| * (a * |t|) ^ 3 / 3 + 3 * (a * |t|) ^ 4 / 16 ≤
        (M * a) * (a * |t|) ^ 3 / 3 + 3 * (a * |t|) ^ 4 / 16 := by
      gcongr
    calc
      _ ≤ (n : ℝ) * ((M * a) * (a * |t|) ^ 3 / 3 + 3 * (a * |t|) ^ 4 / 16) :=
        mul_le_mul_of_nonneg_left hlocal hnR.le
      _ = ((n : ℝ) * a ^ 4) * (M * |t| ^ 3 / 3 + 3 * |t| ^ 4 / 16) := by ring
      _ = _ := by rw [hscale]
  calc
    _ ≤ (n : ℝ) * ‖signedStep w (a * t) - matchingGaussianStep w (a * t)‖ *
        Real.exp (-β) ^ (n - 1) :=
      Complex.norm_pow_sub_pow_le_of_norm_le n hz hq
    _ ≤ _ := mul_le_mul hpoly hdamp (pow_nonneg (Real.exp_nonneg _) _)
      ((mul_nonneg hnR.le (norm_nonneg _)).trans hpoly)

/-- Angular characteristic function of a real Gaussian with mean `m` and variance `v`. -/
noncomputable def gaussianCharacteristic (m v t : ℝ) : ℂ :=
  Complex.exp ((↑(m * t) : ℂ) * Complex.I - ((v * t ^ 2 / 2 : ℝ) : ℂ))

/-- Under the CRR scaling, the matched one-step Gaussian raised to the row length has
the row mean and the row variance in its characteristic exponent. -/
theorem matchingGaussianStep_pow_eq (w a t V : ℝ) (n : ℕ) (hV : (n : ℝ) * a ^ 2 = V) :
    matchingGaussianStep w (a * t) ^ n =
      gaussianCharacteristic ((n : ℝ) * a * w) (V * (1 - w ^ 2)) t := by
  rw [matchingGaussianStep, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, gaussianCharacteristic, ← hV]
  congr 1
  push_cast
  ring

/-- The matched-row comparison and the calibrated Gaussian parameters give a single
central-frequency bound with the explicit first-order coefficient. -/
theorem norm_signedStep_pow_sub_gaussianCharacteristic_le
    (w a t V M m D : ℝ) (n : ℕ)
    (ha : 0 < a) (hn : 2 ≤ n) (hV : (n : ℝ) * a ^ 2 = V)
    (hw : |w| ≤ 1 / 2) (hSmallBias : |w| ≤ M * a) (hcell : |a * t| ≤ Real.pi / 2)
    (hMean : |(n : ℝ) * a * w - m| ≤ D * (V ^ 2 / n))
    (hVar : V - V * (1 - w ^ 2) ≤ M ^ 2 * (V ^ 2 / n)) :
    ‖signedStep w (a * t) ^ n - gaussianCharacteristic m V t‖ ≤
      (V ^ 2 / n) * (D * |t| + (M ^ 2 / 2) * t ^ 2 + (M / 3) * |t| ^ 3 +
        (3 / 16) * t ^ 4) * Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2) := by
  let v := V * (1 - w ^ 2)
  let m₀ := (n : ℝ) * a * w
  let A := Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2)
  let z := signedStep w (a * t) ^ n
  let q := matchingGaussianStep w (a * t) ^ n
  let g := gaussianCharacteristic m V t
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hVpos : 0 < V := hV ▸ mul_pos hnR (pow_pos ha 2)
  have hstep : ‖signedStep w (a * t) - matchingGaussianStep w (a * t)‖ ≤
      |w| * |a * t| ^ 3 / 3 + 3 * |a * t| ^ 4 / 16 := by
    have he : -(1 - w ^ 2) * (a * t) ^ 2 / 2 = -((1 - w ^ 2) * (a * t) ^ 2 / 2) := by ring
    simpa only [signedStep, matchingGaussianStep, he] using
      norm_signedStepCharFun_sub_matchingGaussian_le w (a * t) hw
  have hrow : ‖z - q‖ ≤ (V ^ 2 / n) * (M * |t| ^ 3 / 3 + 3 * |t| ^ 4 / 16) * A :=
    norm_signedStep_pow_sub_matchingGaussianStep_pow_le w a t V M n
      ha hn hV hw hSmallBias hcell hstep
  have hv : v ≤ V := mul_le_of_le_one_right hVpos.le (by linarith [sq_nonneg w])
  have hw2 : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hVlow : 3 * V / 4 ≤ v := by
    have h3 : (3 / 4 : ℝ) ≤ 1 - w ^ 2 := by linarith
    have hh := mul_le_mul_of_nonneg_left h3 hVpos.le
    dsimp only [v]
    linarith only [hh]
  have hG : ‖q - g‖ ≤ (|m₀ - m| * |t| + (V - v) * t ^ 2 / 2) *
      Real.exp (-(v * t ^ 2 / 2)) := by
    rw [show q = gaussianCharacteristic m₀ v t from matchingGaussianStep_pow_eq w a t V n hV]
    exact Complex.norm_gaussianCharacteristic_sub_le m₀ m v V t hv
  have hPoly : |m₀ - m| * |t| + (V - v) * t ^ 2 / 2 ≤
      (V ^ 2 / n) * (D * |t| + (M ^ 2 / 2) * t ^ 2) := by
    calc
      _ ≤ (D * (V ^ 2 / n)) * |t| + (M ^ 2 * (V ^ 2 / n)) * t ^ 2 / 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hMean (abs_nonneg _))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVar (sq_nonneg _))
            (by norm_num))
      _ = _ := by ring
  have hDecay : Real.exp (-(v * t ^ 2 / 2)) ≤ A := by
    apply Real.exp_le_exp.mpr
    have hp2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hκ : 3 * V / (4 * Real.pi ^ 2) ≤ v / 2 := calc
      _ = (3 * V / 4) / Real.pi ^ 2 := by rw [div_div]
      _ ≤ (3 * V / 4) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hp2
      _ ≤ _ := div_le_div_of_nonneg_right hVlow (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hκ (sq_nonneg t)
    linarith only [hmul]
  have hG' : ‖q - g‖ ≤ (V ^ 2 / n) * (D * |t| + (M ^ 2 / 2) * t ^ 2) * A := by
    refine hG.trans (mul_le_mul hPoly hDecay (Real.exp_nonneg _) ?_)
    exact (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg _)) (by norm_num))).trans hPoly
  change ‖z - g‖ ≤ _
  calc
    _ ≤ ‖z - q‖ + ‖q - g‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - q) (q - g)
    _ ≤ (V ^ 2 / n) * (M * |t| ^ 3 / 3 + 3 * |t| ^ 4 / 16) * A +
        (V ^ 2 / n) * (D * |t| + (M ^ 2 / 2) * t ^ 2) * A := add_le_add hrow hG'
    _ = _ := by
      have h4 : |t| ^ 4 = t ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
      dsimp only [A]
      rw [h4]
      ring

/-- A measurable complex function bounded by one has integrable norm against
the inverse-square weight on a positive half-line bounded away from zero. -/
theorem integrableOn_norm_div_sq {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hm : Measurable f) (hbound : ∀ t, ‖f t‖ ≤ 1) :
    IntegrableOn (fun t ↦ ‖f t‖ / t ^ 2) (Ioi c) := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc
  have hm' : Measurable (fun t ↦ ‖f t‖ / t ^ 2) := hm.norm.div (by fun_prop)
  refine Integrable.mono' hi hm'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hc.trans ht
  have hp : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    norm_cast
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg t)), hp, ← one_div]
  exact div_le_div_of_nonneg_right (hbound t) (sq_nonneg _)

private theorem norm_gaussianCharacteristic (m V t : ℝ) :
    ‖gaussianCharacteristic m V t‖ = Real.exp (-(V / 2) * t ^ 2) := by
  unfold gaussianCharacteristic
  rw [Complex.norm_exp, Complex.sub_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, zero_sub]
  congr 1
  ring

private theorem central_weighted_envelope
    (u w a V M m D : ℝ) (n : ℕ) (hu : 0 < u) (ha : 0 < a) (hn : 2 ≤ n)
    (hV : (n : ℝ) * a ^ 2 = V) (hw : |w| ≤ 1 / 2) (hSmallBias : |w| ≤ M * a)
    (hcell : |a * u| ≤ Real.pi / 2) (hMean : |(n : ℝ) * a * w - m| ≤ D * (V ^ 2 / n))
    (hVar : V - V * (1 - w ^ 2) ≤ M ^ 2 * (V ^ 2 / n)) :
    ‖signedStep w (a * u) ^ n - gaussianCharacteristic m V u‖ /
        (u * Real.sqrt (1 + u ^ 2)) ≤
      (V ^ 2 / n) * ((D + (M ^ 2 / 2) * u + (M / 3) * u ^ 2 + (3 / 16) * u ^ 3) *
        Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * u ^ 2)) := by
  have h := norm_signedStep_pow_sub_gaussianCharacteristic_le w a u V M m D n
    ha hn hV hw hSmallBias hcell hMean hVar
  rw [abs_of_pos hu] at h
  calc
    _ ≤ ‖signedStep w (a * u) ^ n - gaussianCharacteristic m V u‖ / u := by
      apply div_le_div_of_nonneg_left (norm_nonneg _) hu
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left
          (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg u] : (1 : ℝ) ^ 2 ≤ 1 + u ^ 2))
          hu.le
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right h hu.le).trans_eq ?_
      field_simp [hu.ne']

/-- Under the central calibration and the two characteristic-law identities, the
positive-frequency integral has a central Gaussian polynomial term and two explicit tails. -/
theorem integral_signedRow_spectrum_le
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    (w a V M m D : ℝ) (n : ℕ) (ha : 0 < a) (hn : 2 ≤ n)
    (hV : (n : ℝ) * a ^ 2 = V) (hw : |w| ≤ 1 / 2) (hSmallBias : |w| ≤ M * a)
    (hMean : |(n : ℝ) * a * w - m| ≤ D * (V ^ 2 / n))
    (hVar : V - V * (1 - w ^ 2) ≤ M ^ 2 * (V ^ 2 / n))
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hCharμ : ∀ t, charFun μ t = signedStep w (a * t) ^ n)
    (hCharν : ∀ t, charFun ν t = gaussianCharacteristic m V t)
    (hEnv : IntegrableOn (fun t : ℝ ↦
      (D + (M ^ 2 / 2) * t + (M / 3) * t ^ 2 + (3 / 16) * t ^ 3) *
        Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2)) (Ioi 0)) :
    (∫ t : ℝ in Ioi 0, ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2))) ≤
      (V ^ 2 / n) * (∫ t : ℝ in Ioi 0,
        (D + (M ^ 2 / 2) * t + (M / 3) * t ^ 2 + (3 / 16) * t ^ 3) *
          Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2)) +
      (8 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / ((3 / 2) * (V / Real.pi ^ 2))) +
      (4 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / (2 * V)) := by
  let c := Real.pi / a / 2
  let W := fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2))
  let E := fun t : ℝ ↦ (D + (M ^ 2 / 2) * t + (M / 3) * t ^ 2 + (3 / 16) * t ^ 3) *
    Real.exp (-(3 * V / (4 * Real.pi ^ 2)) * t ^ 2)
  let R := fun t : ℝ ↦ ‖charFun μ t‖ / t ^ 2
  let G := fun t : ℝ ↦ ‖charFun ν t‖ / t ^ 2
  have hc : 0 < c := half_pos (div_pos Real.pi_pos ha)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hVpos : 0 < V := hV ▸ mul_pos hnR (pow_pos ha 2)
  have hI : IntegrableOn W (Ioi (0 : ℝ)) := by
    have hs := (CDFIndicatorTransform.integrable_smoothedPutSpectrum μ ν hμ hν).norm
    refine hs.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [CDFIndicatorTransform.norm_smoothedPutSpectrum, abs_of_pos ht]
  have hR : IntegrableOn R (Ioi c) := by
    have hm : Measurable (charFun μ) := by
      rw [funext hCharμ]
      unfold signedStep
      fun_prop
    exact integrableOn_norm_div_sq hc hm fun t ↦ norm_charFun_le_one t
  have hG : IntegrableOn G (Ioi c) := by
    have hm : Measurable (charFun ν) := by
      rw [funext hCharν]
      unfold gaussianCharacteristic
      fun_prop
    exact integrableOn_norm_div_sq hc hm fun t ↦ norm_charFun_le_one t
  have hCenterNonneg (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ (V ^ 2 / n) * E t := by
    have ht' : 0 ≤ t := ht.le
    dsimp [E]
    positivity
  have hCentral : (∫ t : ℝ in Ioc (0 : ℝ) c, W t) ≤
      (V ^ 2 / n) * ∫ t : ℝ in Ioi 0, E t := by
    let B := fun t ↦ (V ^ 2 / n) * E t
    have hB : IntegrableOn B (Ioi 0) := Integrable.const_mul hEnv _
    have hSub : Ioc (0 : ℝ) c ⊆ Ioi 0 := Ioc_subset_Ioi_self
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) c, B t := by
        apply setIntegral_mono_on (hI.mono_set hSub) (hB.mono_set hSub) measurableSet_Ioc
        intro t ht
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ c := ht.2
        have hcut : a * c = Real.pi / 2 := by dsimp [c]; field_simp [ha.ne']
        have hcell : |a * t| ≤ Real.pi / 2 := by
          rw [abs_of_pos (mul_pos ha ht0), ← hcut]
          exact mul_le_mul_of_nonneg_left ht1 ha.le
        dsimp only [W, B, E]
        rw [hCharμ, hCharν]
        exact central_weighted_envelope t w a V M m D n ht0 ha hn hV hw hSmallBias hcell hMean hVar
      _ ≤ ∫ t in Ioi (0 : ℝ), B t := by
        apply setIntegral_mono_set hB ?_
          (ae_of_all volume fun _ ht ↦ hSub ht)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] using hCenterNonneg
      _ = _ := integral_const_mul _ _
  have hTail : (∫ t in Ioi c, W t) ≤ (∫ t in Ioi c, R t) + ∫ t in Ioi c, G t := by
    rw [← integral_add hR hG]
    apply setIntegral_mono_on (hI.mono_set (Ioi_subset_Ioi hc.le)) (hR.add hG) measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := hc.trans ht
    dsimp only [W, R, G]
    calc
      _ ≤ ‖charFun μ t - charFun ν t‖ / t ^ 2 := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos ht0 _)
        simpa only [pow_two] using
          mul_le_mul_of_nonneg_left
            (Real.le_sqrt_of_sq_le (by linarith only : t ^ 2 ≤ 1 + t ^ 2)) ht0.le
      _ ≤ (‖charFun μ t‖ + ‖charFun ν t‖) / t ^ 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)
      _ = _ := add_div _ _ _
  have hRBound : (∫ t in Ioi c, R t) ≤
      (8 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / ((3 / 2) * (V / Real.pi ^ 2))) := by
    have hReq : R = fun t ↦
        ‖(Real.cos (a * t) : ℂ) + (w * Real.sin (a * t) : ℝ) * Complex.I‖ ^ n / t ^ 2 := by
      funext t
      simp only [R, hCharμ, norm_pow, signedStep]
    rw [hReq] at hR ⊢
    exact integral_signedStepCharFun_pow_tail_le w a V n ha (by omega) hV hw hR
  have hGBound : (∫ t in Ioi c, G t) ≤
      (4 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / (2 * V)) := by
    have hGeq : G = fun t ↦ Real.exp (-(V / 2) * t ^ 2) / t ^ 2 := by
      funext t
      simp only [G, hCharν, norm_gaussianCharacteristic]
    rw [hGeq]
    refine (GaussianTailIntegral.integral_Ioi_gaussian_div_sq_le hc (by positivity)).trans_eq ?_
    have hScale : (c ^ 2)⁻¹ = 4 * V / (Real.pi ^ 2 * n) := by
      dsimp only [c]
      rw [← hV]
      field_simp [ha.ne', hnR.ne', Real.pi_ne_zero]
      norm_num
    have htwo : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    have hRadical : Real.sqrt (Real.pi / (V / 2)) / 2 = Real.sqrt (Real.pi / (2 * V)) := by
      calc
        _ = Real.sqrt (Real.pi / (V / 2)) / Real.sqrt 4 := by rw [htwo]
        _ = Real.sqrt ((Real.pi / (V / 2)) / 4) := (Real.sqrt_div (by positivity) _).symm
        _ = _ := by rw [div_div]; congr 2; ring
    rw [hScale, hRadical]
  have hUnion : (∫ t in Ioi (0 : ℝ), W t) =
      (∫ t in Ioc (0 : ℝ) c, W t) + ∫ t in Ioi c, W t := by
    rw [← Ioc_union_Ioi_eq_Ioi hc.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hc.le))]
  change (∫ t in Ioi (0 : ℝ), W t) ≤
    (V ^ 2 / n) * (∫ t in Ioi (0 : ℝ), E t) +
      (8 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / ((3 / 2) * (V / Real.pi ^ 2))) +
      (4 * V / (Real.pi ^ 2 * n)) * Real.sqrt (Real.pi / (2 * V))
  rw [hUnion]
  linarith only [hCentral, hTail, hRBound, hGBound]

end MathFinLib
