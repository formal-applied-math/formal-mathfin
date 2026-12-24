/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian half-line moments and inverse-square tails

Integrating the first four monomials against a Gaussian gives a closed integral for a cubic
polynomial envelope on the positive half-line. Beyond a positive cutoff, an inverse-square
weight gives a separate bound in terms of the total Gaussian mass.

## Main definitions

* `gaussianHalfMoment` integrates a monomial against a Gaussian on the positive half-line.
* `centralFrequencyEnvelope` weights a cubic polynomial by Gaussian damping.

## Main results

* `integral_Ioi_gaussian_div_sq_le` bounds the inverse-square-weighted Gaussian tail.
* `integrableOn_gaussianHalfMoment` gives integrability for every natural moment order.
* `gaussianHalfMoment_zero` evaluates the half-line Gaussian mass.
* `gaussianHalfMoment_one` evaluates the first moment as the reciprocal of twice the damping.
* `gaussianHalfMoment_two` expresses the second moment in terms of the Gaussian mass.
* `gaussianHalfMoment_three` expresses the third moment in terms of the first.
* `centralFrequencyEnvelope_nonneg` is nonnegative on the positive half-line.
* `integrableOn_centralFrequencyEnvelope` gives integrability for positive damping.
* `integral_Ioi_centralFrequencyEnvelope` integrates the envelope using four Gaussian moments.
* `setIntegral_le_centralFrequencyEnvelope` bounds an integral on a subset by the envelope integral.

## References

* [F. Olver et al., *NIST Handbook of Mathematical Functions*][DLMF], §§5.2, 5.4.

## Tags

Gaussian integrals, gamma function, half-line moments, frequency tails, MSC 28A25
-/

@[expose] public section

namespace GaussianTailIntegral

open MeasureTheory Set

/-- Above a positive cutoff the inverse-square weight is at most its value at
the cutoff. Multiplying by the Gaussian half-line integral bounds the weighted tail. -/
theorem integral_Ioi_gaussian_div_sq_le {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    (∫ t : ℝ in Ioi c, Real.exp (-γ * t ^ 2) / t ^ 2) ≤
      (c ^ 2)⁻¹ * (Real.sqrt (Real.pi / γ) / 2) := by
  let F := fun t : ℝ ↦ Real.exp (-γ * t ^ 2) / t ^ 2
  let G := fun t : ℝ ↦ (c ^ 2)⁻¹ * Real.exp (-γ * t ^ 2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq hγ).const_mul _
  have hnonneg (t : ℝ) : 0 ≤ F t := by dsimp [F]; positivity
  have hle (t : ℝ) (ht : t ∈ Ioi c) : F t ≤ G t := by
    have ht' : c < t := ht
    have hsq : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc.le ht'.le 2
    dsimp only [F, G]
    calc
      _ ≤ Real.exp (-γ * t ^ 2) / c ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hsq
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  have hm : Measurable F := by dsimp [F]; fun_prop
  have hF : IntegrableOn F (Ioi c) := by
    refine Integrable.mono' hG.integrableOn hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hnonneg t)]
    exact hle t ht
  change (∫ t in Ioi c, F t) ≤ _
  calc
    _ ≤ ∫ t in Ioi c, G t := setIntegral_mono_on hF hG.integrableOn measurableSet_Ioi hle
    _ ≤ ∫ t in Ioi 0, G t :=
      setIntegral_mono_set hG.integrableOn (ae_of_all _ fun t ↦ by dsimp [G]; positivity)
        (ae_of_all volume fun _ ht ↦ Ioi_subset_Ioi hc.le ht)
    _ = _ := by simp only [G, integral_const_mul, integral_gaussian_Ioi]

end GaussianTailIntegral

namespace MathFinLib

open MeasureTheory Set

/-- The integral of `t^j exp(-κ t²)` over the positive half-line. -/
noncomputable def gaussianHalfMoment (κ : ℝ) (j : ℕ) : ℝ :=
  ∫ t : ℝ in Ioi 0, t ^ j * Real.exp (-κ * t ^ 2)

/-- Every natural-order Gaussian moment is integrable on the positive half-line. -/
theorem integrableOn_gaussianHalfMoment {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ j * Real.exp (-κ * t ^ 2)) (Ioi 0) := by
  simpa only [Real.rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_sq hκ (s := (j : ℝ))
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg j))

private theorem gaussianHalfMoment_eq_gamma {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    gaussianHalfMoment κ j =
      κ ^ (-((j : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((j : ℝ) + 1) / 2) := by
  simpa only [gaussianHalfMoment, Real.rpow_natCast, Real.rpow_two] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (j : ℝ)) two_pos
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg j)) hκ

/-- The zeroth half-line moment equals the half Gaussian integral. -/
theorem gaussianHalfMoment_zero {κ : ℝ} (hκ : 0 < κ) :
    gaussianHalfMoment κ 0 = Real.sqrt Real.pi / (2 * Real.sqrt κ) := by
  rw [gaussianHalfMoment, integral_congr_ae (ae_of_all _ fun t ↦ by rw [pow_zero, one_mul]),
    integral_gaussian_Ioi, Real.sqrt_div' _ hκ.le]
  ring

/-- The first half-line moment is the inverse of twice the damping parameter. -/
theorem gaussianHalfMoment_one {κ : ℝ} (hκ : 0 < κ) :
    gaussianHalfMoment κ 1 = 1 / (2 * κ) := by
  rw [gaussianHalfMoment_eq_gamma hκ]
  norm_num [Real.rpow_neg_one, Real.Gamma_one]

/-- The second half-line moment is the zeroth divided by twice the damping parameter. -/
theorem gaussianHalfMoment_two {κ : ℝ} (hκ : 0 < κ) :
    gaussianHalfMoment κ 2 = Real.sqrt Real.pi / (4 * κ * Real.sqrt κ) := by
  have hpow : κ ^ (-(1 + 1 / 2) : ℝ) = (κ * Real.sqrt κ)⁻¹ := by
    rw [Real.rpow_neg hκ.le, Real.rpow_add hκ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [gaussianHalfMoment_eq_gamma hκ]
  rw [show -((↑(2 : ℕ) : ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, hpow,
    show ((↑(2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hκsqrt : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  field_simp
  ring

/-- The third half-line moment is the first divided by the damping parameter. -/
theorem gaussianHalfMoment_three {κ : ℝ} (hκ : 0 < κ) :
    gaussianHalfMoment κ 3 = 1 / (2 * κ ^ 2) := by
  have hpow : κ ^ (-2 : ℝ) = (κ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hκ.le, Real.rpow_two]
  have hΓ : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  rw [gaussianHalfMoment_eq_gamma hκ]
  norm_num [hpow, hΓ]

/-- The cubic Gaussian envelope after dividing the central error by frequency. -/
noncomputable def centralFrequencyEnvelope (D M κ t : ℝ) : ℝ :=
  (D + (M ^ 2 / 2) * t + (M / 3) * t ^ 2 + (3 / 16) * t ^ 3) *
    Real.exp (-κ * t ^ 2)

private theorem centralFrequencyEnvelope_expand (D M κ : ℝ) :
    centralFrequencyEnvelope D M κ =
      fun t ↦ D * (t ^ 0 * Real.exp (-κ * t ^ 2)) +
        (M ^ 2 / 2) * (t ^ 1 * Real.exp (-κ * t ^ 2)) +
        (M / 3) * (t ^ 2 * Real.exp (-κ * t ^ 2)) +
        (3 / 16) * (t ^ 3 * Real.exp (-κ * t ^ 2)) := by
  funext t
  unfold centralFrequencyEnvelope
  ring

/-- The central Gaussian envelope is nonnegative at nonnegative frequencies. -/
theorem centralFrequencyEnvelope_nonneg {D M κ t : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ht : 0 ≤ t) : 0 ≤ centralFrequencyEnvelope D M κ t := by
  unfold centralFrequencyEnvelope
  positivity

/-- The central Gaussian envelope is integrable over positive frequencies. -/
theorem integrableOn_centralFrequencyEnvelope {κ : ℝ} (hκ : 0 < κ) (D M : ℝ) :
    IntegrableOn (centralFrequencyEnvelope D M κ) (Ioi 0) := by
  rw [centralFrequencyEnvelope_expand]
  exact ((((integrableOn_gaussianHalfMoment hκ 0).const_mul D).add
    ((integrableOn_gaussianHalfMoment hκ 1).const_mul (M ^ 2 / 2))).add
    ((integrableOn_gaussianHalfMoment hκ 2).const_mul (M / 3))).add
    ((integrableOn_gaussianHalfMoment hκ 3).const_mul (3 / 16))

/-- Integrating the envelope gives a weighted sum of the first four half-line moments. -/
theorem integral_Ioi_centralFrequencyEnvelope {κ : ℝ} (hκ : 0 < κ) (D M : ℝ) :
    (∫ t : ℝ in Ioi 0, centralFrequencyEnvelope D M κ t) =
      D * gaussianHalfMoment κ 0 + (M ^ 2 / 2) * gaussianHalfMoment κ 1 +
        (M / 3) * gaussianHalfMoment κ 2 + (3 / 16) * gaussianHalfMoment κ 3 := by
  have h0 := (integrableOn_gaussianHalfMoment hκ 0).const_mul D
  have h1 := (integrableOn_gaussianHalfMoment hκ 1).const_mul (M ^ 2 / 2)
  have h2 := (integrableOn_gaussianHalfMoment hκ 2).const_mul (M / 3)
  have h3 := (integrableOn_gaussianHalfMoment hκ 3).const_mul (3 / 16)
  have hsum := integral_add ((h0.add h1).add h2) h3
  have hfirstThree := integral_add (h0.add h1) h2
  simp only [Pi.add_apply] at hsum hfirstThree
  rw [centralFrequencyEnvelope_expand]
  dsimp only
  rw [hsum, hfirstThree, integral_add h0 h1]
  simp only [integral_const_mul, gaussianHalfMoment]

/-- The integral of an integrable function bounded by the envelope on a measurable
subset of the positive half-line is at most the full envelope integral. -/
theorem setIntegral_le_centralFrequencyEnvelope {κ D M : ℝ} (hκ : 0 < κ)
    (hD : 0 ≤ D) (hM : 0 ≤ M) {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : s ⊆ Ioi 0) (hf : IntegrableOn f s)
    (hle : ∀ t ∈ s, f t ≤ centralFrequencyEnvelope D M κ t) :
    (∫ t in s, f t) ≤ D * gaussianHalfMoment κ 0 + (M ^ 2 / 2) * gaussianHalfMoment κ 1 +
      (M / 3) * gaussianHalfMoment κ 2 + (3 / 16) * gaussianHalfMoment κ 3 := by
  have henv := integrableOn_centralFrequencyEnvelope hκ D M
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] centralFrequencyEnvelope D M κ :=
    (ae_restrict_mem measurableSet_Ioi).mono
      (fun _ ht ↦ centralFrequencyEnvelope_nonneg hD hM (le_of_lt ht))
  calc
    _ ≤ ∫ t in s, centralFrequencyEnvelope D M κ t :=
      setIntegral_mono_on hf (henv.mono_set hpos) hs hle
    _ ≤ ∫ t : ℝ in Ioi 0, centralFrequencyEnvelope D M κ t :=
      setIntegral_mono_set henv hnonneg (ae_of_all volume fun _ ht ↦ hpos ht)
    _ = _ := integral_Ioi_centralFrequencyEnvelope hκ D M

end MathFinLib
