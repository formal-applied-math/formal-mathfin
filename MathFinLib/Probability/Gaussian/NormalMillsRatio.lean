/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# A strict normal Mills-ratio inequality

The variance of a normal distribution restricted to a nonempty half-line is strictly
positive. Expanding its centered second moment gives the division-free inequality
`φ(x)^2 + x φ(x) Φ(x) < Φ(x)^2`. It controls the derivative of the inverse Mills ratio
and supplies the strict sign needed for uniqueness of Merton calibration.

## Main results

* `gaussianPDFReal_sq_add_mul_Phi_lt`: the strict inequality obtained from the positive
  integral of a centered square on the reflected normal tail.

## References

* [N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions,
  Vol. 1*][JohnsonKotzBalakrishnan1994]

## Tags

Mills ratio, truncated normal variance, Gaussian tail, MSC 60E05, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- Strict positivity of the centered normal-tail second moment, written without division. -/
theorem gaussianPDFReal_sq_add_mul_Phi_lt (x : ℝ) :
    (gaussianPDFReal 0 1 x) ^ 2 + x * gaussianPDFReal 0 1 x * Phi x < Phi x ^ 2 := by
  let c := gaussianPDFReal 0 1 x / Phi x
  let f : ℝ → ℝ := fun y ↦ (y - c) ^ 2 * gaussianPDFReal 0 1 y
  have h0 := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi (-x))
  have h1 := integrable_id_mul_gaussianPDFReal_volume.integrableOn (s := Ioi (-x))
  have h2 := integrable_sq_mul_gaussianPDFReal_volume.integrableOn (s := Ioi (-x))
  have hf : IntegrableOn f (Ioi (-x)) volume := by
    refine ((h2.sub (h1.const_mul (2 * c))).add (h0.const_mul (c ^ 2))).congr ?_
    exact Eventually.of_forall fun y ↦ by dsimp [f]; ring
  have hfcont : Continuous f :=
    ((continuous_id.sub continuous_const).pow 2).mul (continuous_gaussianPDFReal 0 1)
  have hpos : 0 < ∫ y in Ioi (-x), f y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)) hf).2
    apply IsOpen.measure_pos volume (hfcont.isOpen_support.inter isOpen_Ioi)
    refine ⟨max (-x) c + 1, ?_, ?_⟩
    · change (max (-x) c + 1 - c) ^ 2 * gaussianPDFReal 0 1 (max (-x) c + 1) ≠ 0
      apply mul_ne_zero
      · apply pow_ne_zero
        have := le_max_right (-x) c
        linarith
      · exact (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    · change -x < max (-x) c + 1
      have := le_max_left (-x) c
      linarith
  have hvalue : (∫ y in Ioi (-x), f y) =
      Phi x - x * gaussianPDFReal 0 1 x - 2 * c * gaussianPDFReal 0 1 x +
        c ^ 2 * Phi x := by
    calc
      _ = ∫ y in Ioi (-x),
          (y ^ 2 * gaussianPDFReal 0 1 y - 2 * c * (y * gaussianPDFReal 0 1 y)) +
            c ^ 2 * gaussianPDFReal 0 1 y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y ↦ by dsimp [f]; ring
      _ = _ := by
        have hadd := integral_add (h2.sub (h1.const_mul (2 * c))) (h0.const_mul (c ^ 2))
        have hsub := integral_sub h2 (h1.const_mul (2 * c))
        simp only [Pi.sub_apply] at hadd hsub
        rw [hadd, hsub, integral_const_mul, integral_const_mul,
          integral_sq_mul_gaussianPDFReal_Ioi, integral_id_mul_gaussianPDFReal_Ioi,
          integral_gaussianPDFReal_Ioi, gaussianPDFReal_zero_one_neg, Phi_neg]
        ring
  rw [hvalue] at hpos
  have hc : c * Phi x = gaussianPDFReal 0 1 x := div_mul_cancel₀ _ (Phi_pos x).ne'
  have hid : (Phi x - x * gaussianPDFReal 0 1 x - 2 * c * gaussianPDFReal 0 1 x +
      c ^ 2 * Phi x) * Phi x =
      Phi x ^ 2 - x * gaussianPDFReal 0 1 x * Phi x - (gaussianPDFReal 0 1 x) ^ 2 := by
    calc
      _ = Phi x ^ 2 - x * gaussianPDFReal 0 1 x * Phi x -
          2 * (c * Phi x) * gaussianPDFReal 0 1 x + (c * Phi x) ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  have h := mul_pos hpos (Phi_pos x)
  rw [hid] at h
  linarith

end MathFinLib
