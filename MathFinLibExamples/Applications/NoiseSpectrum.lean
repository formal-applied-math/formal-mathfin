/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Twice as many assets as days: what pure noise looks like

A correlation matrix is estimated for twice as many assets as there are days of data
(`c = N/T = 2`), and the returns are pure noise of variance `1`. What does the Marchenko-Pastur
law say the eigenvalues look like, and can any of them pass the upper edge that is used as the cut
between noise and signal?

Half of the mass sits at `0`, the other half is spread over `[(√2 − 1)², (√2 + 1)²]`, and the law
charges nothing above the upper edge. So an eigenvalue above the cut is not explained by this law.
For comparison, with four days per asset (`c = 1/4`) the smallest point of the support is `1/4`, so
the law has no zeros there.

The mean of the law is also the average eigenvalue of a correlation matrix with all correlations
equal to `ρ`, whatever `ρ` and the size. So the mean alone cannot tell noise from common
correlation.

This is a statement about the limit law only: that the eigenvalues of a finite sample follow it is
the Marchenko-Pastur theorem, which the library does not prove.

## Main results

* `noise_mass_zero`: the law has mass `1/2` at `0`.
* `noise_mass_bulk`: it has mass `1/2` on the interval between the edges.
* `noise_mass_above_cut`: it has no mass above the upper edge.
* `noise_floor`: apart from `0`, the smallest point of the support is the lower edge.
* `noise_mean_blind_to_correlation`: the mean of the law equals the average eigenvalue of every
  equicorrelation matrix.
* `noise_floor_four_days_per_asset`: with `c = 1/4` the smallest point of the support is `1/4`.

## References

* [Marchenko and Pastur, *Distribution of eigenvalues for some sets of random
matrices*][MarchenkoPastur1967]
* [López de Prado, *Machine Learning for Asset Managers*][LopezDePrado2020], ch. 2

## Tags

Marchenko-Pastur, denoising, correlation matrix, eigenvalue, MSC 60B20, JEL G11
-/

@[expose] public section

namespace MathFinLib.Applications.NoiseSpectrum

open MeasureTheory Set

/-- Half of the eigenvalue mass is at `0`: with more assets than days the matrix is singular. -/
theorem noise_mass_zero : mpMeasure 1 2 {0} = ENNReal.ofReal (1 / 2) := by
  rw [mpMeasure_singleton_zero]
  norm_num

/-- The other half lies between the two edges. -/
theorem noise_mass_bulk :
    mpMeasure 1 2 (Icc (mpLowerEdge 1 2) (mpUpperEdge 1 2)) = ENNReal.ofReal (1 / 2) := by
  have h : ∫⁻ x in Icc (mpLowerEdge 1 2) (mpUpperEdge 1 2), ENNReal.ofReal (mpDensity 1 2 x)
      = ENNReal.ofReal (1 / 2) := by
    rw [setLIntegral_eq_of_support_subset, lintegral_mpDensity one_ne_zero two_pos,
      min_eq_right (by norm_num), one_div]
    exact Function.support_subset_iff'.2 fun x hx ↦ by
      rw [mpDensity_of_notMem_Icc hx, ENNReal.ofReal_zero]
  have h0 : (0 : ℝ) ∉ Icc (mpLowerEdge 1 2) (mpUpperEdge 1 2) := fun h0 ↦ by
    have : mpLowerEdge 1 2 = 0 := le_antisymm h0.1 (mpLowerEdge_nonneg 1 2)
    norm_num [mpLowerEdge_eq_zero_iff one_pos] at this
  rw [mpMeasure, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc,
    indicator_of_notMem h0, smul_zero, zero_add, withDensity_apply _ measurableSet_Icc, h]

/-- Nothing lies above the upper edge. -/
theorem noise_mass_above_cut : mpMeasure 1 2 (Ioi (mpUpperEdge 1 2)) = 0 := by
  have hg := isGreatest_support_mpMeasure (σ := 1) (c := 2) one_ne_zero two_pos
  exact measure_mono_null (t := (mpMeasure 1 2).supportᶜ) (fun x hx hs ↦ (mem_Ioi.1 hx).not_ge
    (hg.2 hs)) Measure.measure_compl_support

/-- Apart from the zeros, the noise starts at the lower edge. -/
theorem noise_floor : IsLeast ((mpMeasure 1 2).support \ {0}) (mpLowerEdge 1 2) :=
  isLeast_support_mpMeasure_diff_zero one_ne_zero two_pos (by norm_num)

/-- The mean cannot tell pure noise from a common correlation `ρ`. -/
theorem noise_mean_blind_to_correlation (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ : ℝ) :
    ∫ x, x ∂mpMeasure 1 2 =
      (∑ i, (isHermitian_equicorrelationMatrix (n := n) (ρ := ρ)).eigenvalues i)
        / Fintype.card n :=
  integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix n ρ two_pos

/-- With four days of data per asset the noise has no zeros and starts at `1/4`. -/
theorem noise_floor_four_days_per_asset : IsLeast (mpMeasure 1 (1 / 4)).support (1 / 4) := by
  have h : mpLowerEdge 1 (1 / 4) = 1 / 4 := by
    have hs : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [mpLowerEdge, hs]
    norm_num
  simpa only [h] using isLeast_support_mpMeasure (σ := 1) (c := 1 / 4) one_ne_zero
    (by norm_num) (by norm_num)

end MathFinLib.Applications.NoiseSpectrum
