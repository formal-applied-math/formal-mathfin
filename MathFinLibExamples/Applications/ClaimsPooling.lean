/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Pooling two books of insurance claims

An insurer receives claims at the jumps of a Poisson process, four a year on average. A claim costs
`1` with probability `3/4` and `5` with probability `1/4`. The annual cost is compound Poisson with
mean `8` and variance `28`. A reserve of `22` for one book is exceeded with probability at most
`1/7`. Two independent books pooled are again compound Poisson, at rate eight, and the same reserve
per book, `44` in all, is exceeded with probability at most `1/14`: pooling halves the bound.

The bounds are Chebyshev's, from the variance alone. They are not the exact probabilities, and the
comparison is between the two bounds.

## Main results

* `mean_book`, `variance_book`: the annual cost of one book has mean `8` and variance `28`.
* `pooled_book`: two independent books are one book at twice the rate.
* `reserve_single`: a reserve of `22` for one book is exceeded with probability at most `1/7`.
* `reserve_pooled`: a reserve of `44` for the pooled books is exceeded with probability at most
  `1/14`.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010]

## Tags

compound Poisson, insurance claims, reserve, diversification, Chebyshev inequality, MSC 91G05,
MSC 60G51, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib
open scoped NNReal ENNReal

namespace MathFinLib.Examples.ClaimsPooling

/-- The law of one claim: `1` with probability `3/4`, `5` with probability `1/4`. -/
noncomputable def claimLaw : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 1 + ENNReal.ofReal (1 / 4) • Measure.dirac 5

instance : IsProbabilityMeasure claimLaw := ⟨by
  simp only [claimLaw, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma integrable_claimLaw (f : ℝ → ℝ) : Integrable f claimLaw :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_claimLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂claimLaw = 3 / 4 * f 1 + 1 / 4 * f 5 := by
  rw [claimLaw, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    smul_eq_mul]

private lemma memLp_claimLaw : MemLp id 2 claimLaw :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_claimLaw _)

/-- The annual cost of a book that receives `Λ` claims a year on average. -/
noncomputable abbrev book (Λ : ℝ≥0) : Measure ℝ := compoundPoissonMeasure Λ claimLaw

private lemma mean_book_rate (Λ : ℝ≥0) : ∫ y, y ∂book Λ = 2 * Λ := by
  rw [integral_id_compoundPoissonMeasure Λ claimLaw (integrable_claimLaw _), integral_claimLaw]
  ring

private lemma variance_book_rate (Λ : ℝ≥0) : Var[id; book Λ] = 7 * Λ := by
  rw [variance_id_compoundPoissonMeasure Λ claimLaw memLp_claimLaw, integral_claimLaw]
  ring

/-- **The expected annual cost** of one book is `8`. -/
theorem mean_book : ∫ y, y ∂book 4 = 8 := by
  rw [mean_book_rate]
  norm_num

/-- **The variance of the annual cost** of one book is `28`. -/
theorem variance_book : Var[id; book 4] = 28 := by
  rw [variance_book_rate]
  norm_num

/-- **Two independent books are one book at twice the rate.** -/
theorem pooled_book : book 4 ∗ book 4 = book 8 := by
  rw [book, compoundPoissonMeasure_conv]
  norm_num

/-- Chebyshev's bound on the probability that the cost exceeds its mean by `c`. -/
private lemma exceed_le (Λ : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    book Λ (Ici (2 * Λ + c)) ≤ ENNReal.ofReal (7 * Λ / c ^ 2) := by
  have h := meas_ge_le_variance_div_sq (memLp_two_id_compoundPoissonMeasure Λ claimLaw
    memLp_claimLaw) hc
  rw [variance_book_rate] at h
  refine (measure_mono fun y hy ↦ ?_).trans h
  have hy' : 2 * (Λ : ℝ) + c ≤ y := hy
  simp only [mem_ofPred_eq, id_eq, mean_book_rate]
  exact (by linarith : c ≤ y - 2 * Λ).trans (le_abs_self _)

/-- **One book**: a reserve of `22` is exceeded with probability at most `1/7`. -/
theorem reserve_single : book 4 (Ici 22) ≤ ENNReal.ofReal (1 / 7) := by
  convert exceed_le 4 (c := 14) (by norm_num) using 2 <;> norm_num

/-- **Two books pooled**: the same reserve per book, `44` in all, is exceeded with probability at
most `1/14`. -/
theorem reserve_pooled : (book 4 ∗ book 4) (Ici 44) ≤ ENNReal.ofReal (1 / 14) := by
  rw [pooled_book]
  convert exceed_le 8 (c := 28) (by norm_num) using 2 <;> norm_num

end MathFinLib.Examples.ClaimsPooling
