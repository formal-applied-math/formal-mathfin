/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Using the library: the typical loss of a loan pool

A lender holds a very large pool of small loans, each with default probability `π` and pairwise
asset correlation `ρ`. The default rate of the pool is the large-pool loss `p(F)` of the
one-factor Gaussian model. The lender provisions the expected default rate `π` and asks how it
compares with the default rate seen in a typical year.

For `π < 1/2` and `ρ < 1/2` the most likely default rate is below the median, and the median is
below `π`. So most years look better than the provision, and the provision pays for a few bad ones.
With `π = Φ(−1.4)`, about 8.1%, and `ρ = 0.36`, the median is `Φ(−1.75)`, about 4.0%, and the most
likely default rate is `Φ(−4)`, about 0.003%.

## Main results

* `mode_lt_median`, `median_lt_expected`: the ordering of the three numbers.
* `typical_below_expected`: the same for the loss itself, with the mode as the unique maximizer of
  the derivative of its distribution function.
* `sample_checked`: the case `π = Φ(−1.4)`, `ρ = 0.36`.

## What the library supplies

* `hasDerivAt_measureReal_oneFactorPD_le`, `largePoolLossDensity_lt_mode`: the density of the loss
  and its mode.
* `valueAtRisk_oneFactorPD`: the quantiles of the loss, here the median.
* `integral_oneFactorPD`: the expected loss is `π`.

## What it does not

The pool is the large-pool limit: the loans are identical, and a finite pool has a discrete loss.
Every default loses the whole loan. The parameters are illustrative, not estimated.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002], eq. (5) and the density and mode after it

## Tags

Vasicek loss distribution, credit portfolio, mode, median, expected loss, provisioning, skewness,
MSC 91G40, JEL G21
-/

@[expose] public section

namespace MathFinLib.Examples.TypicalPoolLoss

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → ℝ} {π ρ : ℝ}

/-- The median default rate of the pool, `Φ(Φ⁻¹(π)/√(1 − ρ))`. -/
theorem median_eq (hF : HasLaw F (gaussianReal 0 1) P) (hρ : ρ < 1) :
    valueAtRisk (fun ω ↦ oneFactorPD π ρ (F ω)) P (1 / 2) = Phi (PhiInv π / √(1 - ρ)) := by
  rw [valueAtRisk_oneFactorPD hF hρ (by norm_num), asrfQuantile, PhiInv_half, mul_zero, add_zero]

omit [IsProbabilityMeasure P] in
/-- The expected default rate of the pool is `π`. -/
theorem expected_eq (hF : HasLaw F (gaussianReal 0 1) P) (hπ : π ∈ Ioo 0 1) (hρ : ρ ∈ Ico 0 1) :
    ∫ ω, oneFactorPD π ρ (F ω) ∂P = π := by
  have h := integral_oneFactorPD hπ hρ.1 hρ.2
  rwa [← hF.map_eq,
    integral_map hF.aemeasurable (measurable_oneFactorPD π ρ).aestronglyMeasurable] at h

private lemma PhiInv_neg (hπ : π ∈ Ioo 0 (1 / 2)) : PhiInv π < 0 := by
  rw [← PhiInv_half]
  exact strictMonoOn_PhiInv ⟨hπ.1, by linarith [hπ.2]⟩ (by norm_num) hπ.2

/-- The most likely default rate is below the median. -/
theorem mode_lt_median (hF : HasLaw F (gaussianReal 0 1) P) (hπ : π ∈ Ioo 0 (1 / 2))
    (hρ : ρ ∈ Ioo 0 (1 / 2)) :
    largePoolLossMode π ρ < valueAtRisk (fun ω ↦ oneFactorPD π ρ (F ω)) P (1 / 2) := by
  have h1 : 0 < 1 - ρ := by linarith [hρ.2]
  rw [median_eq hF (by linarith), largePoolLossMode]
  refine strictMono_Phi ?_
  rw [div_lt_div_iff₀ (by linarith [hρ.2]) (Real.sqrt_pos.2 h1)]
  rw [mul_right_comm, Real.mul_self_sqrt h1.le]
  linarith [mul_neg_of_pos_of_neg hρ.1 (PhiInv_neg hπ)]

/-- The median default rate is below the expected one: the pool loses less than its expected loss
in at least half of the years. -/
theorem median_lt_expected (hF : HasLaw F (gaussianReal 0 1) P) (hπ : π ∈ Ioo 0 (1 / 2))
    (hρ : ρ ∈ Ioo 0 1) :
    valueAtRisk (fun ω ↦ oneFactorPD π ρ (F ω)) P (1 / 2) < ∫ ω, oneFactorPD π ρ (F ω) ∂P := by
  have hπ' : π ∈ Ioo 0 1 := ⟨hπ.1, by linarith [hπ.2]⟩
  have hs : √(1 - ρ) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [hρ.1])
  rw [median_eq hF hρ.2, expected_eq hF hπ' ⟨hρ.1.le, hρ.2⟩]
  conv_rhs => rw [← Phi_PhiInv hπ']
  refine strictMono_Phi ?_
  rw [div_lt_iff₀ (Real.sqrt_pos.2 (sub_pos.2 hρ.2))]
  nlinarith [PhiInv_neg hπ]

/-- **The typical default rate is below the expected one.** For `π, ρ ∈ (0, 1/2)` some rate `m` is
the unique maximizer on `(0, 1)` of the derivative of the distribution function of the pool's
default rate, and `m < median < expected`. -/
theorem typical_below_expected (hF : HasLaw F (gaussianReal 0 1) P) (hπ : π ∈ Ioo 0 (1 / 2))
    (hρ : ρ ∈ Ioo 0 (1 / 2)) :
    ∃ m ∈ Ioo 0 1,
      (∀ x ∈ Ioo 0 1, x ≠ m → deriv (fun y ↦ P.real {ω | oneFactorPD π ρ (F ω) ≤ y}) x <
        deriv (fun y ↦ P.real {ω | oneFactorPD π ρ (F ω) ≤ y}) m) ∧
      m < valueAtRisk (fun ω ↦ oneFactorPD π ρ (F ω)) P (1 / 2) ∧
      valueAtRisk (fun ω ↦ oneFactorPD π ρ (F ω)) P (1 / 2) < ∫ ω, oneFactorPD π ρ (F ω) ∂P := by
  have hρ' : ρ ∈ Ioo 0 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hm : largePoolLossMode π ρ ∈ Ioo 0 1 := Phi_mem_Ioo _
  refine ⟨largePoolLossMode π ρ, hm, fun x hx hne ↦ ?_, mode_lt_median hF hπ hρ,
    median_lt_expected hF hπ hρ'⟩
  rw [(hasDerivAt_measureReal_oneFactorPD_le hF hρ' hx).deriv,
    (hasDerivAt_measureReal_oneFactorPD_le hF hρ' hm).deriv]
  exact largePoolLossDensity_lt_mode hρ hx hne

/-- The case `π = Φ(−1.4)`, `ρ = 0.36`: the most likely default rate is `Φ(−4)`, the median is
`Φ(−1.75)` and the expected rate is `Φ(−1.4)`. -/
theorem sample_checked (hF : HasLaw F (gaussianReal 0 1) P) :
    largePoolLossMode (Phi (-7 / 5)) (9 / 25) = Phi (-4) ∧
      valueAtRisk (fun ω ↦ oneFactorPD (Phi (-7 / 5)) (9 / 25) (F ω)) P (1 / 2) = Phi (-7 / 4) ∧
      ∫ ω, oneFactorPD (Phi (-7 / 5)) (9 / 25) (F ω) ∂P = Phi (-7 / 5) := by
  have hs : √(1 - 9 / 25) = 4 / 5 := by
    rw [show (1 - 9 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, expected_eq hF (Phi_mem_Ioo _) (by norm_num)⟩
  · rw [largePoolLossMode, hs, PhiInv_Phi]
    norm_num
  · rw [median_eq hF (by norm_num), hs, PhiInv_Phi]
    norm_num

end MathFinLib.Examples.TypicalPoolLoss
