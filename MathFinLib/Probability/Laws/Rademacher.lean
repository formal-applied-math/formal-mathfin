/-
Copyright (c) 2026 Raphael Coelho and Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# The Rademacher law of a fair random sign

The law `rademacher` of a fair random sign: `±1`, each with probability `1/2`. It is a building
block of the Roll bid-ask-bounce model (`Markets/Microstructure/RollSpread.lean`) and of the
Gaussian correlation fallacies (`Probability/Dependence/CorrelationFallacies.lean`), and is kept
in a module of its own so that a consumer of the law alone does not import the Gaussian modules.

## Main definitions

* `rademacher`: the law of a fair random sign, `±1` each with probability `1/2`, Mathlib's
  Bernoulli law `bernoulliMeasure 1 (-1)` at `1/2`.

## Main results

* `integral_id_rademacher`, `ae_rademacher`, `rademacher_singleton_neg_one`: a random sign has
  mean zero, is almost surely `±1`, and takes the value `−1` with probability `1/2`.
* `rademacher_mconv_of_map_neg`: a random sign times an independent symmetric variable has the
  same law as the variable.

## References

* [R. Roll, *A simple implicit measure of the effective bid-ask spread in an efficient
  market*][Roll1984]

## Tags

random sign, Rademacher law, Bernoulli law, multiplicative convolution, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The **Rademacher law** of a fair random sign: `±1`, each with probability `1/2`. It is
Mathlib's Bernoulli law `Ber(1, −1, 1/2)`. -/
noncomputable def rademacher : Measure ℝ :=
  bernoulliMeasure 1 (-1) ⟨2⁻¹, by norm_num, by norm_num⟩

instance isProbabilityMeasure_rademacher : IsProbabilityMeasure rademacher := by
  unfold rademacher
  infer_instance

/-- A random sign has mean zero. -/
lemma integral_id_rademacher : ∫ x, x ∂rademacher = 0 := by
  rw [rademacher, integral_bernoulliMeasure]
  norm_num

/-- A random sign is almost surely `±1`. -/
lemma ae_rademacher : ∀ᵐ x ∂rademacher, x = 1 ∨ x = -1 := by
  have hs : MeasurableSet {a : ℝ | ¬(a = 1 ∨ a = -1)} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp) (by simp)

/-- A random sign takes the value `-1` with probability `1/2`. -/
lemma rademacher_singleton_neg_one : rademacher {-1} = 2⁻¹ := by
  rw [rademacher, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
    (by norm_num) (Set.mem_singleton _), ← ENNReal.coe_inv_two]
  congr 1
  ext
  rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  norm_num

/-- **A random sign times an independent symmetric variable keeps its law**: if `μ` is symmetric,
`μ.map (−·) = μ`, then the multiplicative convolution of the Rademacher law with `μ` is `μ`. -/
theorem rademacher_mconv_of_map_neg {μ : Measure ℝ} [SFinite μ]
    (hμ : μ.map (fun x ↦ -x) = μ) : rademacher ∗ₘ μ = μ := by
  rw [rademacher, bernoulliMeasure_def, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
    Measure.add_mconv, Measure.mconv_smul_left, Measure.mconv_smul_left, Measure.dirac_mconv,
    Measure.dirac_mconv]
  simp only [one_mul, neg_one_mul, Measure.map_id', hμ]
  rw [← add_smul, ← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one,
    one_smul]

end MathFinLib
