/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Probability.Moments.Variance

/-!
# The mean and variance of a convolution of laws on `ℝ`

The law of a sum of independent real random variables is the convolution of their laws
(`μ ∗ ν`). Its first two moments add: the mean of `μ ∗ ν` is the sum of the means when both
laws have a first moment, and the variance is the sum of the variances when both have a second
moment. Mathlib has the integral against a convolution (`integral_conv`) and the variance of an
independent sum (`IndepFun.variance_add`, `variance_add_prod`); this file reads them on the law
level, so that a law written as a convolution (the jump-diffusion increment, a convolution power)
has its moments from those of the factors.

## Main results

* `integrable_id_conv`, `memLp_two_id_conv`: a first (second) moment passes to the convolution.
* `integral_id_conv`: `∫ z d(μ ∗ ν) = ∫ x dμ + ∫ y dν`.
* `variance_id_conv`: `Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν]`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §21

## Tags

convolution of laws, sum of independent random variables, mean and variance, MSC 60E05,
MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **A first moment passes to a convolution**: if `μ` and `ν` have a first moment, so does
`μ ∗ ν`. -/
lemma integrable_id_conv (hμ : Integrable id μ) (hν : Integrable id ν) : Integrable id (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

/-- **A second moment passes to a convolution**: if `μ` and `ν` have a second moment, so does
`μ ∗ ν`. -/
lemma memLp_two_id_conv (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) : MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv]
  refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ?_
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

/-- **The mean of a convolution**: `∫ z d(μ ∗ ν) = ∫ x dμ + ∫ y dν` for laws with a first
moment. -/
lemma integral_id_conv (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ z, z ∂(μ ∗ ν) = ∫ x, x ∂μ + ∫ y, y ∂ν := by
  have hμ' : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hν' : Integrable (fun x : ℝ ↦ x) ν := hν
  rw [integral_conv (f := fun z : ℝ ↦ z) (integrable_id_conv hμ hν)]
  have hin (x : ℝ) : ∫ y, (x + y) ∂ν = x + ∫ y, y ∂ν := by
    rw [integral_add (integrable_const x) hν', integral_const, probReal_univ, one_smul]
  simp_rw [hin]
  rw [integral_add hμ' (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **The variance of a convolution**: `Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν]` for laws with a
second moment. The convolution is the law of `x + y` on the product `μ ⊗ ν`, where the two
coordinates are independent (`variance_add_prod`). -/
lemma variance_id_conv (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν] := by
  rw [Measure.conv, variance_map aemeasurable_id (by fun_prop)]
  exact variance_add_prod (X := id) (Y := id) hμ hν

end MathFinLib
