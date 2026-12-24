/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Provenance

/-!
# Two managers, one noise: can they see different portfolio weights?

A fund holds three sectors, long only. Its weights move around equal weights, `1/3` in each sector.
The model is a point `X` of the closed unit disc with

`dX = -½ X dt + √(2 (1 - |X|²)) dB`,

for a Brownian motion `B` in the plane. The disc is mapped onto the largest disc of long-only
weights around equal weights (`weight`): the weights sum to `1` and none is negative. The fund
starts with half of its money in each of the first two sectors and nothing in the third. The
portfolio manager and the risk manager both run this model from this start on the same noise, each
with an information set of their own. Can they see different weights?

This is not obvious. The start is on the edge of the disc, where the noise is zero and its size, a
square root, is not Lipschitz, so the usual theorem does not apply. The model is a polynomial
diffusion in the sense of Larsson and Pulido, with a linear drift and a quadratic diffusion matrix.
The earlier theorems cover a mean reversion of `c = 0` and of `c > 2 (√2 - 1)`, about `0.83`. Here
`c = 1/2`.

The answer is no. The two paths of the weights agree almost surely at all times (`same_weights`).
Each path is one function of the noise (`exists_path_map`), so a third party who has the noise can
in principle compute the weights. If the risk manager uses another noise, on another space, the two
paths have the same law (`same_law`), so every probability and every mean computed from the weights
is the same. This alone would not say that the managers see the same weights on one noise.

**Illustrative.** The number of sectors, the start and the speed `1/2`.

**Limits.** That the equation has a solution in the disc is assumed, not proved here. Both managers
use exact solutions; an approximation on a grid of dates has an error, about which nothing is said.
The function of the noise is not given by a formula. The model describes the weights and says
nothing about returns.

## References

* [M. Larsson and S. Pulido, *Polynomial diffusions on compact quadric sets*][LarssonPulido2017],
  Theorem 4.6
* [D. DeBlassie, *Uniqueness for diffusions degenerating at the boundary of a smooth bounded
  set*][DeBlassie2004], Theorem 1.1

## Tags

portfolio weights, polynomial diffusion, pathwise uniqueness, common random numbers, MSC 60H10,
MSC 91G10, JEL G11
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.SharedNoiseWeights

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

/-- The inputs and what they leave out. -/
def sheet : Provenance String where
  sources := ["illustrative figures, not calibrated to a fund"]
  unmodelled := ["returns of the sectors", "trading costs", "the error of a simulation on a grid"]

/-- The drift: the weights return to equal weights at the speed `1/2`. -/
def drift (_ : ℝ≥0) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ := -(1 / 2) * x i

/-- The noise: the same size in both directions, and zero on the edge of the disc. -/
def noise (_ : ℝ≥0) (x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  if i = j then √(2 * (1 - ∑ k, x k ^ 2)) else 0

/-- The start: the point of the disc with nothing in the third sector. -/
def start : Fin 2 → ℝ := ![0, 1]

/-- The weights of the three sectors at a point of the disc. -/
def weight (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(2 + √3 * x 0 + x 1) / 6, (2 - √3 * x 0 + x 1) / 6, (1 - x 1) / 3]

/-- The speed is in the range that the earlier theorems leave out. -/
theorem speed_le : (1 / 2 : ℝ) ≤ 2 * (√2 - 1) := by
  have : (5 / 4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

theorem weight_start : weight start = ![1 / 2, 1 / 2, 0] := by
  simp only [weight, start]
  norm_num

/-- The centre of the disc is equal weights. -/
theorem weight_zero : weight 0 = fun _ ↦ 1 / 3 := by
  ext i
  fin_cases i <;> norm_num [weight]

/-- The weights sum to `1`. -/
theorem sum_weight (x : Fin 2 → ℝ) : ∑ i, weight x i = 1 := by
  simp only [weight, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- In the disc no weight is negative. -/
theorem weight_nonneg {x : Fin 2 → ℝ} (hx : ∑ k, x k ^ 2 ≤ 1) (i : Fin 3) : 0 ≤ weight x i := by
  rw [Fin.sum_univ_two] at hx
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := √3 * x 0 + x 1) (b := 2)
    (by nlinarith [sq_nonneg (x 0 - √3 * x 1)]) zero_le_two)
  have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := √3 * x 0 - x 1) (b := 2)
    (by nlinarith [sq_nonneg (x 0 + √3 * x 1)]) zero_le_two)
  have h4 : x 1 ≤ 1 := (abs_le.1 (abs_le_of_sq_le_sq (a := x 1) (b := 1)
    (by nlinarith [sq_nonneg (x 0)]) zero_le_one)).2
  fin_cases i <;> simp only [weight, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith

section OneNoise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P}
  {hB' : IsBrownianFamily B 𝒢 P} {X X' : Ω → C(ℝ≥0, Fin 2 → ℝ)}

/-- **The two managers see the same weights.** They have information sets `ℱ` and `𝒢` of their own
and run the model on one noise `B` from the same start. -/
theorem same_weights (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB drift noise X)
    (hX' : SolvesSDE hB' drift noise X') (hXd : ∀ᵐ ω ∂P, ∀ t, ∑ k, X ω t k ^ 2 ≤ 1)
    (hXd' : ∀ᵐ ω ∂P, ∀ t, ∑ k, X' ω t k ^ 2 ≤ 1) (h0 : ∀ᵐ ω ∂P, X ω 0 = start)
    (h0' : ∀ᵐ ω ∂P, X' ω 0 = start) :
    ∀ᵐ ω ∂P, ∀ t, weight (X ω t) = weight (X' ω t) := by
  filter_upwards [(sdePathwiseUniqueOn_unitBall_neg_mul (1 / 2)).ae_eq_of_filtrations
    (isPathIntegrableCoeff_unitBall_neg_mul _) measurableSet_forall_sum_sq_le_one hBc hX hX' hXd
    hXd' (by filter_upwards [h0, h0'] with ω h h'; rw [h, h'])] with ω h t
  rw [h]

end OneNoise

universe w

/-- **The path is one function of the noise,** the same for every manager on every space. -/
theorem exists_path_map : ∃ F : C(ℝ≥0, Fin 2 → ℝ) → C(ℝ≥0, Fin 2 → ℝ), Measurable F ∧
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B ℱ P) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
      (X : Ω → C(ℝ≥0, Fin 2 → ℝ)), SolvesSDE hB drift noise X →
      (∀ᵐ ω ∂P, ∀ t, ∑ k, X ω t k ^ 2 ≤ 1) → (∀ᵐ ω ∂P, X ω 0 = start) →
      ∀ᵐ ω ∂P, X ω = F (brownianPath hBc ω) := by
  obtain ⟨F, hF, h⟩ := exists_solutionMap_unitBall_neg_mul (1 / 2) (Measure.dirac start)
  refine ⟨fun w ↦ F (start, w), hF.comp measurable_prodMk_left,
    fun Ω _ P _ ℱ B hB hBc X hX hXd h0 ↦ ?_⟩
  filter_upwards [(h Ω P ℱ B hB hBc X hX hXd (by simp [Measure.map_congr h0])).1, h0] with ω h1 h2
  rw [h1, h2]

/-- **Another noise, the same law.** If the second manager runs the model on a noise of their own,
the two paths have the same law. -/
theorem same_law {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ P} {hB' : IsBrownianFamily B' ℱ' P'}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {X : Ω → C(ℝ≥0, Fin 2 → ℝ)} {X' : Ω' → C(ℝ≥0, Fin 2 → ℝ)}
    (hX : SolvesSDE hB drift noise X) (hX' : SolvesSDE hB' drift noise X')
    (hXd : ∀ᵐ ω ∂P, ∀ t, ∑ k, X ω t k ^ 2 ≤ 1) (hXd' : ∀ᵐ ω ∂P', ∀ t, ∑ k, X' ω t k ^ 2 ≤ 1)
    (h0 : ∀ᵐ ω ∂P, X ω 0 = start) (h0' : ∀ᵐ ω ∂P', X' ω 0 = start) : P.map X = P'.map X' :=
  (sdeUniqueInLawOn_unitBall_neg_mul (1 / 2)).map_eq (isPathIntegrableCoeff_unitBall_neg_mul _)
    measurableSet_forall_sum_sq_le_one hBc hX hXd hBc' hX' hXd'
    (by simp [Measure.map_congr h0, Measure.map_congr h0'])

end MathFinLib.Examples.SharedNoiseWeights
