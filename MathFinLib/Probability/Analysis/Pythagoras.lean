/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The theorem of Pythagoras for families and for random variables

The squared norm of a sum of pairwise orthogonal vectors is the sum of their squared norms. Itô
integrals over disjoint time bands are orthogonal, so the second moment of a sum over a grid is
the sum of the second moments of its cells.

For two orthogonal random variables in `L²` the second moments add up. So the mean square distance
of `X` to a variable known to a σ-algebra `m` is the distance to `E[X | m]` plus the distance of
`E[X | m]` to that variable.

## Main results

* `norm_sum_sq_of_pairwise_inner_eq_zero`: `‖∑ fᵢ‖² = ∑ ‖fᵢ‖²` for pairwise orthogonal `fᵢ`.
* `integral_norm_add_sq_of_integral_inner_eq_zero`, `integral_add_sq_of_integral_mul_eq_zero`:
  `E‖a + b‖² = E‖a‖² + E‖b‖²` for orthogonal `a` and `b` in `L²`.
* `integral_sq_sub_eq_add_condExp`: the case of the conditional expectation.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic
  Calculus*][KaratzasShreve1991], §3.2

## Tags

Pythagorean theorem, orthogonal family, inner product space, conditional expectation, MSC 60H05
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- **Pythagoras for a finite family**: the squared norm of a sum of pairwise orthogonal vectors is
the sum of their squared norms. `OrthogonalFamily.norm_sum`, for the lines the vectors span. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero (s : Finset ι) (f : ι → E)
    (h : Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hV : OrthogonalFamily ℝ (fun i ↦ ↥(ℝ ∙ f i)) fun i ↦ (ℝ ∙ f i).subtypeₗᵢ :=
    orthogonalFamily_iff_pairwise.2 fun i j hij ↦ Submodule.isOrtho_span.2 fun u hu v hv ↦ by
      rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]
      exact h hij
  simpa using hV.norm_sum (fun i ↦ ⟨f i, Submodule.mem_span_singleton_self (f i)⟩) s

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Pythagoras for random vectors**: `E‖a + b‖² = E‖a‖² + E‖b‖²` if `a` and `b` are square
integrable and `E⟨a, b⟩ = 0`. The measure is arbitrary. -/
theorem integral_norm_add_sq_of_integral_inner_eq_zero {a b : Ω → E} (ha : MemLp a 2 P)
    (hb : MemLp b 2 P) (h : ∫ ω, ⟪a ω, b ω⟫_ℝ ∂P = 0) :
    ∫ ω, ‖a ω + b ω‖ ^ 2 ∂P = ∫ ω, ‖a ω‖ ^ 2 ∂P + ∫ ω, ‖b ω‖ ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ ⟪a ω, b ω⟫_ℝ) P :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 ha hb)
  have ha2 := ha.integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun ω ↦ ‖a ω‖ ^ 2 + 2 * ⟪a ω, b ω⟫_ℝ) P := ha2.add (h1.const_mul 2)
  simp only [norm_add_sq_real]
  rw [integral_add h2 (hb.integrable_norm_pow two_ne_zero), integral_add ha2 (h1.const_mul 2),
    integral_const_mul, h, mul_zero, add_zero]

/-- **Pythagoras for random variables**: `E(a + b)² = E a² + E b²` if `a` and `b` are square
integrable and `E(a b) = 0`. The measure is arbitrary. -/
theorem integral_add_sq_of_integral_mul_eq_zero {a b : Ω → ℝ} (ha : MemLp a 2 P)
    (hb : MemLp b 2 P) (h : ∫ ω, a ω * b ω ∂P = 0) :
    ∫ ω, (a ω + b ω) ^ 2 ∂P = ∫ ω, a ω ^ 2 ∂P + ∫ ω, b ω ^ 2 ∂P := by
  simpa using integral_norm_add_sq_of_integral_inner_eq_zero ha hb (by simpa [mul_comm] using h)

/-- **Pythagoras for the conditional expectation**: for `X ∈ L²` and `f ∈ L²` known to `m`,
`E(X - f)² = E(X - E[X | m])² + E(E[X | m] - f)²`. -/
theorem integral_sq_sub_eq_add_condExp [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X f : Ω → ℝ} (hX : MemLp X 2 P) (hf : StronglyMeasurable[m] f) (hf2 : MemLp f 2 P) :
    ∫ ω, (X ω - f ω) ^ 2 ∂P
      = ∫ ω, (X ω - P[X | m] ω) ^ 2 ∂P + ∫ ω, (P[X | m] ω - f ω) ^ 2 ∂P := by
  have hE : MemLp (P[X | m]) 2 P := hX.condExp one_le_two
  have h2 := hE.sub hf2
  have h3 : ∫ ω, ((P[X | m] - f) * X) ω ∂P = ∫ ω, ((P[X | m] - f) * P[X | m]) ω ∂P := by
    rw [← integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp.sub hf) (h2.integrable_mul hX) (hX.integrable one_le_two))
  have h4 : ∫ ω, (X - P[X | m]) ω * (P[X | m] - f) ω ∂P = 0 := by
    refine Eq.trans ?_ ((integral_sub (h2.integrable_mul hX) (h2.integrable_mul hE)).trans
      (sub_eq_zero.2 h3))
    exact integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
  simpa using integral_add_sq_of_integral_mul_eq_zero (hX.sub hE) h2 h4

end MathFinLib
