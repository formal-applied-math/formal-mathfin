/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Pythagoras for a finite orthogonal family

The squared norm of a sum of pairwise orthogonal vectors is the sum of their squared norms. Itô
integrals over disjoint time bands are orthogonal, so the second moment of a sum over a grid is
the sum of the second moments of its cells.

## Main results

* `norm_sum_sq_of_pairwise_inner_eq_zero`: `‖∑ fᵢ‖² = ∑ ‖fᵢ‖²` for pairwise orthogonal `fᵢ`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic
  Calculus*][KaratzasShreve1991], §3.2

## Tags

Pythagorean theorem, orthogonal family, inner product space, MSC 60H05
-/

@[expose] public section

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

end MathFinLib
