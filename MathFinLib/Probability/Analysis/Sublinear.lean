/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# Sublinear functionals are convex

A real functional that is positively homogeneous and subadditive is convex, so its sublevel
sets are convex.

## Main results

* `convexOn_univ_of_smul_of_add_le`: positive homogeneity and subadditivity give convexity.
* `sublevel_zero_of_smul_of_add_le`: such a functional vanishes at zero, and the set where it is
  nonpositive is a convex cone.

## References

* [P. Artzner, F. Delbaen, J.-M. Eber and D. Heath, *Coherent measures of
  risk*][ArtznerDelbaenEberHeath1999]

## Tags

sublinear functional, convex function, positive homogeneity, subadditivity, MSC 26A51
-/

@[expose] public section

namespace MathFinLib

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] {ρ : E → ℝ}

/-- A positively homogeneous and subadditive real functional is convex. -/
theorem convexOn_univ_of_smul_of_add_le
    (smul_nonneg : ∀ (x : E) (c : ℝ), 0 ≤ c → ρ (c • x) = c * ρ x)
    (add_le : ∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) : ConvexOn ℝ Set.univ ρ :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (add_le (a • x) (b • y)).trans_eq (by rw [smul_nonneg x a ha, smul_nonneg y b hb]; rfl)⟩

/-- A positively homogeneous and subadditive real functional vanishes at zero, and the set where
it is nonpositive is stable under nonnegative multiples and convex. -/
theorem sublevel_zero_of_smul_of_add_le {E : Type*} [AddCommGroup E] [Module ℝ E] {ρ : E → ℝ}
    (smul_nonneg : ∀ (x : E) (c : ℝ), 0 ≤ c → ρ (c • x) = c * ρ x)
    (add_le : ∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) :
    ρ 0 = 0 ∧ (∀ c : ℝ, 0 ≤ c → ∀ x, ρ x ≤ 0 → ρ (c • x) ≤ 0) ∧ Convex ℝ {x | ρ x ≤ 0} :=
  ⟨by simpa using smul_nonneg 0 0 le_rfl,
    fun c hc x hx ↦ (smul_nonneg x c hc).trans_le (mul_nonpos_of_nonneg_of_nonpos hc hx),
    by simpa using (convexOn_univ_of_smul_of_add_le smul_nonneg add_le).convex_le 0⟩

end MathFinLib
