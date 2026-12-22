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

A real functional that is positively homogeneous and subadditive on a set closed under
nonnegative multiples and sums is convex there, so its sublevel sets are convex.

## Main results

* `convexOn_of_smul_of_add_le`: positive homogeneity and subadditivity give convexity.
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

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] {s : Set E} {ρ : E → ℝ}

/-- A real functional that is positively homogeneous and subadditive on a set closed under
nonnegative multiples and sums is convex on it. -/
theorem convexOn_of_smul_of_add_le
    (smul_mem : ∀ x ∈ s, ∀ c : ℝ, 0 ≤ c → c • x ∈ s) (add_mem : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s)
    (smul_nonneg : ∀ x ∈ s, ∀ c : ℝ, 0 ≤ c → ρ (c • x) = c * ρ x)
    (add_le : ∀ x ∈ s, ∀ y ∈ s, ρ (x + y) ≤ ρ x + ρ y) : ConvexOn ℝ s ρ :=
  ⟨fun x hx y hy a b ha hb _ ↦ add_mem _ (smul_mem x hx a ha) _ (smul_mem y hy b hb),
    fun x hx y hy a b ha hb _ ↦ (add_le _ (smul_mem x hx a ha) _ (smul_mem y hy b hb)).trans_eq
      (by rw [smul_nonneg x hx a ha, smul_nonneg y hy b hb]; rfl)⟩

/-- A positively homogeneous and subadditive real functional vanishes at zero, and the set where
it is nonpositive is stable under nonnegative multiples and convex. -/
theorem sublevel_zero_of_smul_of_add_le {E : Type*} [AddCommGroup E] [Module ℝ E] {ρ : E → ℝ}
    (smul_nonneg : ∀ (x : E) (c : ℝ), 0 ≤ c → ρ (c • x) = c * ρ x)
    (add_le : ∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) :
    ρ 0 = 0 ∧ (∀ c : ℝ, 0 ≤ c → ∀ x, ρ x ≤ 0 → ρ (c • x) ≤ 0) ∧ Convex ℝ {x | ρ x ≤ 0} :=
  ⟨by simpa using smul_nonneg 0 0 le_rfl,
    fun c hc x hx ↦ (smul_nonneg x c hc).trans_le (mul_nonpos_of_nonneg_of_nonpos hc hx),
    by simpa using (convexOn_of_smul_of_add_le (s := Set.univ) (by simp) (by simp)
      (fun x _ ↦ smul_nonneg x) fun x _ y _ ↦ add_le x y).convex_le 0⟩

end MathFinLib
