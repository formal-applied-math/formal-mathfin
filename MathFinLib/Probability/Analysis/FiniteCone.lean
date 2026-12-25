/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finitely generated cones are closed, and a finite-dimensional separation

Two facts of finite-dimensional convexity that linear programming duality rests on. The image of
the nonnegative orthant under a linear map is closed (the conical form of Carathéodory's theorem:
every point is a nonnegative combination of generators on which the map is injective). A convex set
that omits the origin lies on one side of a hyperplane through the origin, with no topological
assumption on the set.

## Main results

* `MathFinLib.isClosed_image_Ici_zero`: a finitely generated cone is closed.
* `MathFinLib.exists_ne_zero_nonneg_of_zero_notMem`: a nonempty convex set in finite dimension that
  omits the origin has a nonzero continuous linear functional that is nonnegative on it.

## References

* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], §11 (separation), §17 (Carathéodory) and
  §19 (finitely generated convex sets are closed)

## Tags

finitely generated cone, Carathéodory, separating hyperplane, convexity, MSC 90C25, MSC 90C05,
JEL C61
-/

@[expose] public section

namespace MathFinLib

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A finitely generated cone is closed**: the image of the nonnegative orthant of `κ → ℝ`,
`κ` finite, under a linear map is a closed set. -/
theorem isClosed_image_Ici_zero [FiniteDimensional ℝ E] {κ : Type*} [Finite κ]
    (L : (κ → ℝ) →ₗ[ℝ] E) : IsClosed (L '' Ici 0) := by
  classical
  have := Fintype.ofFinite κ
  let V (s : Finset κ) : Submodule ℝ (κ → ℝ) := Submodule.pi (↑s)ᶜ fun _ ↦ ⊥
  have hV (s : Finset κ) (x : κ → ℝ) : x ∈ V s ↔ ∀ k ∉ s, x k = 0 := by simp [V]
  have himage : L '' Ici 0 = ⋃ s ∈ {s : Finset κ | Disjoint (V s) (LinearMap.ker L)},
      L.domRestrict (V s) '' {x | 0 ≤ x.1} := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun s _ ↦ ?_)
    swap
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    induction hn : (Finset.univ.filter fun k ↦ x k ≠ 0).card using Nat.strong_induction_on
      generalizing x with
    | _ n ih =>
    set s := Finset.univ.filter fun k ↦ x k ≠ 0 with hs
    have hxs : x ∈ V s := (hV s x).2 fun k hk ↦ by simpa [hs] using hk
    by_cases h : Disjoint (V s) (LinearMap.ker L)
    · exact mem_iUnion₂.2 ⟨s, h, ⟨x, hxs⟩, hx, rfl⟩
    obtain ⟨μ, hμs, hμ, k₁, hk₁⟩ : ∃ μ ∈ V s, L μ = 0 ∧ ∃ k, 0 < μ k := by
      simp only [Submodule.disjoint_def, not_forall] at h
      obtain ⟨μ, hμs, hμ, hμ0⟩ := h
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hμ0
      rcases lt_or_gt_of_ne hk with hk | hk
      · exact ⟨-μ, neg_mem hμs, by simpa using hμ, k, by simpa using hk⟩
      · exact ⟨μ, hμs, hμ, k, hk⟩
    obtain ⟨k₀, hk₀, hmin⟩ := (Finset.univ.filter fun k ↦ 0 < μ k).exists_min_image
      (fun k ↦ x k / μ k) ⟨k₁, by simpa using hk₁⟩
    replace hk₀ : 0 < μ k₀ := (Finset.mem_filter.1 hk₀).2
    set θ := x k₀ / μ k₀
    have hθ : 0 ≤ θ := div_nonneg (hx k₀) hk₀.le
    have hx' : 0 ≤ x - θ • μ := fun k ↦ by
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
      rcases le_or_gt (μ k) 0 with hk | hk
      · exact (mul_nonpos_of_nonneg_of_nonpos hθ hk).trans (hx k)
      · exact (le_div_iff₀ hk).1 (hmin k (by simpa using hk))
    have hlt : (Finset.univ.filter fun k ↦ (x - θ • μ) k ≠ 0).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
      · by_contra hks
        simp [(hV s x).1 hxs k hks, (hV s μ).1 hμs k hks] at hk
      · have hk₀s : k₀ ∈ s := by_contra fun hks ↦ hk₀.ne' ((hV s μ).1 hμs k₀ hks)
        have := (Finset.mem_filter.1 (hsub hk₀s)).2
        exact this (by simp [θ, div_mul_cancel₀ _ hk₀.ne'])
    have := ih _ hlt _ hx' rfl
    rwa [map_sub, map_smul, hμ, smul_zero, sub_zero] at this
  rw [himage]
  refine (toFinite _).isClosed_biUnion fun s hs ↦ ?_
  have hinj : LinearMap.ker (L.domRestrict (V s)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.1 hs x.1 x.2 hx)
  exact (LinearMap.isClosedEmbedding_of_injective hinj).isClosedMap _
    (isClosed_le continuous_const continuous_subtype_val)

/-- **Separation of the origin from a convex set in finite dimension.** A nonempty convex set
omitting `0` has a nonzero continuous linear functional nonnegative on it. No closedness, openness
or interior is asked of the set, so the inequality is not strict. -/
theorem exists_ne_zero_nonneg_of_zero_notMem [FiniteDimensional ℝ E] {C : Set E}
    (hC : Convex ℝ C) (hne : C.Nonempty) (h0 : (0 : E) ∉ C) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ x ∈ C, 0 ≤ f x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have : ProperSpace (StrongDual ℝ E) := FiniteDimensional.proper ℝ _
  have h := (isCompact_sphere (0 : StrongDual ℝ E) 1).inter_iInter_nonempty
    (fun x : C ↦ {f : StrongDual ℝ E | 0 ≤ f x.1})
    (fun x ↦ isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ x.1).continuous)
    fun t ↦ by
      let s : Finset E := insert x₀ (t.image Subtype.val)
      have hsC : (s : Set E) ⊆ C := by
        intro y hy
        simp only [s, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image] at hy
        rcases hy with rfl | ⟨z, -, rfl⟩
        exacts [hx₀, z.2]
      obtain ⟨f, a, hfa, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (s : Set E))
        ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
        (fun h ↦ h0 (convexHull_min hsC hC h))
      rw [map_zero] at hfa
      have hpos (y) (hy : y ∈ s) : 0 < f y := hfa.trans (hf y (subset_convexHull ℝ _ hy))
      have hf0 : f ≠ 0 := fun h ↦ by
        simpa [h] using hpos x₀ (Finset.mem_insert_self _ _)
      refine ⟨‖f‖⁻¹ • f, by simp [norm_smul, norm_ne_zero_iff.2 hf0], mem_iInter₂.2 fun x hx ↦ ?_⟩
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg f))
        (hpos x.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))).le
  obtain ⟨f, hf, hfC⟩ := h
  refine ⟨f, fun h ↦ by simp [h] at hf, fun x hx ↦ mem_iInter.1 hfC ⟨x, hx⟩⟩

end MathFinLib
