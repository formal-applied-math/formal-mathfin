/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# `extendOfNorm` of a pointwise isometry is a global isometry

The generic lemma `LinearMap.norm_extendOfNorm_eq_of_isometry`: if a linear map `e` has dense
range and a (semi)linear map `f` is a pointwise isometry along it (`‖f x‖ = ‖e x‖`), then the
norm-continuous extension `f.extendOfNorm e` is a global isometry `‖f.extendOfNorm e y‖ = ‖y‖`.

This is the shared analytic kernel of every `L²`-isometry-by-density construction in the library —
the Wiener integral, the Itô CLM, the predictable Itô `L²` integral, and the Itô–Lévy compensated
integral. It lives in its own `Mathlib`-only leaf so both the Brownian (`WienerIntegral`) and jump
(`PoissonCompensatedIntegralOperator`) towers consume it without depending on each other.

The `≤` half is Mathlib's `LinearMap.norm_extendOfNorm_apply_le` (with `C = 1`); the reverse half is
`DenseRange.induction_on`, propagating the pointwise isometry off the dense range to a closed
equality set.

## Main results

* `norm_extendOfNorm_eq_of_isometry`: if `e` has dense range and `f` is a pointwise isometry along
  `e` (`‖f x‖ = ‖e x‖`), then its norm-continuous extension satisfies `‖f.extendOfNorm e y‖ = ‖y‖`
  for all `y`.
* `MathFinLib.exists_isometry_of_gram`: two families of vectors with the same Gram matrix differ by
  an isometry of their closed spans.

## Tags

isometry extension, Itô integral, Wiener integral, density argument, L2 isometry, MSC 60H05,
MSC 60G51
-/

@[expose] public section

namespace LinearMap

variable {𝕜 𝕜₂ E Eₗ F : Type*}
  [NormedDivisionRing 𝕜] [NormedDivisionRing 𝕜₂] {σ₁₂ : 𝕜 →+* 𝕜₂}
  [AddCommGroup E] [SeminormedAddCommGroup Eₗ] [NormedAddCommGroup F]
  [Module 𝕜 E] [Module 𝕜₂ F] [IsBoundedSMul 𝕜₂ F] [Module 𝕜 Eₗ] [IsBoundedSMul 𝕜 Eₗ]
  [CompleteSpace F]
  {f : E →ₛₗ[σ₁₂] F} {e : E →ₗ[𝕜] Eₗ}

/-- If `e` has dense range and `f` is a pointwise isometry along `e`
(`‖f x‖ = ‖e x‖`), then the `extendOfNorm` extension of `f` along `e` is a global
isometry `‖f.extendOfNorm e y‖ = ‖y‖`. The shared kernel of the Wiener,
Itô-CLM, predictable-Itô, and Itô–Lévy `L²` isometries. -/
theorem norm_extendOfNorm_eq_of_isometry
    (h_dense : DenseRange e) (h_isom : ∀ x, ‖f x‖ = ‖e x‖) (y : Eₗ) :
    ‖f.extendOfNorm e y‖ = ‖y‖ := by
  have h_on_range : ∀ x, ‖f.extendOfNorm e (e x)‖ = ‖e x‖ := fun x ↦ by
    rw [LinearMap.extendOfNorm_eq h_dense ⟨1, fun z ↦ by rw [one_mul]; exact (h_isom z).le⟩,
        h_isom]
  exact h_dense.induction_on (p := fun z ↦ ‖f.extendOfNorm e z‖ = ‖z‖) y
    (isClosed_eq (continuous_norm.comp (f.extendOfNorm e).continuous) continuous_norm)
    h_on_range

end LinearMap

namespace MathFinLib

open Set
open scoped InnerProductSpace

/-- **Equal Gram matrices give an isometry.** If `⟪x a, x b⟫ = ⟪y a, y b⟫` for all `a` and `b`,
there is a continuous linear map that sends `x a` to `y a` and is an isometry on the closed span of
the `x a`. -/
theorem exists_isometry_of_gram {R H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {x : R → H} {y : R → H'} (h : ∀ a b, ⟪x a, x b⟫_ℝ = ⟪y a, y b⟫_ℝ) :
    ∃ J : H →L[ℝ] H', (∀ a, J (x a) = y a) ∧
      ∀ u ∈ (Submodule.span ℝ (range x)).topologicalClosure,
        ∀ v ∈ (Submodule.span ℝ (range x)).topologicalClosure, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ := by
  set K := (Submodule.span ℝ (range x)).topologicalClosure with hK
  have hcl : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hcl.completeSpace_coe
  have hsub : Submodule.span ℝ (range x) ≤ K := Submodule.le_topologicalClosure _
  let e : (R →₀ ℝ) →ₗ[ℝ] K := (Finsupp.linearCombination ℝ x).codRestrict K fun c ↦
    hsub (by rw [← Finsupp.range_linearCombination]; exact LinearMap.mem_range_self _ c)
  let f : (R →₀ ℝ) →ₗ[ℝ] H' := Finsupp.linearCombination ℝ y
  have hnorm (c : R →₀ ℝ) : ‖f c‖ = ‖e c‖ := by
    have hinner : ⟪f c, f c⟫_ℝ = ⟪(e c : H), (e c : H)⟫_ℝ := by
      simp only [f, e, LinearMap.codRestrict_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hinner
  have hdense : DenseRange e := by
    intro v
    have hv : (v : H) ∈ closure (Submodule.span ℝ (range x) : Set H) := v.2
    rw [closure_subtype]
    refine closure_mono ?_ hv
    intro w hw
    rw [SetLike.mem_coe, ← Finsupp.range_linearCombination] at hw
    obtain ⟨c, hc⟩ := hw
    exact ⟨e c, mem_range_self c, hc⟩
  let J₀ : K →ₗᵢ[ℝ] H' := f.extendOfIsometry hdense hnorm
  have hJ (u : H) (hu : u ∈ K) : J₀ (K.orthogonalProjectionOnto u) = J₀ ⟨u, hu⟩ := by
    congr 1
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) ⟨u, hu⟩
  refine ⟨J₀.toContinuousLinearMap.comp K.orthogonalProjectionOnto, fun a ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have ha : x a ∈ K := hsub (Submodule.subset_span (mem_range_self a))
    have he : e (Finsupp.single a 1) = ⟨x a, ha⟩ := Subtype.ext (by simp [e])
    change J₀ (K.orthogonalProjectionOnto (x a)) = y a
    rw [hJ _ ha, ← he]
    simp [J₀, LinearMap.extendOfIsometry_eq, f]
  · change ⟪J₀ (K.orthogonalProjectionOnto u), J₀ (K.orthogonalProjectionOnto v)⟫_ℝ = _
    rw [hJ u hu, hJ v hv, J₀.inner_map_map]
    rfl

end MathFinLib
