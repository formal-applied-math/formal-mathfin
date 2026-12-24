/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

/-!
# Separating bounded functions by finitely many moments

Suppose an integrable family `X i` on a finite measure space separates bounded measurable
functions up to almost sure equality. Then there is a bounded family `Y i` such that each
bounded measurable function has two reconstructions. Its moments against `X` give the
coefficients in the family `Y`, and its moments against `Y` give the coefficients in `X`.

The hypothesis and the conclusion can be restricted to a sub-σ-algebra. The family need
not be linearly independent. The distinction between `X` and `Y` matters for financial
applications. Gains may be unbounded, whereas instruments for future trades must be bounded.

## Main definitions

* `SeparatingMoments.tests` is the submodule of bounded observable functions.
* `SeparatingMoments.moment` pairs a test function with an integrable variable.

## Main results

* `exists_bounded_reconstruction_of_separating_integrals` constructs a bounded dual family
  by lifting the coordinate vectors through a linear section on the range of the moment map.

## Tags

duality, bounded measurable functions, moment conditions, MSC 60G42
-/

@[expose] public section

namespace MeasureTheory

namespace SeparatingMoments

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- A linear map has a right inverse on its range, extendable to the whole codomain. -/
theorem exists_section_on_range {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (L : E →ₗ[ℝ] G) :
    ∃ R : G →ₗ[ℝ] E, ∀ x, L (R (L x)) = L x := by
  obtain ⟨T, hT⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨R, hR⟩ := T.exists_extend
  refine ⟨R, fun x ↦ ?_⟩
  have he : R (L x) = T (L.rangeRestrict x) := DFunLike.congr_fun hR (L.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hT (L.rangeRestrict x))

/-- Bounded functions measurable for the chosen information, before quotienting by null sets. -/
def tests (m : MeasurableSpace Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | StronglyMeasurable[m] f ∧ ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C}
  zero_mem' := ⟨stronglyMeasurable_zero, 0, fun ω ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨hx, C, hC⟩ ⟨hy, D, hD⟩
    exact ⟨hx.add hy, C + D, fun ω ↦ (norm_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩
  smul_mem' := by
    rintro a x ⟨hx, C, hC⟩
    refine ⟨stronglyMeasurable_const.smul hx, ‖a‖ * C, fun ω ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg a)

variable {m : MeasurableSpace Ω}

theorem integral_test_mul (hm : m ≤ m0) {g : Ω → ℝ} (hg : Integrable g μ)
    (f : tests m) : Integrable (fun ω ↦ f.val ω * g ω) μ := by
  obtain ⟨hf, C, hC⟩ := f.property
  exact hg.bdd_mul (hf.mono hm).aestronglyMeasurable (ae_of_all _ hC)

/-- The integral pairing against an integrable density on the space of bounded tests. -/
noncomputable def moment (hm : m ≤ m0) {g : Ω → ℝ} (hg : Integrable g μ) :
    tests m →ₗ[ℝ] ℝ where
  toFun f := ∫ ω, f.val ω * g ω ∂μ
  map_add' f f' := by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integral_test_mul hm hg f) (integral_test_mul hm hg f')
  map_smul' a f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul _ _

end SeparatingMoments

open SeparatingMoments

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {m : MeasurableSpace Ω}

variable [Fintype ι] [IsFiniteMeasure μ]

/-- **Reconstruction from a separating family of moments.** The bounded functions `Y i`
can be used both for reconstruction from the original moments and as instruments recovering
the coefficients of the original family. All identities are up to almost sure equality. -/
theorem exists_bounded_reconstruction_of_separating_integrals (hm : m ≤ m0)
    (X : ι → Ω → ℝ) (hmX : ∀ i, StronglyMeasurable[m] (X i)) (hiX : ∀ i, Integrable (X i) μ)
    (hsep : ∀ f : Ω → ℝ, StronglyMeasurable[m] f → (∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) →
      (∀ i, ∫ ω, f ω * X i ω ∂μ = 0) → f =ᵐ[μ] 0) :
    ∃ Y : ι → Ω → ℝ, (∀ i, StronglyMeasurable[m] (Y i) ∧ ∃ C : ℝ, ∀ ω, ‖Y i ω‖ ≤ C) ∧
      ∀ f : Ω → ℝ, StronglyMeasurable[m] f → (∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) →
        (f =ᵐ[μ] fun ω ↦ ∑ i, (∫ x, f x * X i x ∂μ) * Y i ω) ∧
        (f =ᵐ[μ] fun ω ↦ ∑ i, (∫ x, Y i x * f x ∂μ) * X i ω) := by
  classical
  let L : tests m →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i ↦ moment hm (hiX i)
  obtain ⟨R, hR⟩ := exists_section_on_range L
  let e (i : ι) : ι → ℝ := fun j ↦ if i = j then 1 else 0
  let Y (i : ι) := (R (e i)).val
  have hright (z : tests m) : z.val =ᵐ[μ] (R (L z)).val := by
    have hz : L (z - R (L z)) = 0 := by rw [map_sub, hR, sub_self]
    have he := hsep _ (z - R (L z)).property.1 (z - R (L z)).property.2
      (fun i ↦ congrFun hz i)
    filter_upwards [he] with ω hω
    exact sub_eq_zero.mp hω
  refine ⟨Y, fun i ↦ (R (e i)).property, fun f hf hbf ↦ ⟨?_, ?_⟩⟩
  · let z : tests m := ⟨f, hf, hbf⟩
    refine (hright z).trans (ae_of_all _ fun ω ↦ ?_)
    rw [LinearMap.pi_apply_eq_sum_univ R]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨C, hC⟩ := hbf
  have hi : Integrable f μ :=
    Integrable.of_bound (hf.mono hm).aestronglyMeasurable C (ae_of_all _ hC)
  let a (i : ι) := ∫ x, Y i x * f x ∂μ
  let g (ω : Ω) := ∑ i, a i * X i ω
  have hg : StronglyMeasurable[m] g :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyMeasurable_const.mul (hmX i)
  have hgi : Integrable g μ := integrable_finsetSum _ fun i _ ↦ (hiX i).const_mul _
  -- Test against each event of the sub-σ-algebra and exchange the two finite pairings.
  have hfg : f =ᵐ[μ] μ[g | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hgi (fun _ _ _ ↦ hi.integrableOn)
      (fun A hA _ ↦ ?_) hf.aestronglyMeasurable
    let z : tests m := ⟨A.indicator (fun _ ↦ 1), stronglyMeasurable_const.indicator hA, 1,
      fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]⟩
    have hind (u : Ω → ℝ) : (∫ ω, z.val ω * u ω ∂μ) = ∫ ω in A, u ω ∂μ := by
      rw [← integral_indicator (hm A hA)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ A <;> simp [z, h])
    have hz : moment hm hi z = moment hm hi (R (L z)) := by
      exact integral_congr_ae ((hright z).mono fun ω hω ↦ congrArg (· * f ω) hω)
    rw [← hind f, show (∫ ω, z.val ω * f ω ∂μ) = moment hm hi z from rfl, hz]
    rw [LinearMap.pi_apply_eq_sum_univ R, map_sum]
    unfold g
    rw [integral_finsetSum _ (fun i _ ↦ ((hiX i).const_mul (a i)).integrableOn)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, integral_const_mul, ← hind (X i), mul_comm]
    rfl
  rw [condExp_of_stronglyMeasurable hm hg hgi] at hfg
  exact hfg

end MeasureTheory
