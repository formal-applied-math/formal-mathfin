/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.L1Dual

public import MathFinLib.Probability.Martingales.AffineChange
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Perturbing a law that satisfies linear moment restrictions

Adjoin cash to the test functions and take their span in real `L¹`. If it is not
dense, separation produces two distinct **equivalent** probabilities whose midpoint
is the original law. Both give the original means to all the test functions.

## Main definitions

* `momentSpan` is the linear span of cash and the integrable representatives of the tests.

## Main results

* `exists_tilt_of_orthogonal` perturbs the law along a bounded centered direction.
* `exists_tilt_of_notMem_closure_momentSpan` separates a claim outside the closed span
  by two equivalent probabilities with the prescribed moments.
* `exists_tilt_of_not_dense_momentSpan` exhibits a nontrivial midpoint decomposition.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]

## Tags

extremal measure, linear moments, Hahn–Banach separation, MSC 46E30
-/

@[expose] public section

open Filter Set
open scoped ENNReal

open MathFinLib

namespace MeasureTheory

variable {Ω J : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {Y : J → Ω → ℝ}

/-- The linear span of the constant one and the integrable tests in `Y`, modulo
almost sure equality under `Q`. -/
noncomputable def momentSpan (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : J → Ω → ℝ) : Submodule ℝ (Lp ℝ 1 Q) :=
  Submodule.span ℝ (insert (Lp.const 1 Q (1 : ℝ)) {f | ∃ j, f =ᵐ[Q] Y j})

omit [IsProbabilityMeasure Q] in
lemma separate_span (K : Submodule ℝ (Lp ℝ 1 Q))
    {g : Lp ℝ 1 Q} (hg : g ∉ closure (K : Set (Lp ℝ 1 Q))) :
    ∃ F : Lp ℝ 1 Q →L[ℝ] ℝ, (∀ f ∈ K, F f = 0) ∧ 0 < F g := by
  obtain ⟨F, a, hF, ha⟩ := geometric_hahn_banach_closed_point K.convex.closure
    isClosed_closure hg
  have ha' : 0 < a := by simpa using hF 0 (subset_closure K.zero_mem)
  refine ⟨F, fun f hf ↦ ?_, ha'.trans ha⟩
  by_contra h
  have he := hF _ (subset_closure (K.smul_mem (a / F f) hf))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at he
  exact lt_irrefl _ he

/-- A bounded, centered variable orthogonal to all the tests separates
any integrable claim with which it has positive covariance. The two
equivalent probabilities average to the original law. -/
theorem exists_tilt_of_orthogonal (hi : ∀ j, Integrable (Y j) Q)
    {z g : Ω → ℝ} {C : ℝ} (hm : Measurable z) (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C)
    (hz : (∫ ω, z ω ∂Q) = 0) (hY : ∀ j, (∫ ω, z ω * Y j ω ∂Q) = 0)
    (hgi : Integrable g Q) (hg : 0 < ∫ ω, z ω * g ω ∂Q) :
    ∃ c : ℝ, 0 < c ∧ |c| * C < 1 ∧
      let R := affineTilt Q z c
      let S := affineTilt Q z (-c)
      IsEquivProbMeasure Q R ∧ IsEquivProbMeasure Q S ∧ R + S = (2 : ℝ≥0∞) • Q ∧
      (∫ ω, g ω ∂S) < (∫ ω, g ω ∂Q) ∧ (∫ ω, g ω ∂Q) < (∫ ω, g ω ∂R) ∧
      ∀ j, (Integrable (Y j) R ∧ (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) ∧
        (Integrable (Y j) S ∧ (∫ ω, Y j ω ∂S) = ∫ ω, Y j ω ∂Q) := by
  obtain ⟨ω, hω⟩ := hb.exists
  have hC := (norm_nonneg _).trans hω
  let c := (C + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsmall : |c| * C < 1 := by
    rw [abs_of_pos hc, inv_mul_lt_iff₀ (by positivity : 0 < C + 1), mul_one]
    exact lt_add_one _
  have hneg : |-c| * C < 1 := by rwa [abs_neg]
  have hr := isEquivProbMeasure_affineTilt hm hb hsmall hz
  have hs := isEquivProbMeasure_affineTilt hm hb hneg hz
  have hr' := integrable_and_integral_affineTilt (E := ℝ) hm hb hsmall
  have hs' := integrable_and_integral_affineTilt (E := ℝ) hm hb hneg
  simp only [smul_eq_mul] at hr' hs'
  refine ⟨c, hc, hsmall, hr, hs, affineTilt_add_neg hm hb hsmall, ?_, ?_, fun j ↦ ?_⟩
  · rw [(hs' _ hgi).2]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hg)
  · rw [(hr' _ hgi).2]
    exact lt_add_of_pos_right _ (mul_pos hc hg)
  · have h₁ := hr' _ (hi j)
    have h₂ := hs' _ (hi j)
    rw [hY j, mul_zero, add_zero] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- A payoff outside the closed span has a strictly higher and a strictly lower
mean under equivalent probabilities with unchanged test means. Their midpoint is
the original probability. -/
theorem exists_tilt_of_notMem_closure_momentSpan (hi : ∀ j, Integrable (Y j) Q)
    {g : Lp ℝ 1 Q} (hd : g ∉ closure (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    ∃ R S : Measure Ω, IsEquivProbMeasure Q R ∧ IsEquivProbMeasure Q S ∧
      R + S = (2 : ℝ≥0∞) • Q ∧
      (∫ ω, g ω ∂S) < (∫ ω, g ω ∂Q) ∧ (∫ ω, g ω ∂Q) < (∫ ω, g ω ∂R) ∧
      ∀ j, (Integrable (Y j) R ∧ (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) ∧
        (Integrable (Y j) S ∧ (∫ ω, Y j ω ∂S) = ∫ ω, Y j ω ∂Q) := by
  obtain ⟨F, hF, hg⟩ := separate_span _ hd
  obtain ⟨z, hb, he⟩ := Lp.exists_bounded_dual F
  rw [he] at hg
  have hz : (∫ ω, z ω ∂Q) = 0 := by
    have h := hF (Lp.const 1 Q (1 : ℝ)) (Submodule.subset_span (mem_insert _ _))
    rw [he] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [Lp.coeFn_const 1 Q (1 : ℝ)] with ω hω
    rw [hω, Function.const_apply, mul_one]
  have hY (j : J) : (∫ ω, z ω * Y j ω ∂Q) = 0 := by
    have hj := (hi j).coeFn_toL1
    have h := hF (hi j).toL1 (Submodule.subset_span (Or.inr ⟨j, hj⟩))
    rw [he] at h
    exact (integral_congr_ae (hj.mono fun _ hω ↦ by rw [hω])).symm.trans h
  obtain ⟨_, _, _, hr, hs, ha, hlo, hhi, hy⟩ :=
    exists_tilt_of_orthogonal hi (Lp.stronglyMeasurable z).measurable hb hz hY
      (L1.integrable_coeFn g) hg
  exact ⟨_, _, hr, hs, ha, hlo, hhi, hy⟩

/-- If cash and the tests fail to span a dense subspace of `L¹(Q)`, the law `Q`
is the midpoint of two probabilities preserving all test means. Each law has the
same null sets as `Q`. The first is different from `Q`. -/
theorem exists_tilt_of_not_dense_momentSpan (hi : ∀ j, Integrable (Y j) Q)
    (hd : ¬Dense (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    ∃ R S : Measure Ω, IsEquivProbMeasure Q R ∧ IsEquivProbMeasure Q S ∧
      R ≠ Q ∧ R + S = (2 : ℝ≥0∞) • Q ∧
      ∀ j, (Integrable (Y j) R ∧ (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) ∧
        (Integrable (Y j) S ∧ (∫ ω, Y j ω ∂S) = ∫ ω, Y j ω ∂Q) := by
  obtain ⟨g, hg⟩ := not_forall.mp hd
  obtain ⟨R, S, hr, hs, he, _, hgt, hy⟩ :=
    exists_tilt_of_notMem_closure_momentSpan hi hg
  exact ⟨R, S, hr, hs, fun h ↦ hgt.ne (by rw [h]), he, hy⟩

end MeasureTheory
