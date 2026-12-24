/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.Exhaustion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

/-!
# From local positivity to a strictly positive element of a closed cone

Let `D` be a closed convex cone in real `L¹` on a finite measure space, for example a closed
subspace. Suppose that every event of positive measure has positive integral against some
nonnegative element of `D`. A single element of `D` is then strictly positive almost everywhere.

Countably many nonnegative members of `D` can be combined: positive multiples with summable
norms have a sum in `D`, and it is positive wherever one of them is. So the sets on which a
nonnegative member of `D` is positive have a largest one, up to null sets. The hypothesis
rules out that its complement has positive measure.

## Main results

* `exists_ae_pos_of_forall_exists_setIntegral_pos` gives one strictly positive member of the
  cone from separate tests on the events of positive measure.

## References

* [W. Schachermayer, *Introduction to the Mathematics of Financial Markets*][Schachermayer2000],
  Section 4

## Tags

positive functions, closed convex cone, Kreps–Yan, MSC 46E30
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A countable family of nonnegative members of a closed convex cone can be combined into
a single member covering the positive set of each one, modulo null sets. -/
theorem combine_positive_sets (D : PointedCone ℝ (Lp ℝ 1 P))
    (hc : IsClosed (D : Set (Lp ℝ 1 P)))
    (v : ℕ → Lp ℝ 1 P) (hv : ∀ n, v n ∈ D) (hp : ∀ n, ∀ᵐ ω ∂P, 0 ≤ v n ω) :
    ∃ z ∈ D, (∀ᵐ ω ∂P, 0 ≤ z ω) ∧ ∀ n, {ω | 0 < v n ω} ≤ᵐ[P] {ω | 0 < z ω} := by
  let a (n : ℕ) := (1 / 2 : ℝ) ^ n / (1 + ‖v n‖)
  let f (n : ℕ) := a n • v n
  have ha (n) : 0 < a n := by unfold a; positivity
  have hnorm : Summable (fun n ↦ ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ summable_geometric_two
    intro n
    rw [show f n = a n • v n from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (ha n)]
    have hl : ‖v n‖ ≤ 1 + ‖v n‖ := le_add_of_nonneg_left zero_le_one
    refine (mul_le_mul_of_nonneg_left hl (ha n).le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : (1 : ℝ) + ‖v n‖ ≠ 0)
  have hs := hnorm.of_norm
  let z := ∑' n, f n
  have hz : z ∈ D :=
    hc.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s ↦
      D.sum_mem fun n _ ↦ D.smul_mem (ha n).le (hv n))
  have he : ∀ᵐ ω ∂P, ∀ n, f n ω = a n * v n ω := by
    refine ae_all_iff.mpr fun n ↦ ?_
    exact Lp.coeFn_smul (a n) (v n)
  have hsum := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hnorm)
  have hnb : ∀ᵐ ω ∂P, ∀ n, 0 ≤ f n ω := by
    filter_upwards [ae_all_iff.mpr hp, he] with ω hω hf
    exact fun n ↦ (hf n).symm ▸ mul_nonneg (ha n).le (hω n)
  refine ⟨z, hz, ?_, fun n ↦ ?_⟩
  · filter_upwards [hnb, hsum] with ω hf hω
    exact hω.nonneg hf
  · filter_upwards [hnb, hsum, he] with ω hf hω heq
    intro hn
    have hl : f n ω ≤ z ω := by
      simpa only [hω.tsum_eq] using hω.summable.le_tsum n (fun i _ ↦ hf i)
    exact (show 0 < f n ω by rw [heq]; exact mul_pos (ha n) hn).trans_le hl

/-- If nonnegative elements of a closed convex cone in real `L¹` can charge each positive
event, the cone contains a strictly positive element. -/
theorem exists_ae_pos_of_forall_exists_setIntegral_pos [IsFiniteMeasure P]
    (D : PointedCone ℝ (Lp ℝ 1 P)) (hc : IsClosed (D : Set (Lp ℝ 1 P)))
    (h : ∀ A : Set Ω, MeasurableSet A → P A ≠ 0 →
      ∃ z ∈ D, (∀ᵐ ω ∂P, 0 ≤ z ω) ∧ 0 < ∫ ω in A, z ω ∂P) :
    ∃ z ∈ D, ∀ᵐ ω ∂P, 0 < z ω := by
  obtain ⟨A, ⟨hA, z, hz, hz0, hAz⟩, hmax⟩ := exists_mem_forall_ae_le (μ := P)
    (𝒮 := {A | MeasurableSet A ∧ ∃ z ∈ D, (∀ᵐ ω ∂P, 0 ≤ z ω) ∧ A ≤ᵐ[P] {ω | 0 < z ω}})
    ⟨∅, .empty, 0, D.zero_mem, (Lp.coeFn_zero ℝ 1 P).symm.le, .of_forall fun _ h ↦ h.elim⟩
    (fun _ h ↦ h.1) fun A hA ↦ by
      choose hm v hv hv0 hAv using hA
      obtain ⟨z, hz, hz0, hcov⟩ := combine_positive_sets D hc v hv hv0
      refine ⟨.iUnion hm, z, hz, hz0, ?_⟩
      filter_upwards [ae_all_iff.2 hAv, ae_all_iff.2 hcov] with ω h1 h2 hω
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hω
      exact h2 n (h1 n hn)
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have hpos (w : Lp ℝ 1 P) : MeasurableSet {ω | 0 < w ω} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable w).measurable
  obtain ⟨w, hw, hw0, hwA⟩ := h _ (hpos z).compl hn
  refine hwA.ne' (integral_eq_zero_of_ae ((ae_restrict_iff' (hpos z).compl).2 ?_))
  filter_upwards [hmax _ ⟨hpos w, w, hw, hw0, .rfl⟩, hAz, hw0] with ω h1 h2 h3 hω
  exact le_antisymm (not_lt.1 fun h4 ↦ hω (h2 (h1 h4))) h3

end MeasureTheory
