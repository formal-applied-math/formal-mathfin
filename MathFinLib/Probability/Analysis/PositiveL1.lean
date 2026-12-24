/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

/-!
# From local positivity to a strictly positive element of a closed subspace

Let `D` be a closed subspace of real `L¹` on a finite measure space. Suppose that every
event of positive measure has positive integral against some nonnegative element of `D`.
A single element of `D` is then strictly positive almost everywhere.

Choose functions whose positive sets approach the supremum in measure. Sum positive
multiples of them with summable norms. The result is still in `D`, and its positive set
is maximal in measure. Adding any nonnegative member of `D` cannot enlarge that set up
to null sets. The hypothesis rules out a complement of positive measure.

## Main results

* `exists_ae_pos_of_forall_exists_setIntegral_pos` gives one strictly positive member of the
  subspace from separate tests on the events of positive measure.

## References

* [W. Schachermayer, *Introduction to the Mathematics of Financial Markets*][Schachermayer2000],
  Section 4

## Tags

positive functions, closed subspace, Kreps–Yan, MSC 46E30
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A countable family of nonnegative members of a closed subspace can be combined into
a single member covering the positive set of each one, modulo null sets. -/
theorem combine_positive_sets (D : Submodule ℝ (Lp ℝ 1 P)) (hc : IsClosed (D : Set (Lp ℝ 1 P)))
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
      D.sum_mem fun n _ ↦ D.smul_mem (a n) (hv n))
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

/-- If nonnegative elements of a closed real `L¹` subspace can charge each positive
event, the subspace contains a strictly positive element. -/
theorem exists_ae_pos_of_forall_exists_setIntegral_pos [IsFiniteMeasure P]
    (D : Submodule ℝ (Lp ℝ 1 P)) (hc : IsClosed (D : Set (Lp ℝ 1 P)))
    (h : ∀ A : Set Ω, MeasurableSet A → P A ≠ 0 →
      ∃ z ∈ D, (∀ᵐ ω ∂P, 0 ≤ z ω) ∧ 0 < ∫ ω in A, z ω ∂P) :
    ∃ z ∈ D, ∀ᵐ ω ∂P, 0 < z ω := by
  let U : Set ℝ≥0∞ := {r | ∃ z ∈ D, (∀ᵐ ω ∂P, 0 ≤ z ω) ∧ P {ω | 0 < z ω} = r}
  have hzero : ∀ᵐ ω ∂P, 0 ≤ (0 : Lp ℝ 1 P) ω := by
    filter_upwards [Lp.coeFn_zero ℝ 1 P] with ω hω
    exact le_of_eq hω.symm
  have hU : U.Nonempty := ⟨_, 0, D.zero_mem, hzero, rfl⟩
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_tendsto_sSup hU (OrderTop.bddAbove U)
  choose v hv hp hm using hu'
  obtain ⟨z, hz, hzp, hcov⟩ := combine_positive_sets D hc v hv hp
  let A := {ω | 0 < z ω}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable z).measurable
  have hsup : sSup U ≤ P A := by
    refine le_of_tendsto hu (Eventually.of_forall fun i ↦ ?_)
    rw [← hm]
    exact measure_mono_ae (hcov i)
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have hn' : P Aᶜ ≠ 0 := hn
  obtain ⟨w, hw, hwp, hwA⟩ := h _ hA.compl hn'
  let B := {ω | 0 < (z + w) ω}
  have hge : P B ≤ P A := (le_sSup (s := U) (a := P B) ⟨z + w, D.add_mem hz hw, by
    filter_upwards [hzp, hwp, Lp.coeFn_add z w] with ω h1 h2 he
    rw [he]
    exact add_nonneg h1 h2, rfl⟩).trans hsup
  have hsub : A ≤ᵐ[P] B := by
    filter_upwards [hwp, Lp.coeFn_add z w] with ω hω he
    change 0 < z ω → 0 < (z + w) ω
    rw [he]
    exact fun hz' ↦ add_pos_of_pos_of_nonneg hz' hω
  have he := ae_eq_of_ae_subset_of_measure_ge hsub hge hA.nullMeasurableSet (measure_ne_top _ _)
  apply hwA.ne'
  apply integral_eq_zero_of_ae
  apply (ae_restrict_iff' hA.compl).mpr
  filter_upwards [he, hzp, hwp, Lp.coeFn_add z w] with ω hω h1 h2 h3
  intro hnω
  have hB : ω ∉ B := fun hb ↦ hnω (hω.mpr hb)
  change ¬0 < (z + w) ω at hB
  rw [h3, Pi.add_apply, not_lt] at hB
  change w ω = 0
  linarith

end MeasureTheory
