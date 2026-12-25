/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import MathFinLib.Init
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-!
# Measures whose values are natural numbers

A nonzero measure whose values on the measurable sets of a standard Borel space are natural numbers
has an atom. If no point has mass above `1`, then it counts the points of a finite set. That the
values are natural numbers has to be checked only for the whole space and on a `π`-system which
generates the `σ`-algebra, so for a random measure it is enough to look at countably many sets if
the `σ`-algebra is countably generated.

## Main results

* `MeasureTheory.Measure.exists_nat_eq_of_isPiSystem`: natural values on a generating `π`-system
  and a natural total mass give natural values on all measurable sets.
* `MeasureTheory.Measure.exists_singleton_ne_zero_of_forall_exists_nat`: on a standard Borel space
  such a measure has an atom, if it is not `0`.
* `MeasureTheory.Measure.eq_count_restrict_of_forall_exists_nat`: on a standard Borel space such a
  measure counts the points of a finite set, if every point has mass at most `1`.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Chapter 6

## Tags

point process, counting measure, atom, standard Borel space, MSC 60G55, MSC 60G57
-/

@[expose] public section

namespace MeasureTheory.Measure

open Set
open scoped ENNReal

variable {S : Type*} {m0 : MeasurableSpace S} {μ : Measure S}

/-- Let the values of a measure on a `π`-system which generates the `σ`-algebra, and the total mass,
be natural numbers. Then its value on every measurable set is a natural number. -/
theorem exists_nat_eq_of_isPiSystem {C : Set (Set S)}
    (hgen : m0 = MeasurableSpace.generateFrom C) (hC : IsPiSystem C)
    (h : ∀ A ∈ C, ∃ k : ℕ, μ A = k) (huniv : ∃ k : ℕ, μ univ = k) {B : Set S}
    (hB : MeasurableSet B) : ∃ k : ℕ, μ B = k := by
  obtain ⟨n, hn⟩ := huniv
  have hfin : IsFiniteMeasure μ := ⟨by simp [hn]⟩
  induction B, hB using MeasurableSpace.induction_on_inter hgen hC with
  | empty => exact ⟨0, by simp⟩
  | basic A hA => exact h A hA
  | compl A hA ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨n - k, by rw [measure_compl hA (measure_ne_top _ _), hn, hk, ENNReal.natCast_sub]⟩
  | iUnion f hd hf ih =>
    choose k hk using ih
    have h1 : ∑' i, μ (f i) ≠ ∞ := by
      rw [← measure_iUnion hd hf]
      exact measure_ne_top _ _
    have h2 : {i | 1 ≤ μ (f i)}.Finite := ENNReal.finite_const_le_of_tsum_ne_top h1 one_ne_zero
    refine ⟨∑ i ∈ h2.toFinset, k i, ?_⟩
    rw [measure_iUnion hd hf, tsum_eq_sum (s := h2.toFinset) fun i hi ↦ ?_]
    · simp [hk]
    · rw [hk]
      have h3 : ¬(1 : ℝ≥0∞) ≤ k i := by simpa [hk] using hi
      have h4 : k i < 1 := by exact_mod_cast not_le.1 h3
      simp [Nat.lt_one_iff.1 h4]

variable [StandardBorelSpace S]

/-- A nonzero measure on a standard Borel space whose values on the measurable sets are natural
numbers has an atom. -/
theorem exists_singleton_ne_zero_of_forall_exists_nat
    (h : ∀ B, MeasurableSet B → ∃ k : ℕ, μ B = k) (h0 : μ ≠ 0) : ∃ x, μ {x} ≠ 0 := by
  classical
  have hfin : IsFiniteMeasure μ := by
    obtain ⟨k, hk⟩ := h univ .univ
    exact ⟨by simp [hk]⟩
  -- a set of the smallest positive mass
  have h1 : ∃ k : ℕ, k ≠ 0 ∧ ∃ B, MeasurableSet B ∧ μ B = k := by
    obtain ⟨k, hk⟩ := h univ .univ
    refine ⟨k, fun hk0 ↦ h0 (Measure.measure_univ_eq_zero.1 (by simp [hk, hk0])), univ, .univ, hk⟩
  obtain ⟨hk0, B, hB, hk⟩ := Nat.find_spec h1
  set k := Nat.find h1
  have hk1 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk0
  have h2 : IsZeroOneMeasure ((k : ℝ≥0∞)⁻¹ • μ.restrict B) := by
    refine ⟨fun A hA ↦ ?_⟩
    obtain ⟨j, hj⟩ := h (A ∩ B) (hA.inter hB)
    rw [smul_apply, Measure.restrict_apply hA, hj, smul_eq_mul]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have h3 : k ≤ j := Nat.find_min' h1 ⟨hj0, A ∩ B, hA.inter hB, hj⟩
      have h4 : j ≤ k := by
        have := hj ▸ hk ▸ measure_mono (μ := μ) (inter_subset_right (s := A) (t := B))
        exact_mod_cast this
      right
      rw [le_antisymm h4 h3, ENNReal.inv_mul_cancel hk1 (ENNReal.natCast_ne_top _)]
  have h3 : NeZero ((k : ℝ≥0∞)⁻¹ • μ.restrict B) := ⟨fun h4 ↦ by
    have h5 := congrArg (· univ) h4
    simp [hk, hk0] at h5⟩
  obtain ⟨x, hx⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (k : ℝ≥0∞)⁻¹ • μ.restrict B)
  refine ⟨x, fun h4 ↦ ?_⟩
  have h5 := congrArg (· {x}) hx
  simp only [smul_apply, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null inter_subset_left h4, smul_zero, Measure.dirac_apply_of_mem
      (mem_singleton x)] at h5
  exact zero_ne_one h5

/-- **Measures with natural values and simple points.** If the values of a measure on the measurable
sets of a standard Borel space are natural numbers and every point has mass at most `1`, then it
counts the points of a finite set. -/
theorem eq_count_restrict_of_forall_exists_nat (h : ∀ B, MeasurableSet B → ∃ k : ℕ, μ B = k)
    (h1 : ∀ x, μ {x} ≤ 1) :
    {x | μ {x} ≠ 0}.Finite ∧ μ = (Measure.count : Measure S).restrict {x | μ {x} ≠ 0} := by
  set Z := {x | μ {x} ≠ 0}
  have hfin : μ univ ≠ ∞ := by
    obtain ⟨k, hk⟩ := h univ .univ
    simp [hk]
  have hone (x : S) (hx : x ∈ Z) : μ {x} = 1 := by
    obtain ⟨k, hk⟩ := h {x} (measurableSet_singleton x)
    have h2 := h1 x
    rw [hk] at h2 ⊢
    have h3 : k ≤ 1 := by exact_mod_cast h2
    have h4 : k ≠ 0 := fun h4 ↦ hx (by simp [hk, h4])
    simp [show k = 1 by lia]
  have hZ : Z.Finite := by
    have h2 := Measure.finite_const_le_meas_of_disjoint_iUnion μ one_pos
      (As := fun x : S ↦ {x}) (fun x ↦ measurableSet_singleton x)
      (fun x y hxy ↦ disjoint_singleton.2 hxy) (measure_ne_top_of_subset (subset_univ _) hfin)
    exact h2.subset fun x hx ↦ (hone x hx).ge
  refine ⟨hZ, ?_⟩
  have h2 : μ.restrict Zᶜ = 0 := by
    by_contra h3
    obtain ⟨x, hx⟩ := exists_singleton_ne_zero_of_forall_exists_nat (μ := μ.restrict Zᶜ)
      (fun B hB ↦ by
        rw [Measure.restrict_apply hB]
        exact h _ (hB.inter hZ.measurableSet.compl)) h3
    rw [Measure.restrict_apply (measurableSet_singleton x)] at hx
    by_cases hxZ : x ∈ Z
    · exact hx (by simp [hxZ])
    · exact hxZ fun h4 ↦ hx (measure_mono_null inter_subset_left h4)
  refine Measure.ext fun B hB ↦ ?_
  have h3 : μ (B \ Z) = 0 := by
    have := congrArg (· B) h2
    simpa [Measure.restrict_apply hB, Set.sdiff_eq] using this
  have h4 : (B ∩ Z).Finite := hZ.subset inter_subset_right
  rw [Measure.restrict_apply hB, ← measure_inter_add_sdiff B hZ.measurableSet, h3, add_zero,
    Measure.count_apply_finite _ h4]
  nth_rw 1 [← h4.coe_toFinset]
  rw [← sum_measure_singleton, Finset.sum_congr rfl fun x hx ↦ hone x (h4.mem_toFinset.1 hx).2]
  simp

end MeasureTheory.Measure
