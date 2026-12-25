/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Probability.Independence.Basic

/-!
# Ottaviani's maximal inequality

Let `S k = X 0 + … + X (k - 1)` be the partial sums of independent variables with values in a normed
group. If from each time `k ≤ N` the sum moves by `a` or more until time `N` with probability at
most `c`, then

  `(1 - c) P(‖S k‖ ≥ a + b for some k ≤ N) ≤ P(‖S N‖ > b)`.

So the maximum of the path is controlled by the end point. No moment and no mean is assumed. The
proof splits the event according to the first `k` with `‖S k‖ ≥ a + b`: this event depends on the
first `k` variables, the rest of the sum does not.

## Main results

* `one_sub_mul_measure_exists_le_norm_sum_le`: Ottaviani's inequality.

## References

* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], Exercise 2.5.9: the case `a = b`,
  up to strict inequalities

## Tags

maximal inequality, Ottaviani, sums of independent variables, random walk, MSC 60E15,
MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- **Ottaviani's inequality.** For independent variables `X j` with values in a separable normed
group, let `S k` be the sum of the first `k`. If `P(‖S N - S k‖ ≥ a) ≤ c` for all `k ≤ N`, then
`(1 - c) P(∃ k ≤ N, ‖S k‖ ≥ a + b) ≤ P(‖S N‖ > b)`. -/
theorem one_sub_mul_measure_exists_le_norm_sum_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω → E} (hX : ∀ j, AEMeasurable (X j) P) (hindep : iIndepFun X P)
    {a b : ℝ} {c : ℝ≥0∞} {N : ℕ}
    (hc : ∀ k ≤ N, P {ω | a ≤ ‖∑ j ∈ Ico k N, X j ω‖} ≤ c) :
    (1 - c) * P {ω | ∃ k ≤ N, a + b ≤ ‖∑ j ∈ range k, X j ω‖}
      ≤ P {ω | b < ‖∑ j ∈ range N, X j ω‖} := by
  have := hindep.isProbabilityMeasure
  -- `F k` is the event that `k` is the first time with `a + b ≤ ‖S k‖`
  set F : ℕ → Set Ω := fun k ↦ {ω | a + b ≤ ‖∑ j ∈ range k, X j ω‖ ∧
    ∀ i < k, ‖∑ j ∈ range i, X j ω‖ < a + b} with hF
  set B : ℕ → Set Ω := fun k ↦ {ω | ‖∑ j ∈ Ico k N, X j ω‖ < a} with hB
  have hS k : AEMeasurable (fun ω ↦ ∑ j ∈ range k, X j ω) P := by fun_prop
  have hF0 k : NullMeasurableSet (F k) P := by
    have h1 : F k = {ω | a + b ≤ ‖∑ j ∈ range k, X j ω‖}
        ∩ ⋂ i ∈ range k, {ω | ‖∑ j ∈ range i, X j ω‖ < a + b} := by ext; simp [hF]
    rw [h1]
    exact (nullMeasurableSet_le aemeasurable_const (hS k).norm).inter
      ((range k).nullMeasurableSet_biInter fun i _ ↦
        nullMeasurableSet_lt (hS i).norm aemeasurable_const)
  have hB0 k : NullMeasurableSet (B k) P :=
    nullMeasurableSet_lt (by fun_prop) aemeasurable_const
  have hB1 k (hk : k ≤ N) : 1 - c ≤ P (B k) := by
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (B k ∪ {ω | a ≤ ‖∑ j ∈ Ico k N, X j ω‖}) := measure_mono fun ω _ ↦ by
        simpa [hB] using lt_or_ge ‖∑ j ∈ Ico k N, X j ω‖ a
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl (hc k hk))
  have hprod k : P (F k ∩ B k) = P (F k) * P (B k) := by
    -- a vector of the first `k` variables as a sequence
    let e : (range k → E) → ℕ → E := fun x j ↦ if h : j ∈ range k then x ⟨j, h⟩ else 0
    have he j : Measurable fun x ↦ e x j := by
      by_cases h : j ∈ range k
      · exact (funext fun x ↦ dite_eq_left h : (fun x ↦ e x j) = fun x ↦ x ⟨j, h⟩) ▸
          measurable_pi_apply _
      · exact (funext fun x ↦ dite_eq_right h : (fun x ↦ e x j) = fun _ ↦ 0) ▸ measurable_const
    have he1 ω i (hi : i ≤ k) : ∑ j ∈ range i, e (fun j : range k ↦ X j ω) j
        = ∑ j ∈ range i, X j ω :=
      sum_congr rfl fun j hj ↦ by
        simp [e, (mem_range.1 hj).trans_le hi]
    have h1 := hindep.indepFun_finset₀ (range k) (Ico k N)
      (by rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 k N) hX
    have hm1 : MeasurableSet {x : range k → E | a + b ≤ ‖∑ j ∈ range k, e x j‖ ∧
        ∀ i < k, ‖∑ j ∈ range i, e x j‖ < a + b} := by
      have h2 i : Measurable fun x ↦ ‖∑ j ∈ range i, e x j‖ :=
        (Finset.measurable_fun_sum _ fun j _ ↦ he j).norm
      have h3 : {x : range k → E | a + b ≤ ‖∑ j ∈ range k, e x j‖ ∧
          ∀ i < k, ‖∑ j ∈ range i, e x j‖ < a + b} = {x | a + b ≤ ‖∑ j ∈ range k, e x j‖}
            ∩ ⋂ i ∈ range k, {x | ‖∑ j ∈ range i, e x j‖ < a + b} := by ext; simp
      rw [h3]
      exact (measurableSet_le measurable_const (h2 k)).inter
        ((range k).measurableSet_biInter fun i _ ↦ measurableSet_lt (h2 i) measurable_const)
    have hm2 : MeasurableSet {y : Ico k N → E | ‖∑ j, y j‖ < a} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h2 := h1.measure_inter_preimage_eq_mul _ _ hm1 hm2
    have h3 : F k = (fun ω (i : range k) ↦ X i ω) ⁻¹' {x : range k → E |
        a + b ≤ ‖∑ j ∈ range k, e x j‖ ∧ ∀ i < k, ‖∑ j ∈ range i, e x j‖ < a + b} := by
      ext ω
      simp only [hF, Set.mem_ofPred_eq, Set.mem_preimage, he1 ω k le_rfl]
      exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by rw [he1 ω i hi.le]
    have h4 : B k = (fun ω (i : Ico k N) ↦ X i ω) ⁻¹' {y : Ico k N → E | ‖∑ j, y j‖ < a} := by
      ext ω
      simp only [hB, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [sum_coe_sort (Ico k N) fun j ↦ X j ω]
    rw [h3, h4, h2]
  have hdisj : Set.Pairwise (range (N + 1) : Set ℕ) (Function.onFun (AEDisjoint P)
      fun k ↦ F k ∩ B k) := by
    intro k _ l _ hkl
    refine (Set.disjoint_left.2 fun ω h1 h2 ↦ ?_).aedisjoint
    rcases lt_or_gt_of_ne hkl with h | h
    · exact (h2.1.2 k h).not_ge h1.1.1
    · exact (h1.1.2 l h).not_ge h2.1.1
  calc (1 - c) * P {ω | ∃ k ≤ N, a + b ≤ ‖∑ j ∈ range k, X j ω‖}
      ≤ (1 - c) * ∑ k ∈ range (N + 1), P (F k) := by
        gcongr
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le _ _)
        classical
        obtain ⟨h1, h2⟩ := Nat.find_spec hω
        refine Set.mem_biUnion (Finset.mem_coe.2 (mem_range_succ_iff.2 h1)) ⟨h2, fun i hi ↦ ?_⟩
        have h3 := Nat.find_min hω hi
        push Not at h3
        exact h3 (hi.le.trans h1)
    _ ≤ ∑ k ∈ range (N + 1), P (F k ∩ B k) := by
        rw [mul_sum]
        refine sum_le_sum fun k hk ↦ ?_
        rw [hprod, mul_comm]
        gcongr
        exact hB1 k (mem_range_succ_iff.1 hk)
    _ = P (⋃ k ∈ range (N + 1), F k ∩ B k) :=
        (measure_biUnion_finset₀ hdisj fun k _ ↦ (hF0 k).inter (hB0 k)).symm
    _ ≤ _ := by
        refine measure_mono (Set.iUnion₂_subset fun k hk ω hω ↦ ?_)
        have h1 : ∑ j ∈ range N, X j ω = ∑ j ∈ range k, X j ω + ∑ j ∈ Ico k N, X j ω :=
          (sum_range_add_sum_Ico _ (mem_range_succ_iff.1 hk)).symm
        have h2 : a + b ≤ ‖∑ j ∈ range k, X j ω‖ := hω.1.1
        have h3 : ‖∑ j ∈ Ico k N, X j ω‖ < a := hω.2
        have h4 := norm_sub_norm_le (∑ j ∈ range k, X j ω) (-∑ j ∈ Ico k N, X j ω)
        rw [norm_neg, sub_neg_eq_add, ← h1] at h4
        change b < ‖_‖
        linarith

end MathFinLib
