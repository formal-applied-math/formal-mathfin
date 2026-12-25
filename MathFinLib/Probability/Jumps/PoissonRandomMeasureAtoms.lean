/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.NatValuedMeasure
public import MathFinLib.Probability.Jumps.JumpMeasure
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureCounts
public import Mathlib.MeasureTheory.SetAlgebra

/-!
# The points of a Poisson random measure

`IsPoissonRandomMeasure` prescribes the laws of the numbers `N ω B` of points and their
independence. It does not say that `N ω` is a sum of unit masses. Here this is proved for the time
axis with marks: if the marks lie in a standard Borel space and `ν` is `σ`-finite, then almost
surely `N ω` counts the points of a countable set, and no two of these points have the same time. So
a Poisson random measure of intensity `dt ⊗ ν` is almost surely a measure of jumps.

## Main results

* `IsPoissonRandomMeasure.ae_forall_exists_nat_count_eq`: almost surely the numbers of points in all
  measurable subsets of a set of finite intensity are natural numbers.
* `IsPoissonRandomMeasure.ae_exists_eq_count_restrict`: the set of the points.
* `IsPoissonRandomMeasure.ae_isJumpMeasure`: a Poisson random measure in time and marks is a measure
  of jumps, if there is at least one mark.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Chapters 3 and 6
* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §2.3

## Tags

Poisson random measure, simple point process, jump measure, marked point process, MSC 60G55,
MSC 60G57
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace IsPoissonRandomMeasure

variable {S Ω : Type*} {m0 : MeasurableSpace S} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {N : Ω → Measure S} {m : Measure S}

/-- Almost surely the number of points is a natural number for all measurable subsets of a set of
finite intensity at once, if the `σ`-algebra of the space is countably generated. -/
theorem ae_forall_exists_nat_count_eq [MeasurableSpace.CountablyGenerated S]
    (hN : IsPoissonRandomMeasure N m P) {R : Set S} (hR : MeasurableSet R) (hfin : m R ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ B, MeasurableSet B → ∃ k : ℕ, N ω (B ∩ R) = k := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet S)
  have hC : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hCc : C.Countable :=
    countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet)
  have hgen : m0 = MeasurableSpace.generateFrom C := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hCm (A : Set S) (hA : A ∈ C) : MeasurableSet A := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  filter_upwards [(ae_ball_iff hCc).2 fun A hA ↦ hN.ae_exists_nat_count_eq ((hCm A hA).inter hR)
    (measure_ne_top_of_subset inter_subset_right hfin)] with ω hω B hB
  have h1 (A : Set S) (hA : A ∈ C) : ∃ k : ℕ, (N ω).restrict R A = k := by
    rw [Measure.restrict_apply (hCm A hA)]
    exact hω A hA
  simpa [Measure.restrict_apply hB] using Measure.exists_nat_eq_of_isPiSystem hgen
    (fun s hs t ht _ ↦ hC.inter_mem hs ht) h1 (h1 _ hC.univ_mem) hB

variable {E : Type*} {mE : MeasurableSpace E} [StandardBorelSpace E] {ν : Measure E}
  [SigmaFinite ν] {N : Ω → Measure (ℝ × E)}

/-- **A Poisson random measure in time and marks counts points.** Let the marks lie in a standard
Borel space, and let `ν` be `σ`-finite. Then a Poisson random measure of intensity `dt ⊗ ν` is
almost surely the counting measure of a countable set of points `(s, x)` with `0 < s`, at most one
for each time `s`. -/
theorem ae_exists_eq_count_restrict (hN : IsPoissonRandomMeasure N (referenceIntensity ν) P) :
    ∀ᵐ ω ∂P, ∃ Z : Set (ℝ × E), Z.Countable ∧ Z ⊆ Ioi 0 ×ˢ univ ∧ InjOn Prod.fst Z ∧
      N ω = (Measure.count : Measure (ℝ × E)).restrict Z := by
  have := hN.isProbabilityMeasure
  let R := spanningSets (referenceIntensity ν)
  have hR (n : ℕ) : MeasurableSet (R n) := measurableSet_spanningSets _ n
  have h0 : referenceIntensity ν (Iic (0 : ℝ) ×ˢ univ) = 0 := by
    rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ici, Icc_self, Real.volume_singleton, zero_mul]
  filter_upwards [ae_all_iff.2 fun n ↦ hN.ae_forall_exists_nat_count_eq (hR n)
    (measure_spanningSets_lt_top _ n).ne, hN.ae_count_eq_zero (measurableSet_Iic.prod .univ) h0,
    PoissonRandomMeasure.ae_count_instant ⟨N, hN⟩ .univ] with ω h1 h2 h3
  have h3 (s : ℝ) : N ω ({s} ×ˢ univ) ≤ 1 := by rcases h3 s with h | h <;> simp [h]
  set Z := {z | N ω {z} ≠ 0}
  have hZ (n : ℕ) : (Z ∩ R n).Finite ∧
      (N ω).restrict (R n) = (Measure.count : Measure (ℝ × E)).restrict (Z ∩ R n) := by
    have h4 : {z | (N ω).restrict (R n) {z} ≠ 0} = Z ∩ R n := by
      ext z
      by_cases hz : z ∈ R n
      · simp [Z, hz]
      · simp [Z, hz]
    rw [← h4]
    refine Measure.eq_count_restrict_of_forall_exists_nat (fun B hB ↦ ?_) fun z ↦ ?_
    · rw [Measure.restrict_apply hB]
      exact h1 n B hB
    · refine (Measure.restrict_apply_le _ _).trans ((measure_mono ?_).trans (h3 z.1))
      exact singleton_subset_iff.2 ⟨rfl, mem_univ _⟩
  have hZc : Z.Countable := by
    rw [← inter_univ Z, ← iUnion_spanningSets (referenceIntensity ν), inter_iUnion]
    exact countable_iUnion fun n ↦ (hZ n).1.countable
  refine ⟨Z, hZc, fun z hz ↦ ?_, fun z hz w hw hzw ↦ ?_, ?_⟩
  · by_contra h4
    have h5 : z ∈ Iic (0 : ℝ) ×ˢ univ := ⟨not_lt.1 fun h5 ↦ h4 ⟨h5, mem_univ _⟩, mem_univ _⟩
    exact hz (measure_mono_null (singleton_subset_iff.2 h5) h2)
  · by_contra h4
    have h5 (z : ℝ × E) (hz : z ∈ Z) : 1 ≤ N ω {z} := by
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets (referenceIntensity ν)).ge (mem_univ z))
      obtain ⟨k, hk⟩ := h1 n {z} (measurableSet_singleton z)
      rw [inter_eq_left.2 (singleton_subset_iff.2 hn)] at hk
      rw [hk]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h6 ↦ hz (by simp [hk, h6])
    have h6 : N ω {z, w} = N ω {z} + N ω {w} := by
      rw [insert_eq, measure_union (disjoint_singleton.2 h4) (measurableSet_singleton w)]
    have h7 : N ω {z, w} ≤ 1 := (measure_mono (by
      rintro u (rfl | rfl)
      · exact ⟨rfl, mem_univ _⟩
      · exact ⟨hzw.symm, mem_univ _⟩)).trans (h3 z.1)
    have h8 := (add_le_add (h5 z hz) (h5 w hw)).trans (h6 ▸ h7)
    norm_num at h8
  · refine Measure.ext_of_iUnion_eq_univ (iUnion_spanningSets (referenceIntensity ν)) fun n ↦ ?_
    rw [Measure.restrict_restrict (hR n), inter_comm]
    exact (hZ n).2

/-- A Poisson random measure in time and marks is almost surely a measure of jumps, if the marks
form a nonempty standard Borel space and `ν` is `σ`-finite. -/
theorem ae_isJumpMeasure [Nonempty E]
    (hN : IsPoissonRandomMeasure N (referenceIntensity ν) P) :
    ∀ᵐ ω ∂P, IsJumpMeasure (N ω) := by
  classical
  filter_upwards [hN.ae_exists_eq_count_restrict] with ω ⟨Z, hZ, h0, h1, h⟩
  let x (s : ℝ≥0) : E := if h : ∃ x, ((s : ℝ), x) ∈ Z then h.choose else Classical.arbitrary E
  have hx : Z = (fun s : ℝ≥0 ↦ ((s : ℝ), x s)) '' {s | ∃ x, ((s : ℝ), x) ∈ Z} := by
    ext ⟨s, y⟩
    constructor
    · intro hz
      lift s to ℝ≥0 using le_of_lt (h0 hz).1
      have h2 : ∃ x, ((s : ℝ), x) ∈ Z := ⟨y, hz⟩
      refine ⟨s, h2, ?_⟩
      simp only [x, dite_eq_left h2]
      exact h1 h2.choose_spec hz rfl
    · rintro ⟨r, hr, h2⟩
      rw [← h2]
      simp only [x, dite_eq_left (mem_ofPred_eq ▸ hr)]
      exact Exists.choose_spec hr
  rw [h, hx]
  refine isJumpMeasure_count_restrict ((hZ.image fun z ↦ z.1.toNNReal).mono ?_) x
  rintro s ⟨y, hy⟩
  exact ⟨_, hy, Real.toNNReal_coe⟩

end IsPoissonRandomMeasure

end MathFinLib
