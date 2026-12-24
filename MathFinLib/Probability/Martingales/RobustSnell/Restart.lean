/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.RobustSnell.ConditionalValue

/-!
# Restarting a stopping problem at a discrete stopping time

Let `η` be a stopping time of `𝓕` with finitely many values, and `B` an event that is known at `η`.
A player follows `P ∈ 𝒫` and stops at `τ` off `B`. On `B` the player starts again at `η` with a law
and a stopping time that are optimal up to `ε`. The law that results is in `𝒫`, and the time that
results is a stopping time. So neither stopping nor restarting beats the conditional value `Y`, and
`Y` is a supermartingale along discrete stopping times, under every law in `𝒫`.

The law is built by pasting over the events `B ∩ {η = s}`, one value `s` at a time.

## Main results

* `ConditionalLaws.exists_restart`: the restart, up to `ε`.
* `ConditionalLaws.setIntegral_stop_or_restart_le`: neither stopping nor restarting beats `Y_s`.
* `ConditionalLaws.setIntegral_realValue_le`, `ConditionalLaws.setIntegral_realValue_comp_le`: `Y`
  is a supermartingale, also along discrete stopping times.
* `ConditionalLaws.setIntegral_dyadicAfter_le`: the inequality for the dyadic approximation of two
  stopping times of `𝓕₊`, from which the right limit of `Y` inherits its supermartingale property.

## References

* [A. Neufeld and M. Nutz, *Superreplication under volatility uncertainty for measurable
  claims*][NeufeldNutz2013]

## Tags

dynamic programming, optimal stopping, nondominated model, stopping time, supermartingale,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-! ### Events before a discrete stopping time -/

/-- The part of an event before `η` on which `η = s` is known at time `s`. -/
theorem measurableSet_inter_eq {η : Ω → ℝ≥0} (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0))
    {A : Set Ω} (hA : MeasurableSet[hη.measurableSpace] A) (s : ℝ≥0) :
    MeasurableSet[𝓕 s] (A ∩ {ω | η ω = s}) := by
  have h := (hη.measurableSet_inter_eq_iff A s).1 (hA.inter (hη.measurableSet_eq' s))
  simpa only [WithTop.coe_inj] using h

theorem measurableSet_eq_const {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (s : ℝ≥0) :
    MeasurableSet {ω | η ω = s} := by
  simpa only [WithTop.coe_inj] using 𝓕.le s _ (hη.measurableSet_eq s)

/-- An integral is the sum over the values of a map with finitely many values. -/
theorem setIntegral_eq_sum_of_finite_range {P : Measure Ω} {η : Ω → ℝ≥0}
    (hη : ∀ s, MeasurableSet {ω | η ω = s}) (hfin : (range η).Finite) {f : Ω → ℝ} {E : Set Ω}
    (hE : MeasurableSet E) (hf : IntegrableOn f E P) :
    ∫ ω in E, f ω ∂P = ∑ s ∈ hfin.toFinset, ∫ ω in E ∩ {ω | η ω = s}, f ω ∂P := by
  rw [← integral_biUnion_finset _ (fun s _ ↦ hE.inter (hη s)) (fun s _ t _ hst ↦ ?_)
    fun s _ ↦ hf.mono_set inter_subset_left]
  · congr 2
    ext ω
    simp
  · exact disjoint_left.2 fun ω h h' ↦ hst (h.2.symm.trans h'.2)

namespace ConditionalLaws

variable [StandardBorelSpace Ω] (M : ConditionalLaws 𝓕)
  (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t))

/-! ### Pasting on finitely many events -/

include h𝓕 in
/-- Let `D s ∈ 𝓕 s` be disjoint events, and `Q s ∈ 𝒫` laws that agree with `P` on the events of
`𝓕 s` inside `D s`. Then the law that follows `Q s` on `D s`, for finitely many `s`, and `P`
elsewhere is in `𝒫`. -/
theorem exists_restrict_eq {P : Measure Ω} (hP : P ∈ M.laws) {D : ℝ≥0 → Set Ω}
    (hD : ∀ s, MeasurableSet[𝓕 s] (D s)) (hdisj : Pairwise (Function.onFun Disjoint D))
    {Q : ℝ≥0 → Measure Ω} (hQ : ∀ s, Q s ∈ M.laws)
    (h : ∀ s A, MeasurableSet[𝓕 s] A → A ⊆ D s → Q s A = P A) (S : Finset ℝ≥0) :
    ∃ P' ∈ M.laws, (∀ s ∈ S, P'.restrict (D s) = (Q s).restrict (D s)) ∧
      P'.restrict (⋃ s ∈ S, D s)ᶜ = P.restrict (⋃ s ∈ S, D s)ᶜ := by
  classical
  have hDm (s : ℝ≥0) : MeasurableSet (D s) := 𝓕.le s _ (hD s)
  induction S using Finset.induction_on with
  | empty => exact ⟨P, hP, by simp, rfl⟩
  | insert s S hs ih =>
    obtain ⟨P', hP', h1, h2⟩ := ih
    have hsub : D s ⊆ (⋃ t ∈ S, D t)ᶜ := by
      refine disjoint_left.1 (disjoint_iUnion₂_right.2 fun t ht ↦ ?_)
      exact hdisj (ne_of_mem_of_not_mem ht hs).symm
    have hagree (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) (hAs : A ⊆ D s) : Q s A = P' A := by
      rw [h s A hA hAs, ← Measure.restrict_eq_self P (hAs.trans hsub), ← h2,
        Measure.restrict_eq_self P' (hAs.trans hsub)]
    refine ⟨_, M.restrict_add_restrict_mem h𝓕 hP' (hQ s) (hD s) hagree, fun t ht ↦ ?_, ?_⟩
    · rw [Measure.restrict_add, Measure.restrict_restrict' (hDm s).compl,
        Measure.restrict_restrict' (hDm s)]
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp
      · have hst : Disjoint (D t) (D s) := hdisj (ne_of_mem_of_not_mem ht hs)
        rw [hst.inter_eq, inter_eq_left.2 hst.subset_compl_right, h1 t ht]
        simp
    · have h3 : (⋃ t ∈ insert s S, D t)ᶜ ⊆ (D s)ᶜ :=
        compl_subset_compl.2 (subset_biUnion_of_mem (u := D) (Finset.mem_insert_self s S))
      have h4 : (⋃ t ∈ insert s S, D t)ᶜ ⊆ (⋃ t ∈ S, D t)ᶜ :=
        compl_subset_compl.2 (biUnion_subset_biUnion_left fun t ht ↦ Finset.mem_insert_of_mem ht)
      rw [Measure.restrict_add, Measure.restrict_restrict' (hDm s).compl,
        Measure.restrict_restrict' (hDm s), inter_eq_left.2 h3,
        (disjoint_compl_left.mono_left h3).inter_eq,
        Measure.restrict_empty, add_zero, ← Measure.restrict_restrict_of_subset h4, h2,
        Measure.restrict_restrict_of_subset h4]

/-! ### The restart -/

variable {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ} (hξ : M.IsReward T ξ) {P : Measure Ω} (hP : P ∈ M.laws)

include h𝓕 hξ hP

/-- `Y` at a discrete stopping time is integrable. -/
theorem integrable_realValue_comp {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite) :
    Integrable (fun ω ↦ M.realValue T ξ (η ω) ω) P := by
  classical
  have h : (fun ω ↦ M.realValue T ξ (η ω) ω) =
      fun ω ↦ ∑ s ∈ hfin.toFinset, {ω | η ω = s}.indicator (M.realValue T ξ s) ω := by
    ext ω
    rw [Finset.sum_eq_single (η ω)]
    · simp
    · exact fun s _ hs ↦ indicator_of_notMem (s := {ω | η ω = s}) (fun h ↦ hs (Eq.symm h)) _
    · simp
  rw [h]
  exact integrable_finsetSum _ fun s _ ↦
    (M.integrable_realValue h𝓕 hξ hP s).indicator (measurableSet_eq_const hη s)

/-- **Restart.** Follow `P` and stop at `τ` off `B`; on `B` start again at `η` with a
law and a stopping time that are optimal up to `ε`. -/
theorem exists_restart {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite) {B : Set Ω}
    (hB : MeasurableSet[hη.measurableSpace] B)
    (hBτ : ∀ r, MeasurableSet[𝓕 r] (Bᶜ ∩ {ω | τ ω < r})) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' ∈ M.laws, (∀ A, MeasurableSet[hη.measurableSpace] A → P' A = P A) ∧
      P'.restrict Bᶜ = P.restrict Bᶜ ∧
      ∃ ρ ∈ stoppingTimes 𝓕₊ 0 T, (∀ ω ∉ B, ρ ω = τ ω) ∧ (∀ ω ∈ B, min (η ω) T ≤ ρ ω) ∧
        ∀ E, MeasurableSet[hη.measurableSpace] E → E ⊆ B →
          ∫ ω in E, M.realValue T ξ (η ω) ω ∂P ≤ ∫ ω in E, ξ (ρ ω) ω ∂P' + ε := by
  classical
  set S : Finset ℝ≥0 := hfin.toFinset with hS
  have hηS (ω : Ω) : η ω ∈ S := hfin.mem_toFinset.2 (mem_range_self ω)
  -- an optimal law and an optimal stopping time for each value of `η`
  have hδ : 0 < ε / (S.card + 1) := by positivity
  choose Q hQ hQP σ hσ hle using fun s ↦ M.exists_setIntegral_realValue_le h𝓕 hξ hP s hδ
  let D : ℝ≥0 → Set Ω := fun s ↦ B ∩ {ω | η ω = s}
  have hD (s : ℝ≥0) : MeasurableSet[𝓕 s] (D s) := measurableSet_inter_eq hη hB s
  have hDm (s : ℝ≥0) : MeasurableSet (D s) := 𝓕.le s _ (hD s)
  have hBm : MeasurableSet B := hη.measurableSpace_le _ hB
  have hdisj : Pairwise (Function.onFun Disjoint D) := fun s t hst ↦
    disjoint_left.2 fun ω h h' ↦ hst (h.2.symm.trans h'.2)
  have hU : ⋃ s ∈ S, D s = B := by
    ext ω
    simp only [D, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨η ω, hηS ω, h, rfl⟩⟩
  obtain ⟨P', hP', h1, h2⟩ := M.exists_restrict_eq h𝓕 hP hD hdisj hQ
    (fun s A hA _ ↦ hQP s A hA) S
  rw [hU] at h2
  have := M.isProbabilityMeasure hP
  have := M.isProbabilityMeasure hP'
  -- the new time
  let ρ : Ω → ℝ≥0 := fun ω ↦ if ω ∈ B then σ (η ω) ω else τ ω
  have hρB {ω : Ω} (hω : ω ∈ B) : ρ ω = σ (η ω) ω := ite_eq_left hω
  have hρB' {ω : Ω} (hω : ω ∉ B) : ρ ω = τ ω := ite_eq_right hω
  have hρT (ω : Ω) : ρ ω ≤ T := by
    by_cases hω : ω ∈ B
    · exact hρB hω ▸ ((hσ _).2 ω).2
    · exact hρB' hω ▸ (hτ.2 ω).2
  have hρ : ρ ∈ stoppingTimes 𝓕₊ 0 T := by
    refine ⟨isStoppingTime_rightCont_iff.2 fun r ↦ ?_, fun ω ↦ ⟨zero_le, hρT ω⟩⟩
    simp only [WithTop.coe_lt_coe]
    by_cases hr : T < r
    · convert @MeasurableSet.univ _ (𝓕 r) using 1
      exact eq_univ_of_forall fun ω ↦ (hρT ω).trans_lt hr
    have h3 : {ω | ρ ω < r} = (Bᶜ ∩ {ω | τ ω < r}) ∪ ⋃ s ∈ S, D s ∩ {ω | σ s ω < r} := by
      ext ω
      simp only [D, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, mem_compl_iff]
      by_cases hω : ω ∈ B
      · simp only [hω, hρB hω, not_true_eq_false, false_and, false_or, true_and]
        exact ⟨fun h ↦ ⟨η ω, hηS ω, rfl, h⟩, fun ⟨s, _, hs, h⟩ ↦ hs ▸ h⟩
      · simp [hω, hρB' hω]
    rw [h3]
    refine (hBτ r).union (Finset.measurableSet_biUnion _ fun s _ ↦ ?_)
    rcases le_or_gt s r with hsr | hsr
    · refine (𝓕.mono hsr _ (hD s)).inter ?_
      simpa only [WithTop.coe_lt_coe] using isStoppingTime_rightCont_iff.1 (hσ s).1 r
    · convert @MeasurableSet.empty _ (𝓕 r) using 1
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      exact absurd ((le_min hsr.le (not_lt.1 hr)).trans ((hσ s).2 ω).1) (not_le.2 hω.2)
  refine ⟨P', hP', fun A hA ↦ ?_, h2, ρ, hρ, fun ω hω ↦ hρB' hω,
    fun ω hω ↦ hρB hω ▸ ((hσ _).2 ω).1, fun E hE hEB ↦ ?_⟩
  · -- the new law agrees with `P` before `η`
    have hAm : MeasurableSet A := hη.measurableSpace_le _ hA
    have h3 (R : Measure Ω) : R (A ∩ B) = ∑ s ∈ S, R (A ∩ D s) := by
      rw [← measure_biUnion_finset (fun s _ t _ hst ↦ (hdisj hst).mono inter_subset_right
        inter_subset_right) fun s _ ↦ hAm.inter (hDm s), ← inter_iUnion₂, hU]
    rw [← measure_inter_add_sdiff A hBm, ← measure_inter_add_sdiff (μ := P) A hBm, h3, h3]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← Measure.restrict_apply hAm, h1 s hs, Measure.restrict_apply hAm]
      refine hQP s _ ?_
      rw [← inter_assoc]
      exact measurableSet_inter_eq hη (hA.inter hB) s
    · rw [sdiff_eq, ← Measure.restrict_apply hAm, h2, Measure.restrict_apply hAm]
  · -- the reward after the restart
    have hEm : MeasurableSet E := hη.measurableSpace_le _ hE
    have hEs (s : ℝ≥0) : MeasurableSet (E ∩ {ω | η ω = s}) :=
      hEm.inter (measurableSet_eq_const hη s)
    have key (s : ℝ≥0) (hs : s ∈ S) :
        ∫ ω in E ∩ {ω | η ω = s}, M.realValue T ξ (η ω) ω ∂P ≤
          ∫ ω in E ∩ {ω | η ω = s}, ξ (ρ ω) ω ∂P' + ε / (S.card + 1) := by
      have h4 : (Q s).restrict (E ∩ {ω | η ω = s}) = P'.restrict (E ∩ {ω | η ω = s}) := by
        have hsub : E ∩ {ω | η ω = s} ⊆ D s := inter_subset_inter_left _ hEB
        rw [← Measure.restrict_restrict_of_subset hsub, ← h1 s hs,
          Measure.restrict_restrict_of_subset hsub]
      rw [setIntegral_congr_fun (f := fun ω ↦ M.realValue T ξ (η ω) ω) (g := M.realValue T ξ s)
          (hEs s) fun ω hω ↦ by simp only [show η ω = s from hω.2],
        setIntegral_congr_fun (f := fun ω ↦ ξ (ρ ω) ω) (g := fun ω ↦ ξ (σ s ω) ω)
          (hEs s) fun ω hω ↦ by simp only [hρB (hEB hω.1), show η ω = s from hω.2], ← h4]
      exact hle s _ (measurableSet_inter_eq hη hE s)
    rw [setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hη) hfin hEm
        (M.integrable_realValue_comp h𝓕 hξ hP hη hfin).integrableOn,
      setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hη) hfin hEm
        (hξ.integrable P' hP' ρ hρ).integrableOn]
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    gcongr
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

/-! ### Neither stopping nor restarting beats the conditional value -/

/-- What `exists_restart` gives for the event `B` and its complement together. -/
theorem exists_stop_or_restart_le {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite) {B : Set Ω}
    (hB : MeasurableSet[hη.measurableSpace] B)
    (hBτ : ∀ r, MeasurableSet[𝓕 r] (Bᶜ ∩ {ω | τ ω < r})) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' ∈ M.laws, (∀ A, MeasurableSet[hη.measurableSpace] A → P' A = P A) ∧
      ∃ ρ ∈ stoppingTimes 𝓕₊ 0 T, (∀ ω ∉ B, ρ ω = τ ω) ∧ (∀ ω ∈ B, min (η ω) T ≤ ρ ω) ∧
        ∀ E, MeasurableSet[hη.measurableSpace] E →
          ∫ ω in E \ B, ξ (τ ω) ω ∂P + ∫ ω in E ∩ B, M.realValue T ξ (η ω) ω ∂P ≤
            ∫ ω in E, ξ (ρ ω) ω ∂P' + ε := by
  obtain ⟨P', hP', hagree, hBc, ρ, hρ, hρτ, hρη, hle⟩ :=
    M.exists_restart h𝓕 hξ hP hτ hη hfin hB hBτ hε
  refine ⟨P', hP', hagree, ρ, hρ, hρτ, hρη, fun E hE ↦ ?_⟩
  have hBm : MeasurableSet B := hη.measurableSpace_le _ hB
  have hEm : MeasurableSet E := hη.measurableSpace_le _ hE
  have hsub : E \ B ⊆ Bᶜ := fun ω hω ↦ hω.2
  have h1 : ∫ ω in E \ B, ξ (τ ω) ω ∂P = ∫ ω in E \ B, ξ (ρ ω) ω ∂P' := by
    rw [setIntegral_congr_fun (f := fun ω ↦ ξ (τ ω) ω) (g := fun ω ↦ ξ (ρ ω) ω) (hEm.diff hBm)
        fun ω hω ↦ by simp only [hρτ ω hω.2],
      ← Measure.restrict_restrict_of_subset hsub, ← hBc, Measure.restrict_restrict_of_subset hsub]
  rw [h1, ← integral_inter_add_sdiff (s := E) hBm (hξ.integrable P' hP' ρ hρ).integrableOn]
  linarith [hle (E ∩ B) (hE.inter hB) inter_subset_right]

/-- Stop now or restart: neither beats `Y_s`. -/
theorem setIntegral_stop_or_restart_le {s : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes 𝓕₊ (min s T) T) {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite)
    (hsη : ∀ ω, s ≤ η ω) {B : Set Ω} (hB : MeasurableSet[hη.measurableSpace] B)
    (hBτ : ∀ r, MeasurableSet[𝓕 r] (Bᶜ ∩ {ω | τ ω < r})) {E : Set Ω}
    (hE : MeasurableSet[𝓕 s] E) :
    ∫ ω in E \ B, ξ (τ ω) ω ∂P + ∫ ω in E ∩ B, M.realValue T ξ (η ω) ω ∂P ≤
      ∫ ω in E, M.realValue T ξ s ω ∂P := by
  have hs : 𝓕 s ≤ hη.measurableSpace :=
    hη.le_measurableSpace_of_const_le fun ω ↦ WithTop.coe_le_coe.2 (hsη ω)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨P', hP', hagree, ρ, hρ, hρτ, hρη, hle⟩ := M.exists_stop_or_restart_le h𝓕 hξ hP
    (stoppingTimes_mono zero_le hτ) hη hfin hB hBτ hε
  refine (hle E (hs _ hE)).trans (add_le_add_left ?_ ε)
  refine M.setIntegral_le_setIntegral_realValue h𝓕 hξ hP hP' (fun A hA ↦ hagree A (hs _ hA))
    ⟨hρ.1, fun ω ↦ ⟨?_, (hρ.2 ω).2⟩⟩ hE
  by_cases hω : ω ∈ B
  · exact (min_le_min_right T (hsη ω)).trans (hρη ω hω)
  · exact hρτ ω hω ▸ (hτ.2 ω).1

/-- Stop now or restart: neither beats the value of the problem. -/
theorem integral_stop_or_restart_le_value {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T)
    {η : Ω → ℝ≥0} (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite)
    {B : Set Ω} (hB : MeasurableSet[hη.measurableSpace] B)
    (hBτ : ∀ r, MeasurableSet[𝓕 r] (Bᶜ ∩ {ω | τ ω < r})) :
    ∫ ω in Bᶜ, ξ (τ ω) ω ∂P + ∫ ω in B, M.realValue T ξ (η ω) ω ∂P ≤ M.value T ξ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨P', hP', -, ρ, hρ, -, -, hle⟩ :=
    M.exists_stop_or_restart_le h𝓕 hξ hP hτ hη hfin hB hBτ hε
  have h := hle univ MeasurableSet.univ
  rw [← compl_eq_univ_sdiff, univ_inter, setIntegral_univ] at h
  exact h.trans (add_le_add_left (hξ.integral_le_value hP' hρ) ε)

/-! ### `Y` is a supermartingale -/

/-- From time `s` on, waiting for a discrete stopping time `η` does not beat `Y_s`. -/
theorem setIntegral_realValue_comp_le_of_const_le {s : ℝ≥0} {η : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite)
    (hsη : ∀ ω, s ≤ η ω) {E : Set Ω} (hE : MeasurableSet[𝓕 s] E) :
    ∫ ω in E, M.realValue T ξ (η ω) ω ∂P ≤ ∫ ω in E, M.realValue T ξ s ω ∂P := by
  have h := M.setIntegral_stop_or_restart_le h𝓕 hξ hP (const_mem_stoppingTimes 𝓕₊
    (min_le_right s T) le_rfl) hη hfin hsη (B := univ) MeasurableSet.univ (fun r ↦ by simp) hE
  simpa using h

/-- **`Y` is a supermartingale.** -/
theorem setIntegral_realValue_le {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω}
    (hE : MeasurableSet[𝓕 s] E) :
    ∫ ω in E, M.realValue T ξ t ω ∂P ≤ ∫ ω in E, M.realValue T ξ s ω ∂P :=
  M.setIntegral_realValue_comp_le_of_const_le h𝓕 hξ hP (η := fun _ ↦ t)
    (isStoppingTime_const _ _) (finite_range_const) (fun _ ↦ hst) hE

/-- `Y` is a supermartingale along discrete stopping times. -/
theorem setIntegral_realValue_comp_le {η η' : Ω → ℝ≥0}
    (hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0)) (hfin : (range η).Finite)
    (hη' : IsStoppingTime 𝓕 fun ω ↦ (η' ω : WithTop ℝ≥0)) (hfin' : (range η').Finite)
    (hle : η ≤ η') {E : Set Ω} (hE : MeasurableSet[hη.measurableSpace] E) :
    ∫ ω in E, M.realValue T ξ (η' ω) ω ∂P ≤ ∫ ω in E, M.realValue T ξ (η ω) ω ∂P := by
  have hEm : MeasurableSet E := hη.measurableSpace_le _ hE
  rw [setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hη) hfin hEm
      (M.integrable_realValue_comp h𝓕 hξ hP hη' hfin').integrableOn,
    setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hη) hfin hEm
      (M.integrable_realValue_comp h𝓕 hξ hP hη hfin).integrableOn]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hEs := hEm.inter (measurableSet_eq_const hη s)
  rw [setIntegral_congr_fun (f := fun ω ↦ M.realValue T ξ (η' ω) ω)
      (g := fun ω ↦ M.realValue T ξ (max (η' ω) s) ω) hEs fun ω hω ↦ by
        simp only [max_eq_left ((show η ω = s from hω.2) ▸ hle ω : s ≤ η' ω)],
    setIntegral_congr_fun (f := fun ω ↦ M.realValue T ξ (η ω) ω) (g := M.realValue T ξ s) hEs
      fun ω hω ↦ by simp only [show η ω = s from hω.2]]
  refine M.setIntegral_realValue_comp_le_of_const_le h𝓕 hξ hP (η := fun ω ↦ max (η' ω) s) ?_ ?_
    (fun _ ↦ le_max_right _ _) (measurableSet_inter_eq hη hE s)
  · simpa only [WithTop.coe_max] using hη'.max_const s
  · exact (hfin'.image (max · s)).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩)

/-! ### Two stopping times of the right-continuous filtration -/

/-- Let `σ` and `τ` be stopping times of `𝓕₊`, and `A` an event that is known at `τ`. From the grid
point after `σ` on, stopping at `τ` on `A` and restarting at the grid point after `τ` off `A` does
not beat `Y`, on the event that `τ` lies after the grid point after `σ`. -/
theorem setIntegral_dyadicAfter_le {σ τ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕₊ 0 T)
    (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {A E : Set Ω} (hA : MeasurableSet[hτ.1.measurableSpace] A)
    (hE : MeasurableSet[hσ.1.measurableSpace] E) (n k : ℕ) :
    ∫ ω in E ∩ {ω | dyadicAfter n (σ ω) ≤ τ ω} ∩ A, ξ (τ ω) ω ∂P +
      ∫ ω in (E ∩ {ω | dyadicAfter n (σ ω) ≤ τ ω}) \ A,
        M.realValue T ξ (dyadicAfter k (τ ω)) ω ∂P ≤
    ∫ ω in E ∩ {ω | dyadicAfter n (σ ω) ≤ τ ω}, M.realValue T ξ (dyadicAfter n (σ ω)) ω ∂P := by
  have hη := isStoppingTime_dyadicAfter hσ n
  have hfin := finite_range_dyadicAfter (fun ω ↦ (hσ.2 ω).2) n
  have hηm (s : ℝ≥0) := measurableSet_eq_const hη s
  have hηk := isStoppingTime_dyadicAfter hτ k
  have hfink := finite_range_dyadicAfter (fun ω ↦ (hτ.2 ω).2) k
  have hAm : MeasurableSet A := hτ.1.measurableSpace_le _ hA
  -- the event on which the grid point `s` after `σ` lies before `τ`
  have hτs (s : ℝ≥0) : MeasurableSet[𝓕 s] {ω | s ≤ τ ω} := by
    have h := (isStoppingTime_rightCont_iff.1 hτ.1 s).compl
    simpa only [WithTop.coe_lt_coe, compl_ofPred, not_lt] using h
  set F : Set Ω := E ∩ {ω | dyadicAfter n (σ ω) ≤ τ ω} with hF
  have hFs (s : ℝ≥0) : F ∩ {ω | dyadicAfter n (σ ω) = s} =
      E ∩ {ω | dyadicAfter n (σ ω) = s} ∩ {ω | s ≤ τ ω} := by
    ext ω
    simp only [hF, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h3 ▸ h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h3 ▸ h2⟩, h3⟩⟩
  have hFsm (s : ℝ≥0) : MeasurableSet[𝓕 s] (F ∩ {ω | dyadicAfter n (σ ω) = s}) := by
    rw [hFs]
    exact (measurableSet_inter_eq hη (measurableSet_dyadicAfter hσ hE n) s).inter (hτs s)
  have hFm : MeasurableSet F := by
    have : F = ⋃ s ∈ hfin.toFinset, F ∩ {ω | dyadicAfter n (σ ω) = s} := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, Finite.mem_toFinset]
      exact ⟨fun h ↦ ⟨_, mem_range_self ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun s _ ↦ 𝓕.le s _ (hFsm s)
  rw [setIntegral_eq_sum_of_finite_range hηm hfin (hFm.inter hAm)
      (hξ.integrable P hP τ hτ).integrableOn,
    setIntegral_eq_sum_of_finite_range hηm hfin (hFm.diff hAm)
      (M.integrable_realValue_comp h𝓕 hξ hP hηk hfink).integrableOn,
    setIntegral_eq_sum_of_finite_range hηm hfin hFm
      (M.integrable_realValue_comp h𝓕 hξ hP hη hfin).integrableOn, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hG := 𝓕.le s _ (hFsm s)
  rw [setIntegral_congr_fun (f := fun ω ↦ M.realValue T ξ (dyadicAfter n (σ ω)) ω)
    (g := M.realValue T ξ s) hG fun ω hω ↦ by simp only [show dyadicAfter n (σ ω) = s from hω.2]]
  rcases lt_or_ge T s with hs | hs
  · -- a grid point after `T` does not lie before `τ`
    have h0 : F ∩ {ω | dyadicAfter n (σ ω) = s} = ∅ := by
      rw [hFs]
      exact eq_empty_of_forall_notMem fun ω hω ↦ absurd (hω.2.trans (hτ.2 ω).2) (not_le.2 hs)
    have h1 : F ∩ A ∩ {ω | dyadicAfter n (σ ω) = s} = ∅ :=
      subset_empty_iff.1 (h0 ▸ inter_subset_inter_left _ inter_subset_left)
    have h2 : F \ A ∩ {ω | dyadicAfter n (σ ω) = s} = ∅ :=
      subset_empty_iff.1 (h0 ▸ inter_subset_inter_left _ sdiff_subset)
    simp [h0, h1, h2]
  · -- move `τ` behind `s`; this changes nothing on the event
    have hsτ (ω : Ω) (hω : ω ∈ F ∩ {ω | dyadicAfter n (σ ω) = s}) : s ≤ τ ω :=
      (hFs s ▸ hω : ω ∈ E ∩ _ ∩ {ω | s ≤ τ ω}).2
    have hτ' : (fun ω ↦ max (τ ω) s) ∈ stoppingTimes 𝓕₊ s T :=
      ⟨hτ.1.max_const s, fun ω ↦ ⟨le_max_right _ _, max_le (hτ.2 ω).2 hs⟩⟩
    have hτ'0 := stoppingTimes_mono (zero_le (a := s)) hτ'
    have hB : MeasurableSet[hτ'0.1.measurableSpace] (Aᶜ ∩ {ω | s ≤ τ ω}) := by
      refine hτ.1.measurableSpace_mono hτ'0.1
        (fun ω ↦ WithTop.coe_le_coe.2 (le_max_left _ _)) _ (hA.compl.inter ?_)
      simpa only [WithTop.coe_le_coe] using hτ.1.measurableSet_ge' s
    have h := M.setIntegral_stop_or_restart_le h𝓕 hξ hP
      ((min_eq_left hs).symm ▸ hτ' : (fun ω ↦ max (τ ω) s) ∈ stoppingTimes 𝓕₊ (min s T) T)
      (isStoppingTime_dyadicAfter hτ'0 k) (finite_range_dyadicAfter (fun ω ↦ (hτ'0.2 ω).2) k)
      (fun ω ↦ (le_max_right _ _).trans (lt_dyadicAfter k _).le)
      (measurableSet_dyadicAfter hτ'0 hB k)
      (fun r ↦ by
        simpa only [WithTop.coe_lt_coe] using
          measurableSet_inter_lt_of_rightCont hτ'0.1 hB.compl r) (hFsm s)
    have h1 : (F ∩ {ω | dyadicAfter n (σ ω) = s}) \ (Aᶜ ∩ {ω | s ≤ τ ω}) =
        F ∩ A ∩ {ω | dyadicAfter n (σ ω) = s} := by
      ext ω
      have := hsτ ω
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_compl_iff] at this ⊢
      tauto
    have h2 : F ∩ {ω | dyadicAfter n (σ ω) = s} ∩ (Aᶜ ∩ {ω | s ≤ τ ω}) =
        F \ A ∩ {ω | dyadicAfter n (σ ω) = s} := by
      ext ω
      have := hsτ ω
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_compl_iff] at this ⊢
      tauto
    rw [h1, h2] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    · exact setIntegral_congr_fun ((hFm.inter hAm).inter (hηm s)) fun ω hω ↦ by
        simp only [max_eq_left (hsτ ω ⟨hω.1.1, hω.2⟩)]
    · exact setIntegral_congr_fun ((hFm.diff hAm).inter (hηm s)) fun ω hω ↦ by
        simp only [max_eq_left (hsτ ω ⟨hω.1.1, hω.2⟩)]

/-- Stopping at `τ` on `A` and restarting at the grid point after `τ` off `A` does not beat the
value of the problem. -/
theorem integral_dyadicAfter_le_value {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {A : Set Ω}
    (hA : MeasurableSet[hτ.1.measurableSpace] A) (k : ℕ) :
    ∫ ω in A, ξ (τ ω) ω ∂P + ∫ ω in Aᶜ, M.realValue T ξ (dyadicAfter k (τ ω)) ω ∂P ≤
      M.value T ξ := by
  have h := M.integral_stop_or_restart_le_value h𝓕 hξ hP hτ (isStoppingTime_dyadicAfter hτ k)
    (finite_range_dyadicAfter (fun ω ↦ (hτ.2 ω).2) k) (B := Aᶜ)
    (measurableSet_dyadicAfter hτ hA.compl k) fun r ↦ by
      rw [compl_compl]
      simpa only [WithTop.coe_lt_coe] using measurableSet_inter_lt_of_rightCont hτ.1 hA r
  rwa [compl_compl] at h

end ConditionalLaws

end MathFinLib
