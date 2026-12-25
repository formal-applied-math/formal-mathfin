/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Jumps.CompoundSum
public import MathFinLib.Probability.Jumps.JumpMeasure
public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
public import MathFinLib.Probability.Jumps.PoissonMarks

/-!
# The jump measure of a marked Poisson process

A counting process `N` and marks `U 0, U 1, …` define a random measure on `ℝ × E`: a point mass at
`(S_{i+1}, U i)` for each event, where `S_{i+1}` is the time of the event number `i + 1`. On
`(s, t] × E` it consists of the points with the numbers `N_s ≤ i < N_t`, so that an integral against
it is a finite sum over the events of the period, and the compound sum `∑_{i < N_t} g (U i)` is an
integral over `(0, t] × E`.

If `N` only jumps by one, this is the measure of the jumps of a path. If `N` is a Poisson process of
rate `Λ`, if a filtration knows the events so far with their marks, and if the count of each period
with the marks after the first `N_s` is new, with independent marks of law `ν`, then the random
measure has the intensity `Λ dt ⊗ ν`.

## Main definitions

* `markedPointMeasure`: the random measure of a counting process with marks.

## Main results

* `integrableOn_markedPointMeasure`, `setIntegral_markedPointMeasure`,
  `markIntegral_markedPointMeasure`: integrals are finite sums over the events.
* `compoundSum_eq_markIntegral`: a compound sum is an integral.
* `isJumpMeasure_markedPointMeasure`: it is a measure of jumps if the count jumps by one.
* `hasJumpIntensity_markedPointMeasure`: the intensity `Λ dt ⊗ ν`.
* `IsPoissonProcess.hasJumpIntensity_markedPointMeasure`: a Poisson process with independent marks,
  for the filtration which the events and the marks generate.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

marked point process, compound Poisson process, jump measure, intensity, MSC 60G55, MSC 60G57
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℕ} {U : ℕ → Ω → E} {Λ : ℝ≥0} {ν : Measure E}

/-- The random measure of a counting process `N` with marks `U`: a point mass at `(S_{i+1}, U i)`
for each `i`, where `S_{i+1}` is the first time at which the count reaches `i + 1`. An event which
never happens has its point at the time `0`, outside of all periods `(s, t]`. -/
noncomputable def markedPointMeasure (N : ℝ≥0 → Ω → ℕ) (U : ℕ → Ω → E) (ω : Ω) :
    Measure (ℝ × E) :=
  Measure.sum fun i : ℕ ↦ Measure.dirac ((countArrivalTime N (i + 1) ω).toReal, U i ω)

section Paths

variable {ω : Ω}

/-- In the period `(s, t]` the measure has the points with the numbers `N_s ≤ i < N_t`. -/
theorem restrict_markedPointMeasure (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (s t : ℝ≥0) :
    (markedPointMeasure N U ω).restrict (Ioc (s : ℝ) t ×ˢ univ) =
      ∑ i ∈ Finset.Ico (N s ω) (N t ω),
        Measure.dirac ((countArrivalTime N (i + 1) ω).toReal, U i ω) := by
  have hm : MeasurableSet (Ioc (s : ℝ) t ×ˢ (univ : Set E)) := measurableSet_Ioc.prod .univ
  have hi (i : ℕ) : ((countArrivalTime N (i + 1) ω).toReal, U i ω) ∈ Ioc (s : ℝ) t ×ˢ univ ↔
      i ∈ Finset.Ico (N s ω) (N t ω) := by
    simp only [mem_prod, mem_univ, and_true]
    rw [toReal_arrivalTime_mem_Ioc_iff hmono hrc _ s.coe_nonneg t.coe_nonneg, Real.toNNReal_coe,
      Real.toNNReal_coe, Finset.mem_Ico, Nat.lt_succ_iff, Nat.succ_le_iff]
  ext B hB
  rw [markedPointMeasure, Measure.restrict_sum _ hm, Measure.sum_apply _ hB,
    sum_apply, tsum_eq_sum (s := Finset.Ico (N s ω) (N t ω))]
  · refine Finset.sum_congr rfl fun i h ↦ ?_
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact (ae_dirac_iff hm).2 ((hi i).2 h)
  · intro i h
    rw [Measure.restrict_apply hB, measure_mono_null inter_subset_right]
    rw [Measure.dirac_apply' _ hm, indicator_of_notMem (mt (hi i).1 h)]

/-- The number of points in `(s, t] × B`. -/
theorem markedPointMeasure_box (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (s t : ℝ≥0) {B : Set E}
    (hB : MeasurableSet B) :
    markedPointMeasure N U ω (Ioc (s : ℝ) t ×ˢ B) =
      ∑ i ∈ Finset.Ico (N s ω) (N t ω), B.indicator 1 (U i ω) := by
  have h1 : Ioc (s : ℝ) t ×ˢ B = (univ ×ˢ B) ∩ (Ioc (s : ℝ) t ×ˢ univ) := by
    ext
    simp [and_comm]
  rw [h1, ← Measure.restrict_apply (MeasurableSet.univ.prod hB), restrict_markedPointMeasure hmono
    hrc, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ.prod hB)]
  by_cases h : U i ω ∈ B <;> simp [h]

/-- Every measurable function is integrable over a period, because there are finitely many
points. -/
theorem integrableOn_markedPointMeasure (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (s t : ℝ≥0) {g : ℝ × E → ℝ}
    (hg : Measurable g) :
    IntegrableOn g (Ioc (s : ℝ) t ×ˢ univ) (markedPointMeasure N U ω) := by
  rw [IntegrableOn, restrict_markedPointMeasure hmono hrc, integrable_finsetSum_measure]
  exact fun i _ ↦ integrable_dirac' hg.stronglyMeasurable (by simp)

/-- An integral over a period is the sum over the events of the period. -/
theorem setIntegral_markedPointMeasure (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (s t : ℝ≥0) {g : ℝ × E → ℝ}
    (hg : Measurable g) :
    ∫ z in Ioc (s : ℝ) t ×ˢ univ, g z ∂markedPointMeasure N U ω =
      ∑ i ∈ Finset.Ico (N s ω) (N t ω), g ((countArrivalTime N (i + 1) ω).toReal, U i ω) := by
  rw [restrict_markedPointMeasure hmono hrc, integral_finsetSum_measure fun i _ ↦
    integrable_dirac' hg.stronglyMeasurable (by simp)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac' _ _ hg.stronglyMeasurable

/-- The integral of a field over `(0, t]` is the sum of its values at the first `N_t` events. -/
theorem markIntegral_markedPointMeasure (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (h0 : N 0 ω = 0)
    {G : (ℝ≥0 × Ω) × E → ℝ} (hG : Measurable fun z : ℝ × E ↦ G (markPoint ω z)) (t : ℝ≥0) :
    markIntegral (markedPointMeasure N U) G t ω =
      ∑ i ∈ Finset.range (N t ω), G (((countArrivalTime N (i + 1) ω).toNNReal, ω), U i ω) := by
  have h1 := setIntegral_markedPointMeasure (U := U) hmono hrc 0 t hG
  rw [NNReal.coe_zero, h0, ← Finset.range_eq_Ico] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [markPoint, ENNReal.toReal, Real.toNNReal_coe]

/-- **The compound sum is an integral**: `∑_{i < N_t} g (U i) = ∫_{(0, t]} ∫ g dm`. -/
theorem compoundSum_eq_markIntegral (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (h0 : N 0 ω = 0) {g : E → ℝ}
    (hg : Measurable g) (t : ℝ≥0) :
    compoundSum (N t) (fun i ω ↦ g (U i ω)) ω =
      markIntegral (markedPointMeasure N U) (fun p ↦ g p.2) t ω :=
  (markIntegral_markedPointMeasure hmono hrc h0 (G := fun p ↦ g p.2)
    (hg.comp measurable_snd) t).symm

/-- **The random measure of a counting process with jumps of size one is a measure of jumps**: at
each time there is at most one point. -/
theorem isJumpMeasure_markedPointMeasure (hmono : Monotone (N · ω))
    (hrc : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t)
    (hone : ∀ t, N t ω ≤ leftLim (N · ω) t + 1) : IsJumpMeasure (markedPointMeasure N U ω) := by
  let S (i : ℕ) : ℝ≥0 := (countArrivalTime N (i + 1) ω).toNNReal
  have hS (i : ℕ) : ((S i : ℝ≥0) : ℝ) = (countArrivalTime N (i + 1) ω).toReal := rfl
  let I : Set ℕ := {i | 0 < S i}
  have hNS {i : ℕ} (hi : i ∈ I) : N (S i) ω = i + 1 := by
    have h1 (a b : ℝ≥0) := toReal_arrivalTime_mem_Ioc_iff hmono hrc (i + 1) (a := a) (b := b)
      a.coe_nonneg b.coe_nonneg
    simp only [Real.toNNReal_coe, ← hS] at h1
    have h2 : i + 1 ≤ N (S i) ω :=
      ((h1 0 (S i)).1 ⟨by exact_mod_cast hi, le_rfl⟩).2
    refine le_antisymm ((hone _).trans (Nat.succ_le_succ ?_)) h2
    have : (𝓝[<] S i).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hi⟩
    refine le_of_tendsto (hmono.tendsto_leftLim (S i)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < S i)
    exact Nat.lt_succ_iff.1 ((h1 r (S i)).1 ⟨by exact_mod_cast hr, le_rfl⟩).1
  have hinj : InjOn S I := fun i hi j hj h ↦ by
    have h1 := hNS hi
    rw [h, hNS hj] at h1
    exact (Nat.succ_injective h1).symm
  refine ⟨S '' I, fun s ↦ U (N s ω - 1) ω, (to_countable I).image S, ?_⟩
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set E)) := measurableSet_Ioi.prod .univ
  ext B hB
  rw [markedPointMeasure, Measure.restrict_sum _ hm, Measure.sum_apply _ hB, Measure.sum_apply _ hB,
    tsum_image (fun s : ℝ≥0 ↦ Measure.dirac ((s : ℝ), U (N s ω - 1) ω) B) hinj,
    tsum_subtype I fun i ↦ Measure.dirac (((S i : ℝ≥0) : ℝ), U (N (S i) ω - 1) ω) B]
  refine tsum_congr fun i ↦ ?_
  rw [restrict_dirac' hm]
  by_cases hi : i ∈ I
  · have h1 : (0 : ℝ) < (countArrivalTime N (i + 1) ω).toReal := by
      rw [← hS]
      exact_mod_cast hi
    rw [indicator_of_mem hi, hNS hi, Nat.add_sub_cancel, hS, ite_eq_left ⟨h1, trivial⟩]
  · have h1 : ¬ (0 : ℝ) < (countArrivalTime N (i + 1) ω).toReal := by
      rw [← hS]
      exact_mod_cast hi
    rw [indicator_of_notMem hi, ite_eq_right fun h ↦ h1 h.1]
    rfl

end Paths

/-- **The intensity of a marked Poisson process.** Let the filtration know at `t` the count `N_t`
and the first `N_t` marks. For `s < t` let the count `N_t - N_s` of the period with the marks after
the first `N_s` be independent of the past at `s`, and let it have the law of a Poisson count with
mean `Λ (t - s)` and independent marks of law `ν`. Then the random measure of the marked process has
the intensity `Λ dt ⊗ ν`. -/
theorem hasJumpIntensity_markedPointMeasure [IsProbabilityMeasure ν]
    (hmono : ∀ ω, Monotone (N · ω)) (hrc : ∀ ω t, ContinuousWithinAt (N · ω) (Ici t) t)
    (hNm : ∀ t, Measurable[𝓕 t] (N t))
    (hUm : ∀ t i, ∀ ⦃B : Set E⦄, MeasurableSet B →
      MeasurableSet[𝓕 t] ({ω | i < N t ω} ∩ U i ⁻¹' B))
    (hind : ∀ s t, s < t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N t ω - N s ω, fun i ↦ U (N s ω + i) ω)) inferInstance) (𝓕 s) P)
    (hlaw : ∀ s t, s < t → HasLaw (fun ω ↦ (N t ω - N s ω, fun i ↦ U (N s ω + i) ω))
      ((poissonMeasure (Λ * (t - s))).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P) :
    HasJumpIntensity 𝓕 P (markedPointMeasure N U) (Λ • ν) := by
  -- the count of a period is a function of the count and the marks after `s`
  have hF ⦃B : Set E⦄ (hB : MeasurableSet B) : Measurable fun p : ℕ × (ℕ → E) ↦
      ∑ i ∈ Finset.range p.1, B.indicator (1 : E → ℝ≥0∞) (p.2 i) :=
    measurable_sum_range_marks (measurable_one.indicator hB)
  have hc (s t : ℝ≥0) ⦃B : Set E⦄ (hB : MeasurableSet B) (ω : Ω) :
      markedPointMeasure N U ω (Ioc (s : ℝ) t ×ˢ B)
        = ∑ i ∈ Finset.range (N t ω - N s ω), B.indicator 1 (U (N s ω + i) ω) := by
    rw [markedPointMeasure_box (hmono _) (hrc _) s t hB, Finset.sum_Ico_eq_sum_range]
  refine .of_indep (fun s t hst B hB _ ↦ ?_) (fun s t hst B hB _ ↦ ?_) fun s t hst B hB _ ↦ ?_
  · have h1 (ω : Ω) : markedPointMeasure N U ω (Ioc (s : ℝ) t ×ˢ B) =
        ∑' i, ({ω | N s ω ≤ i} ∩ ({ω | i < N t ω} ∩ U i ⁻¹' B)).indicator 1 ω := by
      rw [markedPointMeasure_box (hmono _) (hrc _) s t hB,
        tsum_eq_sum (s := Finset.Ico (N s ω) (N t ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        by_cases h : U i ω ∈ B <;> simp [h, hi.1, hi.2]
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine indicator_of_notMem ?_ _
        rintro ⟨h1, h2, -⟩
        exact hi ⟨h1, h2⟩
    simp only [h1]
    refine @Measurable.tsum _ _ _ (𝓕 t) _ _ _ _ _ _ _ _ _ _ _ _ fun i ↦ ?_
    refine Measurable.indicator (m := 𝓕 t) measurable_const (MeasurableSet.inter ?_ (hUm t i hB))
    exact ((hNm s).mono (𝓕.mono hst) le_rfl) measurableSet_Iic
  · simp only [hc s t hB]
    have h := (hF hB).comp
      (comap_measurable fun ω ↦ (N t ω - N s ω, fun i ↦ U (N s ω + i) ω))
    exact indep_of_indep_of_le_right (hind s t hst).symm h.comap_le
  · simp only [hc s t hB]
    refine ((hlaw s t hst).lintegral_comp (hF hB).aemeasurable).trans ?_
    rw [lintegral_prod _ (hF hB).aemeasurable]
    have h1 (n : ℕ) : ∫⁻ u : ℕ → E, ∑ i ∈ Finset.range n, B.indicator (1 : E → ℝ≥0∞) (u i)
        ∂Measure.infinitePi (fun _ : ℕ ↦ ν) = n * ν B := by
      have h2 (i : ℕ) : Measurable fun u : ℕ → E ↦ B.indicator (1 : E → ℝ≥0∞) (u i) :=
        (measurable_one.indicator hB).comp (measurable_pi_apply i)
      rw [lintegral_finsetSum _ fun i _ ↦ h2 i]
      have h3 (i : ℕ) : ∫⁻ u : ℕ → E, B.indicator 1 (u i) ∂Measure.infinitePi (fun _ : ℕ ↦ ν)
          = ν B := by
        rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).lintegral_comp
          (measurable_one.indicator hB), lintegral_indicator_one hB]
      simp [h3]
    have h4 : (Λ • ν) B = Λ * ν B := Measure.nnreal_smul_coe_apply _ _ _
    simp only [h1]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_natCast_poissonMeasure, ENNReal.coe_mul, h4,
      ← NNReal.coe_sub hst.le, ENNReal.ofReal_coe_nnreal]
    ring

namespace IsPoissonProcess

/-- The points of a Poisson process with marks are almost surely a measure of jumps. -/
theorem ae_isJumpMeasure_markedPointMeasure (hN : IsPoissonProcess N Λ P) (U : ℕ → Ω → E) :
    ∀ᵐ ω ∂P, IsJumpMeasure (markedPointMeasure N U ω) :=
  hN.ae_le_leftLim_add_one.mono fun ω h ↦
    MathFinLib.isJumpMeasure_markedPointMeasure (hN.mono ω) (hN.rightCont ω) h

/-- **A Poisson process with independent marks has the intensity `Λ dt ⊗ ν`**, where `ν` is the law
of a mark, for the filtration which the path of the count and the marks of the past generate. -/
theorem hasJumpIntensity_markedPointMeasure (hN : IsPoissonProcess N Λ P)
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P)
    (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hNU : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ U i ω) P) :
    HasJumpIntensity (hN.markFiltration hU) P (markedPointMeasure N U) (Λ • P.map (U 0)) := by
  have := hN.isProbabilityMeasure
  refine MathFinLib.hasJumpIntensity_markedPointMeasure hN.mono hN.rightCont (fun t ↦ ?_)
    (fun t i B hB n ↦ ?_) (fun s t hst ↦ (hN.hasLaw_indep_marks_restart hU hind hid hNU hst.le).2)
    fun s t hst ↦ (hN.hasLaw_indep_marks_restart hU hind hid hNU hst.le).1
  · exact hN.measurable_markFiltration hU (g := fun _ ↦ N t)
      (fun n ↦ (hN.measurable_filtration le_rfl).mono le_sup_left le_rfl) fun _ ↦ rfl
  · have h1 : MeasurableSet[hN.pastWithMarks U t n] (N t ⁻¹' {n}) :=
      hN.filtration_le_pastWithMarks t n _ (hN.measurableSet_count_eq le_rfl n)
    by_cases hi : i < n
    · have h2 : {ω | i < N t ω} ∩ U i ⁻¹' B ∩ N t ⁻¹' {n} = U i ⁻¹' B ∩ N t ⁻¹' {n} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2 ▸ hi, h.1⟩, h.2⟩⟩
      rw [h2]
      exact MeasurableSet.inter (hN.measurable_pastWithMarks hi hB) h1
    · have h2 : {ω | i < N t ω} ∩ U i ⁻¹' B ∩ N t ⁻¹' {n} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω h ↦ hi ?_
        rw [← show N t ω = n from h.2]
        exact h.1.1
      rw [h2]
      exact @MeasurableSet.empty _ (hN.pastWithMarks U t n)

end IsPoissonProcess

end MathFinLib
