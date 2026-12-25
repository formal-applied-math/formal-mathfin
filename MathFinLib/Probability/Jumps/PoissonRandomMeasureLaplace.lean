/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Jumps.PoissonPgf
public import MathFinLib.Probability.Jumps.PoissonRandomMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Process.Basic

/-!
# Images, restrictions and the Laplace functional of a Poisson random measure

Let `N` be a Poisson random measure of intensity `m` on a measurable space `S`
(`IsPoissonRandomMeasure`). No topology on `S` and no finiteness of `m` is assumed.

* **Operations.** The image of `N` under a measurable map and the restriction of `N` to a measurable
  set are Poisson random measures, and the intensity is the image and the restriction of `m`.
* **Complete independence.** The definition says that the number of points in one set `D` is
  independent of the numbers of points in the sets disjoint from `D`. It follows that the whole
  configurations of points in pairwise disjoint sets are independent
  (`IsPoissonRandomMeasure.iIndepFun_restrict`): finitely many sets cut a region into finitely many
  disjoint pieces (`exists_disjoint_pieces`), which one adds one by one, and finite families
  determine independence. By the same pieces the definition follows from the independence of the
  numbers of points in finitely many disjoint sets.
* **The Laplace functional** (`IsPoissonRandomMeasure.lintegral_exp_neg_lintegral`):
  `𝔼[exp (-∫ f dN)] = exp (-∫ (1 - exp (-f)) dm)` for every measurable `f : S → [0, ∞]`. For a
  multiple of an indicator function this is the generating function of the Poisson law. Both sides
  are multiplicative for sums of functions with disjoint supports, by independence, and continuous
  along increasing sequences.

The exponential function of `-x` for `x ∈ [0, ∞]` is `EReal.exp (-x)`, with the value `0` at
`x = ∞`. So the Laplace functional holds also if one side is infinite in the exponent: if
`∫ (1 - exp (-f)) dm = ∞`, then `∫ f dN = ∞` almost surely
(`IsPoissonRandomMeasure.ae_lintegral_eq_top`).

## Main results

* `IsPoissonRandomMeasure.map`, `IsPoissonRandomMeasure.restrict`,
  `IsPoissonRandomMeasure.comp_measurePreserving`: images, restrictions, and change of the
  probability space.
* `IsPoissonRandomMeasure.iIndepFun_restrict`, `IsPoissonRandomMeasure.iIndepFun_count`: the points
  in disjoint sets are independent.
* `IsPoissonRandomMeasure.of_iIndepFun_count`, `isPoissonRandomMeasure_iff_iIndepFun_count`: the
  definition is equivalent to the one of the textbooks, with independent numbers of points in
  finitely many disjoint sets.
* `IsPoissonRandomMeasure.ae_exists_nat_count_eq`: a set of finite intensity has almost surely
  finitely many points.
* `IsPoissonRandomMeasure.lintegral_lintegral`: Campbell's formula `𝔼[∫ f dN] = ∫ f dm`.
* `IsPoissonRandomMeasure.lintegral_exp_neg_lintegral`: the Laplace functional.
* `IsPoissonRandomMeasure.ae_lintegral_eq_top`: a condition for `∫ f dN = ∞` almost surely.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Proposition 2.7,
  Definition 3.1, Theorem 3.9, Theorem 5.1 and Theorem 5.2

## Tags

Poisson random measure, Laplace functional, Campbell formula, mapping theorem, restriction theorem,
complete independence, MSC 60G55, MSC 60G57
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] {N : Ω → Measure S}
  {m : Measure S} {P : Measure Ω}

/-- **Finitely many sets cut a set into finitely many disjoint pieces.** For finitely many
measurable sets `C j` and a measurable set `R` there are pairwise disjoint measurable subsets
`A 0, …, A (n - 1)` of `R` with the following property. For each `j` there is a set `s j` of indices
such that under every measure the measure of `C j ∩ R` is the sum of the measures of the `A i` with
`i ∈ s j`. -/
lemma exists_disjoint_pieces {J : Type*} [Finite J] {C : J → Set S}
    (hC : ∀ j, MeasurableSet (C j)) {R : Set S} (hR : MeasurableSet R) :
    ∃ (n : ℕ) (A : Fin n → Set S) (s : J → Finset (Fin n)), (∀ i, MeasurableSet (A i)) ∧
      (∀ i, A i ⊆ R) ∧ Pairwise (Disjoint on A) ∧
      ∀ (μ : Measure S) (j : J), μ (C j ∩ R) = ∑ i ∈ s j, μ (A i) := by
  classical
  have := Fintype.ofFinite J
  -- a piece holds the points of `R` which lie in the same sets `C j`
  let g (y : S) (j : J) : Prop := y ∈ C j
  have hg : Measurable g := measurable_pi_iff.2 fun j ↦ (hC j).mem
  let e := Fintype.equivFin (J → Prop)
  let A (i : Fin (Fintype.card (J → Prop))) : Set S := g ⁻¹' {e.symm i} ∩ R
  have hA (i) : MeasurableSet (A i) := (hg (measurableSet_singleton _)).inter hR
  have hd : Pairwise (Disjoint on A) := fun i i' hi ↦ disjoint_left.2 fun y hy hy' ↦
    hi (e.symm.injective (hy.1.symm.trans hy'.1))
  refine ⟨_, A, fun j ↦ {i | e.symm i j}, hA, fun i ↦ inter_subset_right, hd, fun μ j ↦ ?_⟩
  rw [← measure_biUnion_finset (fun i _ i' _ hi ↦ hd hi) fun i _ ↦ hA i]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_filter_univ, exists_prop, A, mem_preimage,
    mem_singleton_iff]
  refine ⟨fun h ↦ ⟨e (g y), ?_, (e.symm_apply_apply _).symm, h.2⟩,
    fun ⟨i, h1, h2, h3⟩ ↦ ⟨(congrFun h2 j).mpr h1, h3⟩⟩
  rw [e.symm_apply_apply]
  exact h.1

namespace IsPoissonRandomMeasure

/-- A Poisson random measure is a measurable map to the measures on `S`. -/
theorem measurable (hN : IsPoissonRandomMeasure N m P) : Measurable N :=
  Measure.measurable_of_measurable_coe _ fun _ ↦ hN.measurable_eval

/-- The number of points in a set of finite intensity has a Poisson law. -/
theorem hasLaw (hN : IsPoissonRandomMeasure N m P) {B : Set S} (hB : MeasurableSet B)
    (hfin : m B ≠ ⊤) : HasLaw (fun ω ↦ N ω B) (poissonMeasureENN (m B).toNNReal) P :=
  ⟨(hN.measurable_eval hB).aemeasurable, hN.poisson_law hB hfin⟩

/-- The underlying measure is a probability measure. -/
theorem isProbabilityMeasure (hN : IsPoissonRandomMeasure N m P) : IsProbabilityMeasure P := by
  have h := hN.poisson_law .empty (by simp)
  have h1 : IsProbabilityMeasure (P.map fun ω ↦ N ω ∅) := h ▸
    inferInstanceAs (IsProbabilityMeasure ((poissonMeasure _).map _))
  exact (Measure.isProbabilityMeasure_map_iff (hN.measurable_eval .empty).aemeasurable).1 h1

/-! ### Images and restrictions -/

/-- A Poisson random measure stays one if it is read on another probability space. -/
theorem comp_measurePreserving {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {φ : Ω' → Ω} (hN : IsPoissonRandomMeasure N m P) (hφ : MeasurePreserving φ P' P) :
    IsPoissonRandomMeasure (fun ω ↦ N (φ ω)) m P' where
  measurable_eval hB := (hN.measurable_eval hB).comp hφ.measurable
  poisson_law hB hfin := ((hN.hasLaw hB hfin).comp hφ.hasLaw).map_eq
  ae_eq_top hB htop := hφ.quasiMeasurePreserving.ae (hN.ae_eq_top hB htop)
  indep_of_disjoint_region {D} hD := by
    have h1 : ⨆ C ∈ {C : Set S | Disjoint C D ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω ↦ N (φ ω) C) inferInstance
          = (⨆ C ∈ {C : Set S | Disjoint C D ∧ MeasurableSet C},
            MeasurableSpace.comap (fun ω ↦ N ω C) inferInstance).comap φ := by
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    have h2 : MeasurableSpace.comap (fun ω ↦ N (φ ω) D) inferInstance
        = (MeasurableSpace.comap (fun ω ↦ N ω D) inferInstance).comap φ := by
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [h1, h2, Indep_iff]
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    have hs' : MeasurableSet s :=
      iSup₂_le (fun C hC ↦ (hN.measurable_eval (B := C) hC.2).comap_le) _ hs
    have ht' : MeasurableSet t := (hN.measurable_eval hD).comap_le _ ht
    rw [← preimage_inter, hφ.measure_preimage (hs'.inter ht').nullMeasurableSet,
      hφ.measure_preimage hs'.nullMeasurableSet, hφ.measure_preimage ht'.nullMeasurableSet,
      (Indep_iff _ _ _).1 (hN.indep_of_disjoint_region hD) s t hs ht]

/-- **The mapping theorem.** The image of a Poisson random measure of intensity `m` under a
measurable map `f` is a Poisson random measure, and its intensity is the image of `m`. -/
theorem map {T : Type*} [MeasurableSpace T] (hN : IsPoissonRandomMeasure N m P) {f : S → T}
    (hf : Measurable f) : IsPoissonRandomMeasure (fun ω ↦ (N ω).map f) (m.map f) P where
  measurable_eval hB := by
    simp only [Measure.map_apply hf hB]
    exact hN.measurable_eval (hf hB)
  poisson_law hB hfin := by
    simp only [Measure.map_apply hf hB] at hfin ⊢
    exact hN.poisson_law (hf hB) hfin
  ae_eq_top hB htop := by
    simp only [Measure.map_apply hf hB] at htop ⊢
    exact hN.ae_eq_top (hf hB) htop
  indep_of_disjoint_region {D} hD := by
    simp only [Measure.map_apply hf hD]
    refine indep_of_indep_of_le_left (hN.indep_of_disjoint_region (hf hD)) (iSup₂_le fun C hC ↦ ?_)
    simp only [Measure.map_apply hf hC.2]
    exact le_iSup₂_of_le (f ⁻¹' C) ⟨hC.1.preimage f, hf hC.2⟩ le_rfl

/-- The points of a Poisson random measure in a measurable set are a Poisson random measure. -/
theorem restrict (hN : IsPoissonRandomMeasure N m P) {R : Set S} (hR : MeasurableSet R) :
    IsPoissonRandomMeasure (fun ω ↦ (N ω).restrict R) (m.restrict R) P where
  measurable_eval hB := by
    simp only [Measure.restrict_apply hB]
    exact hN.measurable_eval (hB.inter hR)
  poisson_law hB hfin := by
    simp only [Measure.restrict_apply hB] at hfin ⊢
    exact hN.poisson_law (hB.inter hR) hfin
  ae_eq_top hB htop := by
    simp only [Measure.restrict_apply hB] at htop ⊢
    exact hN.ae_eq_top (hB.inter hR) htop
  indep_of_disjoint_region {D} hD := by
    simp only [Measure.restrict_apply hD]
    refine indep_of_indep_of_le_left (hN.indep_of_disjoint_region (hD.inter hR))
      (iSup₂_le fun C hC ↦ ?_)
    simp only [Measure.restrict_apply hC.2]
    exact le_iSup₂_of_le (C ∩ R) ⟨hC.1.mono inter_subset_left inter_subset_left, hC.2.inter hR⟩
      le_rfl

/-- **The points in two disjoint sets are independent.** -/
theorem indepFun_restrict (hN : IsPoissonRandomMeasure N m P) {R R' : Set S} (hR : MeasurableSet R)
    (hR' : MeasurableSet R') (hd : Disjoint R R') :
    IndepFun (fun ω ↦ (N ω).restrict R) (fun ω ↦ (N ω).restrict R') P := by
  have := hN.isProbabilityMeasure
  have hX := (hN.restrict hR).measurable
  have h1 : IndepFun (fun ω ↦ (N ω).restrict R)
      (fun ω (C : {C : Set S // MeasurableSet C}) ↦ N ω (C ∩ R')) P := by
    refine IndepFun.indepFun_process hX (fun C ↦ hN.measurable_eval (C.2.inter hR')) fun J ↦ ?_
    -- the finitely many sets cut `R'` into finitely many disjoint pieces, added one by one
    obtain ⟨n, A, s, hA, hAR, hAd, hs⟩ :=
      exists_disjoint_pieces (C := fun C : J ↦ C.1.1) (fun C ↦ C.1.2) hR'
    have h2 (F : Finset (Fin n)) :
        Indep (⨆ i ∈ F, MeasurableSpace.comap (fun ω ↦ N ω (A i)) inferInstance)
          (MeasurableSpace.comap (fun ω ↦ (N ω).restrict R) inferInstance) P := by
      induction F using Finset.induction_on with
      | empty => simpa using indep_bot_left _
      | insert i F hi ih =>
        rw [Finset.iSup_insert, sup_comm]
        refine indep_sup_of_indep_sup (iSup₂_le fun k _ ↦ (hN.measurable_eval (hA k)).comap_le)
          (hN.measurable_eval (hA i)).comap_le hX.comap_le ih
          (indep_of_indep_of_le_right (hN.indep_of_disjoint_region (hA i)).symm (sup_le ?_ ?_))
        · exact iSup₂_le fun k hk ↦ le_iSup₂_of_le (A k)
            ⟨hAd (ne_of_mem_of_not_mem hk hi), hA k⟩ le_rfl
        · refine (@Measure.measurable_of_measurable_coe _ _ _ (_) _ fun C hC ↦ ?_).comap_le
          simp only [Measure.restrict_apply hC]
          exact measurable_iff_comap_le.2 (le_iSup₂_of_le (C ∩ R)
            ⟨hd.mono inter_subset_right (hAR i), hC.inter hR⟩ le_rfl)
    have h3 : IndepFun (fun ω ↦ (N ω).restrict R) (fun ω i ↦ N ω (A i)) P := by
      rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi]
      simpa using (h2 Finset.univ).symm
    have h4 : (fun ω (C : J) ↦ N ω (C ∩ R'))
        = (fun (x : Fin n → ℝ≥0∞) (C : J) ↦ ∑ i ∈ s C, x i) ∘ fun ω i ↦ N ω (A i) :=
      funext fun ω ↦ funext fun C ↦ hs (N ω) C
    rw [h4]
    exact h3.comp measurable_id (by fun_prop)
  refine indep_of_indep_of_le_right h1 (@Measure.measurable_of_measurable_coe _ _ _ (_) _
    fun C hC ↦ ?_).comap_le
  simp only [Measure.restrict_apply hC]
  exact (measurable_pi_apply (⟨C, hC⟩ : {C : Set S // MeasurableSet C})).comp
    (comap_measurable fun ω (C : {C : Set S // MeasurableSet C}) ↦ N ω (C ∩ R'))

/-- **Complete independence.** The points of a Poisson random measure in pairwise disjoint
measurable sets are independent of each other, each with the positions of all points in the set. -/
theorem iIndepFun_restrict {κ : Type*} (hN : IsPoissonRandomMeasure N m P) {R : κ → Set S}
    (hR : ∀ k, MeasurableSet (R k)) (hd : Pairwise (Disjoint on R)) :
    iIndepFun (fun k ω ↦ (N ω).restrict (R k)) P := by
  classical
  have := hN.isProbabilityMeasure
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F ↦ ?_
  induction F using Finset.induction_on with
  | empty => simp
  | insert k F hk ih =>
    intro B hB
    rw [Finset.prod_insert hk, ← ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi),
      Finset.set_biInter_insert]
    have hU : MeasurableSet (⋃ i ∈ F, R i) := F.measurableSet_biUnion fun i _ ↦ hR i
    have h1 := hN.indepFun_restrict (hR k) hU
      (disjoint_iUnion₂_right.2 fun i hi ↦ hd (ne_of_mem_of_not_mem hi hk).symm)
    have h2 (ω : Ω) (i : κ) (hi : i ∈ F) :
        (N ω).restrict (R i) = ((N ω).restrict (⋃ i ∈ F, R i)).restrict (R i) :=
      (Measure.restrict_restrict_of_subset (subset_biUnion_of_mem (u := R) hi)).symm
    have h3 : (⋂ i ∈ F, (fun ω ↦ (N ω).restrict (R i)) ⁻¹' B i)
        = (fun ω ↦ (N ω).restrict (⋃ i ∈ F, R i)) ⁻¹' ⋂ i ∈ F, (·.restrict (R i)) ⁻¹' B i := by
      ext ω
      simp only [mem_iInter, mem_preimage]
      exact forall₂_congr fun i hi ↦ by rw [h2 ω i hi]
    rw [h3]
    refine h1.measure_inter_preimage_eq_mul _ _ (hB k (Finset.mem_insert_self k F))
      (F.measurableSet_biInter fun i hi ↦ ?_)
    refine Measure.measurable_of_measurable_coe _ (fun C hC ↦ ?_)
      (hB i (Finset.mem_insert_of_mem hi))
    simp only [Measure.restrict_apply hC]
    exact Measure.measurable_coe (hC.inter (hR i))

/-- The numbers of points in pairwise disjoint measurable sets are independent. -/
theorem iIndepFun_count {κ : Type*} (hN : IsPoissonRandomMeasure N m P) {B : κ → Set S}
    (hB : ∀ k, MeasurableSet (B k)) (hd : Pairwise (Disjoint on B)) :
    iIndepFun (fun k ω ↦ N ω (B k)) P := by
  simpa [comp_def] using (hN.iIndepFun_restrict hB hd).comp (fun _ μ ↦ μ univ)
    fun _ ↦ Measure.measurable_coe .univ

/-- **From the textbook definition.** Let the number of points in each measurable set `B` be
measurable, with the Poisson law of mean `m B` if `m B` is finite, and almost surely infinite if
not. If the numbers of points in any finitely many pairwise disjoint measurable sets are
independent, then `N` is a Poisson random measure of intensity `m`. -/
theorem of_iIndepFun_count
    (hm : ∀ {B : Set S}, MeasurableSet B → Measurable fun ω ↦ N ω B)
    (hlaw : ∀ {B : Set S}, MeasurableSet B → m B ≠ ⊤ →
      P.map (fun ω ↦ N ω B) = poissonMeasureENN (m B).toNNReal)
    (htop : ∀ {B : Set S}, MeasurableSet B → m B = ⊤ → ∀ᵐ ω ∂P, N ω B = ⊤)
    (hind : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      Pairwise (Disjoint on B) → iIndepFun (fun i ω ↦ N ω (B i)) P) :
    IsPoissonRandomMeasure N m P where
  measurable_eval := hm
  poisson_law := hlaw
  ae_eq_top := htop
  indep_of_disjoint_region {D} hD := by
    have := (hind 0 Fin.elim0 (fun i ↦ i.elim0) fun i ↦ i.elim0).isProbabilityMeasure
    have h1 : IndepFun (fun ω (C : {C : Set S // Disjoint C D ∧ MeasurableSet C}) ↦ N ω C)
        (fun ω ↦ N ω D) P := by
      refine IndepFun.process_indepFun (fun C ↦ hm C.2.2) (hm hD) fun J ↦ ?_
      -- the finitely many sets cut the complement of `D` into finitely many disjoint pieces
      obtain ⟨n, A, s, hA, hAD, hAd, hs⟩ :=
        exists_disjoint_pieces (C := fun C : J ↦ C.1.1) (fun C ↦ C.1.2.2) hD.compl
      let B : Fin (n + 1) → Set S := Fin.cons D A
      have hB : ∀ i, MeasurableSet (B i) := Fin.cases hD hA
      have hDA (i : Fin n) : Disjoint D (A i) := disjoint_compl_right.mono_right (hAD i)
      have hBd : Pairwise (Disjoint on B) := by
        intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact hDA j
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (hDA i).symm
          | succ j => exact hAd fun h ↦ hij (congrArg Fin.succ h)
      have hφ : Measurable fun (x : ({0}ᶜ : Finset (Fin (n + 1))) → ℝ≥0∞) (C : J) ↦
          ∑ i ∈ s C, x ⟨i.succ, by simp⟩ := by fun_prop
      have hψ : Measurable fun x : ({0} : Finset (Fin (n + 1))) → ℝ≥0∞ ↦ x ⟨0, by simp⟩ :=
        measurable_pi_apply _
      have h2 := ((hind (n + 1) B hB hBd).indepFun_finset {0}ᶜ {0} disjoint_compl_left
        fun i ↦ hm (hB i)).comp hφ hψ
      have h3 : (fun ω (C : J) ↦ N ω C.1) = fun ω C ↦ ∑ i ∈ s C, N ω (A i) := by
        funext ω C
        refine (congrArg (N ω) ?_).trans (hs (N ω) C)
        exact (inter_eq_left.2 (subset_compl_iff_disjoint_right.2 C.1.2.1)).symm
      rw [h3]
      exact h2
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi] at h1
    rw [iSup_subtype']
    exact h1

/-- **The definition is the one of the textbooks**: `N` is a Poisson random measure of intensity `m`
if and only if the number of points in each measurable set `B` is a random variable with the Poisson
law of mean `m B`, the point mass at `∞` if `m B = ∞`, and the numbers of points in any finitely
many pairwise disjoint measurable sets are independent. -/
theorem _root_.MathFinLib.isPoissonRandomMeasure_iff_iIndepFun_count :
    IsPoissonRandomMeasure N m P ↔
      (∀ B : Set S, MeasurableSet B → Measurable fun ω ↦ N ω B) ∧
      (∀ B : Set S, MeasurableSet B → m B ≠ ⊤ →
        P.map (fun ω ↦ N ω B) = poissonMeasureENN (m B).toNNReal) ∧
      (∀ B : Set S, MeasurableSet B → m B = ⊤ → ∀ᵐ ω ∂P, N ω B = ⊤) ∧
      ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) → Pairwise (Disjoint on B) →
        iIndepFun (fun i ω ↦ N ω (B i)) P :=
  ⟨fun hN ↦ ⟨fun _ ↦ hN.measurable_eval, fun _ ↦ hN.poisson_law, fun _ ↦ hN.ae_eq_top,
    fun _ _ ↦ hN.iIndepFun_count⟩,
    fun ⟨hm, hlaw, htop, hind⟩ ↦ .of_iIndepFun_count (hm _) (hlaw _) (htop _) hind⟩

/-! ### Mean measure and Laplace functional -/

/-- The mean number of points in `B` is `m B`. -/
theorem lintegral_count (hN : IsPoissonRandomMeasure N m P) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω, N ω B ∂P = m B := by
  have := hN.isProbabilityMeasure
  by_cases hfin : m B = ⊤
  · rw [lintegral_congr_ae (hN.ae_eq_top hB hfin), hfin]
    simp
  · have h1 : ∫⁻ ω, N ω B ∂P = ∫⁻ x, x ∂P.map fun ω ↦ N ω B :=
      (lintegral_map measurable_id (hN.measurable_eval hB)).symm
    have h2 (n : ℕ) : (n : ℝ≥0∞) = ENNReal.ofReal n := by simp
    rw [h1, hN.poisson_law hB hfin, poissonMeasureENN, lintegral_map (by fun_prop) (by fun_prop),
      lintegral_congr h2, ← ofReal_integral_eq_lintegral_ofReal
        (PoissonPgf.integrable_natCast_poissonMeasure _) (.of_forall fun n ↦ Nat.cast_nonneg n),
      poissonMeasure_integral_id]
    simp [hfin]

/-- In a set of intensity zero there is almost surely no point. -/
theorem ae_count_eq_zero (hN : IsPoissonRandomMeasure N m P) {B : Set S} (hB : MeasurableSet B)
    (h : m B = 0) : ∀ᵐ ω ∂P, N ω B = 0 :=
  (lintegral_eq_zero_iff (hN.measurable_eval hB)).1 ((hN.lintegral_count hB).trans h)

/-- In a set of finite intensity there are almost surely finitely many points: `N ω B` is a natural
number. -/
theorem ae_exists_nat_count_eq (hN : IsPoissonRandomMeasure N m P) {B : Set S}
    (hB : MeasurableSet B) (hfin : m B ≠ ⊤) : ∀ᵐ ω ∂P, ∃ n : ℕ, N ω B = n := by
  have hR : MeasurableSet (range fun n : ℕ ↦ (n : ℝ≥0∞)) := (countable_range _).measurableSet
  have h : ∀ᵐ x ∂P.map fun ω ↦ N ω B, x ∈ range fun n : ℕ ↦ (n : ℝ≥0∞) := by
    rw [hN.poisson_law hB hfin]
    exact (ae_map_iff measurable_from_nat.aemeasurable hR).2 (.of_forall mem_range_self)
  exact ((ae_map_iff (hN.measurable_eval hB).aemeasurable hR).1 h).mono
    fun ω ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩

/-- **Campbell's formula.** The mean of the sum of `f ≥ 0` over the points of a Poisson random
measure is the integral of `f` against the intensity. -/
theorem lintegral_lintegral (hN : IsPoissonRandomMeasure N m P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂N ω ∂P = ∫⁻ z, f z ∂m := by
  have h : P.bind N = m := Measure.ext fun B hB ↦ by
    rw [Measure.bind_apply hB hN.measurable.aemeasurable, hN.lintegral_count hB]
  rw [← h, Measure.lintegral_bind hN.measurable.aemeasurable hf.aemeasurable]

/-- **The Laplace functional.** For a Poisson random measure `N` of intensity `m` and a measurable
function `f` with values in `[0, ∞]`,
`𝔼[exp (-∫ f dN)] = exp (-∫ (1 - exp (-f)) dm)`. No finiteness is assumed: `exp (-∞) = 0`. -/
theorem lintegral_exp_neg_lintegral (hN : IsPoissonRandomMeasure N m P) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, EReal.exp (-(∫⁻ z, f z ∂N ω : ℝ≥0∞)) ∂P
      = EReal.exp (-(∫⁻ z, (1 - EReal.exp (-(f z))) ∂m : ℝ≥0∞)) := by
  have := hN.isProbabilityMeasure
  set e : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ EReal.exp (-(x : EReal))
  have he : Continuous e := ENNReal.continuous_exp.comp
    (continuous_neg.comp continuous_coe_ennreal_ereal)
  have he0 : e 0 = 1 := by simp [e]
  have he_top : e ⊤ = 0 := by simp [e]
  have he1 (x : ℝ≥0∞) : e x ≤ 1 := by simp [e, EReal.coe_ennreal_nonneg]
  have he_anti : Antitone e := fun x y hxy ↦ EReal.exp_monotone
    (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hxy))
  have he_add (x y : ℝ≥0∞) : e (x + y) = e x * e y := by
    simp only [e, EReal.exp_neg, EReal.coe_ennreal_add, EReal.exp_add]
    refine ENNReal.mul_inv (.inl ?_) (.inr ?_) <;> simp [EReal.exp_eq_zero_iff]
  change ∫⁻ ω, e (∫⁻ z, f z ∂N ω) ∂P = e (∫⁻ z, (1 - e (f z)) ∂m)
  have hI {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable fun ω ↦ ∫⁻ z, f z ∂N ω :=
    (Measure.measurable_lintegral hf).comp hN.measurable
  refine Measurable.ennreal_induction (motive := fun f ↦ ∫⁻ ω, e (∫⁻ z, f z ∂N ω) ∂P
    = e (∫⁻ z, (1 - e (f z)) ∂m)) (fun c B hB ↦ ?_) (fun f g hfg hf hg ihf ihg ↦ ?_)
    (fun f hf hmono ih ↦ ?_) hf
  · -- a multiple of an indicator function
    have h1 (z : S) : 1 - e (B.indicator (fun _ ↦ c) z) = B.indicator (fun _ ↦ 1 - e c) z := by
      by_cases hz : z ∈ B <;> simp [hz, he0]
    simp only [h1, lintegral_indicator_const hB]
    by_cases hfin : m B = ⊤
    · rcases eq_or_ne c 0 with rfl | hc
      · simp [he0]
      have hc1 : 1 - e c ≠ 0 := by
        rw [Ne, tsub_eq_zero_iff_le, not_le]
        simp [e, pos_iff_ne_zero, hc]
      have h2 : (fun ω ↦ e (c * N ω B)) =ᵐ[P] 0 := (hN.ae_eq_top hB hfin).mono fun ω hω ↦ by
        simp [hω, ENNReal.mul_top hc, he_top]
      rw [lintegral_congr_ae h2, hfin, ENNReal.mul_top hc1, he_top]
      simp
    · -- the generating function of the Poisson law at `q = exp (-c)`
      set q : ℝ := (e c).toReal
      have hq : e c = ENNReal.ofReal q :=
        (ENNReal.ofReal_toReal ((he1 c).trans_lt ENNReal.one_lt_top).ne).symm
      have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using he1 c)
      have h2 (n : ℕ) : e (c * n) = ENNReal.ofReal (q ^ n) := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hq]
        induction n with
        | zero => simp [he0]
        | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, he_add, ih, pow_succ]
      have h3 : ∫⁻ ω, e (c * N ω B) ∂P = ∫⁻ x, e (c * x) ∂P.map fun ω ↦ N ω B :=
        (lintegral_map (he.measurable.comp (measurable_const_mul c))
          (hN.measurable_eval hB)).symm
      have h4 : 1 - e c = ENNReal.ofReal (1 - q) := by
        rw [hq, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one]
      rw [h3, hN.poisson_law hB hfin, poissonMeasureENN,
        lintegral_map (f := fun x ↦ e (c * x)) (he.measurable.comp (measurable_const_mul c))
          (by fun_prop),
        lintegral_congr h2, ← ofReal_integral_eq_lintegral_ofReal
          (PoissonPgf.integrable_pow_poissonMeasure _ q)
          (.of_forall fun n ↦ pow_nonneg ENNReal.toReal_nonneg n),
        PoissonPgf.integral_pow_poissonMeasure, h4, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_mul (sub_nonneg.2 hq1)]
      have h5 : 0 ≤ (1 - q) * (m B).toReal := mul_nonneg (sub_nonneg.2 hq1) ENNReal.toReal_nonneg
      simp only [e, EReal.coe_ennreal_ofReal, max_eq_left h5, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.ofReal_toReal hfin, ENNReal.coe_toNNReal_eq_toReal]
      congr 2
      ring
  · -- a sum of two functions with disjoint supports
    have h1 (z : S) : 1 - e ((f + g) z) = (1 - e (f z)) + (1 - e (g z)) := by
      by_cases hz : f z = 0
      · simp [hz, he0]
      · have hz' : g z = 0 := notMem_support.1 (disjoint_left.1 hfg hz)
        simp [hz', he0]
    have h2 (ω : Ω) : ∫⁻ z, (f + g) z ∂N ω = ∫⁻ z, f z ∂N ω + ∫⁻ z, g z ∂N ω :=
      lintegral_add_left hf _
    have h3 (h : S → ℝ≥0∞) (μ : Measure S) : ∫⁻ z, h z ∂μ.restrict (support h) = ∫⁻ z, h z ∂μ :=
      setLIntegral_eq_of_support_subset subset_rfl
    have h4 : IndepFun (fun ω ↦ e (∫⁻ z, f z ∂N ω)) (fun ω ↦ e (∫⁻ z, g z ∂N ω)) P :=
      ((hN.indepFun_restrict (measurableSet_support hf) (measurableSet_support hg) hfg).comp
        (φ := fun μ ↦ e (∫⁻ z, f z ∂μ)) (ψ := fun μ ↦ e (∫⁻ z, g z ∂μ))
        (he.measurable.comp (Measure.measurable_lintegral hf))
        (he.measurable.comp (Measure.measurable_lintegral hg))).congr
          (.of_forall fun ω ↦ congrArg e (h3 f _)) (.of_forall fun ω ↦ congrArg e (h3 g _))
    simp only [h1, h2, he_add]
    rw [lintegral_add_left (f := fun z ↦ 1 - e (f z))
      (measurable_const.sub (he.measurable.comp hf)), he_add, ← ihf, ← ihg]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (he.measurable.comp (hI hf))
      (he.measurable.comp (hI hg)) h4
  · -- an increasing limit
    have h1 (z : S) : Tendsto (fun n ↦ f n z) atTop (𝓝 (⨆ n, f n z)) :=
      tendsto_atTop_iSup fun i j hij ↦ hmono hij z
    have h2 (ω : Ω) : Tendsto (fun n ↦ ∫⁻ z, f n z ∂N ω) atTop (𝓝 (∫⁻ z, ⨆ n, f n z ∂N ω)) :=
      lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hf n).aemeasurable)
        (.of_forall fun z i j hij ↦ hmono hij z) (.of_forall h1)
    have h3 := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ ↦ 1)
      (fun n ↦ he.measurable.comp (hI (hf n))) (fun n ↦ .of_forall fun ω ↦ he1 _) (by simp)
      (.of_forall fun ω ↦ (he.tendsto _).comp (h2 ω))
    have h4 : Tendsto (fun n ↦ ∫⁻ z, (1 - e (f n z)) ∂m) atTop
        (𝓝 (∫⁻ z, (1 - e (⨆ n, f n z)) ∂m)) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun n ↦ (measurable_const.sub (he.measurable.comp (hf n))).aemeasurable)
        (.of_forall fun z i j hij ↦ tsub_le_tsub_left (he_anti (hmono hij z)) 1)
        (.of_forall fun z ↦ ENNReal.Tendsto.sub tendsto_const_nhds ((he.tendsto _).comp (h1 z))
          (.inl ENNReal.one_ne_top))
    exact tendsto_nhds_unique h3 (((he.tendsto _).comp h4).congr fun n ↦ (ih n).symm)

/-- **Infinitely much mass.** If `∫ (1 - exp (-f)) dm = ∞` for a measurable `f` with values in
`[0, ∞]`, then `∫ f dN = ∞` almost surely. -/
theorem ae_lintegral_eq_top (hN : IsPoissonRandomMeasure N m P) {f : S → ℝ≥0∞} (hf : Measurable f)
    (h : ∫⁻ z, (1 - EReal.exp (-(f z))) ∂m = ⊤) : ∀ᵐ ω ∂P, ∫⁻ z, f z ∂N ω = ⊤ := by
  have h1 := hN.lintegral_exp_neg_lintegral hf
  rw [h, EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot] at h1
  have h2 : Measurable fun ω ↦ EReal.exp (-(∫⁻ z, f z ∂N ω : ℝ≥0∞)) :=
    (ENNReal.continuous_exp.comp (continuous_neg.comp continuous_coe_ennreal_ereal)).measurable.comp
      ((Measure.measurable_lintegral hf).comp hN.measurable)
  filter_upwards [(lintegral_eq_zero_iff h2).1 h1] with ω hω
  simpa [EReal.exp_eq_zero_iff] using hω

end IsPoissonRandomMeasure

end MathFinLib
