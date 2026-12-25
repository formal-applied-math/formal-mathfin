/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Pairing and extending independent families

Two independent random vectors whose coordinates are independent within each vector
give independent coordinate pairs. The distinction between vector independence and
independence at each index matters for applications to claims and arrival times.

An independent family that is given for some indices only can be continued by constants at the
others. So a theorem about a whole sequence applies to finitely many variables.

## Main results

* `iIndepFun_pairs` transports the two product laws through the pairing equivalence.
* `iIndepFun_ite_const`: independent variables stay independent when some are replaced by constants.

## Tags

independence, product measure, random vector, MSC 60E05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathFinLib

/-- Independent families, independent also as entire vectors, can be paired
coordinatewise. Only finite subvectors need a product measure. -/
theorem iIndepFun_pairs {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → α} {Y : ι → Ω → β} (hx : ∀ i, Measurable (X i))
    (hy : ∀ i, Measurable (Y i)) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (h : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  let A := fun ω (i : s) ↦ X i ω
  let B := fun ω (i : s) ↦ Y i ω
  have ha : Measurable A := Measurable.of_eval fun i ↦ hx i
  have hb : Measurable B := Measurable.of_eval fun i ↦ hy i
  have hab : IndepFun A B P :=
    h.comp (φ := fun f (i : s) ↦ f i) (ψ := fun f (i : s) ↦ f i)
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
  have hpair : MeasurePreserving (fun ω ↦ (A ω, B ω)) P
      ((Measure.pi fun i : s ↦ P.map (X i)).prod (Measure.pi fun i : s ↦ P.map (Y i))) := by
    refine ⟨ha.prodMk hb, ?_⟩
    rw [hab.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable]
    exact congrArg₂ Measure.prod
      ((iIndepFun_iff_finset.mp hX s).map_fun_eq_pi_map fun i ↦ (hx i).aemeasurable)
      ((iIndepFun_iff_finset.mp hY s).map_fun_eq_pi_map fun i ↦ (hy i).aemeasurable)
  have he := measurePreserving_arrowProdEquivProdArrow α β s
    (fun i ↦ P.map (X i)) (fun i ↦ P.map (Y i))
  refine (iIndepFun_iff_map_fun_eq_pi_map (ι := ↥s) (fun i ↦
    ((hx i).prodMk (hy i)).aemeasurable)).mpr ?_
  refine ((MeasurePreserving.symm _ he).comp hpair).map_eq.trans ?_
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  have hi : IndepFun (X i) (Y i) P :=
    h.comp (measurable_pi_apply i.val) (measurable_pi_apply i.val)
  exact (hi.map_prod_eq_prod_map_map (hx i).aemeasurable (hy i).aemeasurable).symm

/-- Independent random variables stay independent when some of them are replaced by constants. For
the variables which are replaced nothing is assumed. -/
theorem iIndepFun_ite_const {ι β Ω : Type*} {mβ : MeasurableSpace β} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (p : ι → Prop) [DecidablePred p] {f : ι → Ω → β} (c : ι → β)
    (h : iIndepFun (fun i : {i // p i} ↦ f i) P) :
    iIndepFun (fun i ω ↦ if p i then f i ω else c i) P := by
  have := h.isProbabilityMeasure
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hS ↦ ?_
  have h1 i (hi : p i) : (fun ω ↦ if p i then f i ω else c i) ⁻¹' sets i = f i ⁻¹' sets i := by
    simp [hi]
  by_cases hc : ∀ i ∈ S, ¬ p i → c i ∈ sets i
  · have h2 i (hi : i ∈ S) (hp : ¬ p i) :
        (fun ω ↦ if p i then f i ω else c i) ⁻¹' sets i = Set.univ := by
      simp [hp, hc i hi hp]
    have h3 : ⋂ i ∈ S, (fun ω ↦ if p i then f i ω else c i) ⁻¹' sets i
        = ⋂ i ∈ S.subtype p, f i ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_subtype, Subtype.forall]
      refine forall_congr' fun i ↦ ⟨fun h4 hp hi ↦ h1 i hp ▸ h4 hi, fun h4 hi ↦ ?_⟩
      by_cases hp : p i
      · exact h1 i hp ▸ h4 hp hi
      · exact h2 i hi hp ▸ Set.mem_univ ω
    rw [h3, h.measure_inter_preimage_eq_mul (S.subtype p) (sets := fun i ↦ sets i)
      fun i hi ↦ hS i (Finset.mem_subtype.1 hi),
      Finset.prod_subtype_eq_prod_filter (fun i ↦ P (f i ⁻¹' sets i))]
    refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans (Finset.prod_filter_of_ne fun i hi h4 ↦ ?_)
    · rw [h1 i (Finset.mem_filter.1 hi).2]
    · by_contra hp
      exact h4 (by rw [h2 i hi hp, measure_univ])
  · push Not at hc
    obtain ⟨i, hi, hp, hci⟩ := hc
    have h2 : (fun ω ↦ if p i then f i ω else c i) ⁻¹' sets i = ∅ := by simp [hp, hci]
    rw [Finset.prod_eq_zero hi (by rw [h2, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hi) (by rw [h2, measure_empty])

end MathFinLib
