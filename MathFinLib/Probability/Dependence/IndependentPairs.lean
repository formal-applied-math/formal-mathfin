/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Pairing independent families

Two independent random vectors whose coordinates are independent within each vector
give independent coordinate pairs. The distinction between vector independence and
independence at each index matters for applications to claims and arrival times.

## Main results

* `iIndepFun_pairs` transports the two product laws through the pairing equivalence.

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

end MathFinLib
