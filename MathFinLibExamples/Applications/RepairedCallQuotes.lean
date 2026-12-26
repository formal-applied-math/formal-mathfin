/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Call quotes that admit arbitrage, and the closest law below the later one

Suppose the calls of two dates give the law `earlier` of the price change up to the first date,
`±2` with equal chances, and the law `later` of the change up to the second date, `±1` with equal
chances.

* The two laws are not in convex order: `E |X|` falls from `2` to `1`. So no martingale has these
  marginals, and the quotes admit arbitrage (`not_convexOrder_earlier_later`).
* The law below `later` in convex order that is closest to `earlier` is `later` itself, at squared
  distance `1` (`transportCost_earlier_later`), and no other law below `later` is that close
  (`eq_later_of_transportCost_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib
open scoped ENNReal NNReal

namespace MathFinLib.Examples.RepairedCallQuotes

/-- The law that puts mass one half at `a` and at `-a`. -/
noncomputable def twoPoint (a : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-a) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac a

/-- The law of the price change up to the first date. -/
noncomputable def earlier : Measure ℝ := twoPoint 2

/-- The law of the price change up to the second date. -/
noncomputable def later : Measure ℝ := twoPoint 1

instance (a : ℝ) : IsProbabilityMeasure (twoPoint a) :=
  ⟨by simp [twoPoint, ENNReal.inv_two_add_inv_two]⟩

instance : IsProbabilityMeasure earlier := inferInstanceAs (IsProbabilityMeasure (twoPoint 2))

instance : IsProbabilityMeasure later := inferInstanceAs (IsProbabilityMeasure (twoPoint 1))

/-- Every real function is integrable under a two-point law. -/
theorem integrable_twoPoint (a : ℝ) (f : ℝ → ℝ) : Integrable f (twoPoint a) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_twoPoint (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPoint a = (f (-a) + f a) / 2 := by
  rw [twoPoint, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp
  ring

/-- **The quotes admit arbitrage**: the two laws are not in convex order. -/
theorem not_convexOrder_earlier_later : ¬ConvexOrder earlier later := fun h ↦ by
  have h' := h convexOn_univ_norm (integrable_twoPoint _ _) (integrable_twoPoint _ _)
  simp only [earlier, later, integral_twoPoint] at h'
  norm_num at h'

/-- The later law, with its first moment. -/
noncomputable def laterLaw : WeightedLaw (normWeight ℝ) :=
  ⟨⟨later, inferInstance⟩, integrable_twoPoint _ _⟩

/-- Every mean of a conditional law lies in `[-1, 1]`, so no plan has a cost below one. -/
private lemma one_le_weakTransportCost :
    1 ≤ weakTransportCost earlier barycentreCost laterLaw := by
  refine le_iInf₂ fun q hq ↦ ?_
  have hsupp : ∀ᵐ y ∂later, |y| ≤ 1 := by
    simp [later, twoPoint, ae_add_measure_iff]
  have hb : ∀ᵐ x ∂earlier, ∀ᵐ y ∂(q x).toMeasure, |y| ≤ 1 := by
    refine Measure.ae_ae_of_ae_bind
      (WeightedLaw.measurable_toMeasure.comp hq.measurable).aemeasurable ?_
    rw [show earlier.bind (fun x ↦ (q x).toMeasure) = later from hq.bind_eq]
    exact hsupp
  have hx : ∀ᵐ x ∂earlier, |x| = 2 := by
    simp [earlier, twoPoint, ae_add_measure_iff]
  have h : ∀ᵐ x ∂earlier, 1 ≤ barycentreCost x (q x) := by
    filter_upwards [hb, hx] with x hx hx2
    have hm : ‖∫ y, y ∂(q x).toMeasure‖ ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (C := 1)
        (show ∀ᵐ y ∂(q x).toMeasure, ‖y‖ ≤ 1 from hx)
    have h1 : 1 ≤ ‖x - ∫ y, y ∂(q x).toMeasure‖ := by
      have := norm_sub_norm_le x (∫ y, y ∂(q x).toMeasure)
      rw [Real.norm_eq_abs x, hx2] at this
      linarith
    rw [barycentreCost, ← ofReal_norm]
    exact one_le_pow₀ (ENNReal.one_le_ofReal.2 h1)
  simpa using lintegral_mono_ae h

/-- The plan that moves `±2` to `±1` has cost one. -/
private lemma transportCost_earlier_later_le :
    transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier later ≤ 1 := by
  have hm : Measurable fun x : ℝ ↦ x / 2 := by fun_prop
  have hmap : earlier.map (fun x ↦ x / 2) = later := by
    rw [earlier, later, twoPoint, twoPoint, Measure.map_add _ _ hm, Measure.map_smul,
      Measure.map_smul, Measure.map_dirac' hm, Measure.map_dirac' hm]
    · norm_num
    all_goals exact hm.aemeasurable
  refine (transportCost_le (π := earlier.map fun x ↦ (x, x / 2))
    ((Measure.fst_map_prodMk measurable_id hm).trans Measure.map_id)
    ((Measure.snd_map_prodMk measurable_id hm).trans hmap)).trans_eq ?_
  rw [lintegral_map (by fun_prop) (show Measurable fun x : ℝ ↦ (x, x / 2) by fun_prop)]
  have h : ∀ᵐ x ∂earlier, ‖x - x / 2‖ₑ ^ 2 = 1 := by
    simp [earlier, twoPoint, ae_add_measure_iff, ← ofReal_norm]
    norm_num
  rw [lintegral_congr_ae h, lintegral_one, measure_univ]

private lemma main :
    transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier later = 1 ∧
      ∀ η : Measure ℝ, IsProbabilityMeasure η → Integrable id η → ConvexOrder η later →
        transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier η = 1 → η = later := by
  have h2 : MemLp id 2 earlier := by
    refine MemLp.of_bound aestronglyMeasurable_id 2 ?_
    simp [earlier, twoPoint, ae_add_measure_iff]
  obtain ⟨-, P, -, -, -, -, -, -, huniq, -⟩ := exists_gradient_map_convexOrder h2 laterLaw
  have hrefl : ConvexOrder later later := fun _ _ _ _ ↦ le_rfl
  have hle : weakTransportCost earlier barycentreCost laterLaw ≤
      transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier later := by
    rw [weakTransportCost_barycentreCost_eq_iInf]
    exact iInf₂_le later ⟨inferInstance, integrable_twoPoint _ _, hrefl⟩
  have hcost : transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier later = 1 :=
    le_antisymm transportCost_earlier_later_le (one_le_weakTransportCost.trans hle)
  have hV : weakTransportCost earlier barycentreCost laterLaw = 1 :=
    le_antisymm (hle.trans_eq hcost) one_le_weakTransportCost
  have hlater := huniq later inferInstance (integrable_twoPoint _ _) hrefl (hcost.trans hV.symm)
  refine ⟨hcost, fun η _ hη h hc ↦ ?_⟩
  exact (huniq η ‹_› hη h (hc.trans hV.symm)).trans hlater.symm

/-- **The squared distance from the earlier law to the later one is one.** -/
theorem transportCost_earlier_later :
    transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier later = 1 :=
  main.1

/-- **No other law below the later one is as close** to the earlier one. -/
theorem eq_later_of_transportCost_eq {η : Measure ℝ} [IsProbabilityMeasure η]
    (hη : Integrable id η) (h : ConvexOrder η later)
    (hc : transportCost (fun x z : ℝ ↦ ‖x - z‖ₑ ^ 2) earlier η = 1) : η = later :=
  main.2 η inferInstance hη h hc

end MathFinLib.Examples.RepairedCallQuotes
