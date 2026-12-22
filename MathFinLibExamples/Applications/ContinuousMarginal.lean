/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A digital under a continuous quoted terminal law

In this illustrative discounted two-date market, the terminal stock is uniform on the unit
interval and costs its mean at the initial date, when no terminal information is available.
Full terminal calibration sets every digital quote from that uniform law. The Fatou
no-free-lunch condition holds. For a digital paying when the terminal stock is in the upper
half of the interval, the least cash amount covering the claim in the Fatou-closed lower
cone of bounded elementary and static gains is one half.
-/

@[expose] public section

namespace MathFinLib.Examples.ContinuousMarginal

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Lebesgue measure on the unit interval is already a probability. -/
noncomputable def uniformLaw : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable instance : IsProbabilityMeasure uniformLaw := by
  constructor
  rw [uniformLaw, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num

/-- No terminal information is available initially. The terminal stock is observed at date one. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    obtain rfl | hj := eq_or_ne j 0
    · have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      exact le_rfl
    · by_cases hi : i = 0 <;> simp [hi, hj]
  le' n := by by_cases hn : n = 0 <;> simp [hn]

/-- The stock starts at its mean and finishes at the realized terminal value. -/
noncomputable def stock (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then ∫ y, y ∂uniformLaw else x

private theorem stock_adapted (n : ℕ) : StronglyMeasurable[information n] (stock n) := by
  cases n with
  | zero => exact stronglyMeasurable_const
  | succ n =>
    change StronglyMeasurable (fun x : ℝ ↦ x)
    exact measurable_id.stronglyMeasurable

private theorem stock_bounded (n : ℕ) : ∃ C : ℝ, ∀ᵐ x ∂uniformLaw, ‖stock n x‖ ≤ C := by
  cases n with
  | zero =>
    exact ⟨‖∫ y, y ∂uniformLaw‖, Filter.Eventually.of_forall fun x ↦ by
      simp [stock]⟩
  | succ n =>
    refine ⟨1, ?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1)
      measurableSet_Icc] with x hx
    change |x| ≤ 1
    exact abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩

/-- The terminal stock is the identity on the state space. -/
theorem terminal_measurable : Measurable (stock 1) := measurable_id

/-- The physical law itself is calibrated and makes the discounted stock a martingale. -/
theorem uniform_calibrated :
    uniformLaw ∈ calibratedMartingaleMeasures information uniformLaw stock uniformLaw := by
  refine ⟨⟨⟨inferInstance, .rfl, .rfl⟩, ?_⟩, Measure.map_id⟩
  have hi : Integrable (fun x : ℝ ↦ x) uniformLaw := by
    obtain ⟨C, hC⟩ := stock_bounded 1
    exact Integrable.of_bound measurable_id.aestronglyMeasurable C hC
  refine martingale_min_of_condExp_succ (fun n _ ↦ stock_adapted n)
    (fun n _ ↦ ?_) (fun n hn ↦ ?_)
  · cases n with
    | zero => exact integrable_const _
    | succ n => exact hi
  · obtain rfl := Nat.lt_one_iff.mp hn
    change (fun _ : ℝ ↦ ∫ y, y ∂uniformLaw) =ᵐ[uniformLaw]
      uniformLaw[(fun x : ℝ ↦ x) | ⊥]
    rw [condExp_bot]

/-- Every bounded digital can be issued from the uniform marginal without a Fatou free lunch. -/
theorem uniform_noFreeLunch :
    NoFreeLunchWithQuotes
      (information.elementaryIncrements (fun (_ : Unit) n ↦ stock (min n 1)) uniformLaw)
      (terminalIndicatorLp uniformLaw terminal_measurable) (fun A ↦ uniformLaw.real A.1) :=
  (calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators (fun n _ ↦ stock_adapted n)
    (fun n _ ↦ stock_bounded n) terminal_measurable).mp ⟨uniformLaw, uniform_calibrated⟩

/-- The high digital pays in the upper half of the unit price interval. -/
noncomputable def upper : {s : Set ℝ // MeasurableSet s} := ⟨Icc (1 / 2) 1, measurableSet_Icc⟩

/-- The bounded class of the upper-half digital. -/
noncomputable def upperPayoff : Lp ℝ ∞ uniformLaw :=
  terminalIndicatorLp uniformLaw terminal_measurable upper

/-- Simultaneous holdings in bounded digitals and elementary stock trades. -/
noncomputable def gains : Submodule ℝ (Lp ℝ ∞ uniformLaw) :=
  Submodule.span ℝ
    (range (fun A ↦ terminalIndicatorLp uniformLaw terminal_measurable A -
      Lp.const ∞ uniformLaw (uniformLaw.real A.1)) ∪
      information.elementaryIncrements (fun (_ : Unit) n ↦ stock (min n 1)) uniformLaw)

private theorem upper_quote : uniformLaw.real upper.1 = 1 / 2 := by
  rw [measureReal_def, uniformLaw, Measure.restrict_apply upper.2]
  change (volume (Icc (1 / 2 : ℝ) 1 ∩ Icc 0 1)).toReal = _
  rw [inter_eq_left.mpr (Icc_subset_Icc_left (by norm_num)), Real.volume_Icc]
  norm_num

private theorem upper_value {R : Measure ℝ}
    (hR : R ∈ calibratedMartingaleMeasures information uniformLaw stock uniformLaw) :
    (∫ ω, upperPayoff ω ∂R) = 1 / 2 := by
  have := hR.1.isProb
  rw [upperPayoff, integral_congr_ae (hR.1.ac.ae_eq
    (ae_eq_terminalIndicatorLp terminal_measurable upper))]
  exact ((map_eq_iff_integral_terminalIndicator terminal_measurable).mp hR.2 upper).trans
    upper_quote

/-- The cash threshold for the high digital in the completed lower cone is one half. -/
theorem upper_digital_Fatou_hedge (x : ℝ) :
    Lp.FatouClosure {f | ∃ g ∈ gains, f ≤ g} (upperPayoff - Lp.const ∞ uniformLaw x) ↔
      1 / 2 ≤ x := by
  unfold gains
  rw [fatouClosure_sub_const_iff_le_calibrated (fun n _ ↦ stock_adapted n)
    (fun n _ ↦ stock_bounded n) terminal_measurable ⟨uniformLaw, uniform_calibrated⟩]
  exact ⟨fun h ↦ (upper_value uniform_calibrated).symm.le.trans (h uniformLaw uniform_calibrated),
    fun h R hR ↦ (upper_value hR).le.trans h⟩

end MathFinLib.Examples.ContinuousMarginal
