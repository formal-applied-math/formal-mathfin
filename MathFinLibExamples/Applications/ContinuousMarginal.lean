/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Covering a call when digitals are quoted under a continuous law

In this illustrative discounted two-date market, the terminal stock is uniform on the unit
interval and costs its mean at the initial date, when no terminal information is available.
Full terminal calibration sets every digital quote from that uniform law. The Fatou
no-free-lunch condition holds. A call struck at one half is not among the quoted claims, but the
quotes fix its price: the least cash amount covering it in the Fatou-closed lower cone of bounded
elementary and static gains is `∫ (x − 1/2)⁺ dx = 1/8`.

## References

* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal Semistatic
  Portfolios*][NutzWieselZhao2023], equations (1.2) and (1.4)–(1.5)

## Tags

semistatic hedging, marginal calibration, superhedging, Fatou closure, MSC 91G20, JEL G13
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

/-- The payoff of the call struck at one half is bounded on the unit interval. -/
theorem callPayoff_memLp : MemLp (fun x : ℝ ↦ max (stock 1 x - 1 / 2) 0) ∞ uniformLaw := by
  refine memLp_top_of_bound (terminal_measurable.sub_const _ |>.max
    measurable_const).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1)
    measurableSet_Icc] with x hx
  change ‖max (x - 1 / 2) 0‖ ≤ 1
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [hx.2]) zero_le_one

/-- The bounded class of the call struck at one half. -/
noncomputable def callPayoff : Lp ℝ ∞ uniformLaw := callPayoff_memLp.toLp

/-- Simultaneous holdings in bounded digitals and elementary stock trades. -/
noncomputable def gains : Submodule ℝ (Lp ℝ ∞ uniformLaw) :=
  Submodule.span ℝ
    (range (fun A ↦ terminalIndicatorLp uniformLaw terminal_measurable A -
      Lp.const ∞ uniformLaw (uniformLaw.real A.1)) ∪
      information.elementaryIncrements (fun (_ : Unit) n ↦ stock (min n 1)) uniformLaw)

private theorem integral_call_uniformLaw : ∫ x, max (x - 1 / 2) 0 ∂uniformLaw = 1 / 8 := by
  have hc : Continuous fun x : ℝ ↦ max (x - 1 / 2) 0 := by fun_prop
  have h₁ : ∫ x in (0 : ℝ)..1 / 2, max (x - 1 / 2) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_]
    · simp
    · rw [uIcc_of_le (by norm_num)] at hx
      exact max_eq_right (by linarith [hx.2])
  have h₂ : ∫ x in (1 / 2 : ℝ)..1, max (x - 1 / 2) 0 = 1 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ x - 1 / 2) fun x hx ↦ ?_]
    · rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const]
      norm_num
    · rw [uIcc_of_le (by norm_num)] at hx
      exact max_eq_left (by linarith [hx.1])
  rw [uniformLaw, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) 1), h₁, h₂, zero_add]

/-- The digital quotes fix the call: every calibrated martingale measure prices it at `1/8`. -/
theorem call_value {R : Measure ℝ}
    (hR : R ∈ calibratedMartingaleMeasures information uniformLaw stock uniformLaw) :
    (∫ x, callPayoff x ∂R) = 1 / 8 := by
  have hmeas : Measurable fun y : ℝ ↦ max (y - 1 / 2) 0 := by fun_prop
  rw [callPayoff, integral_congr_ae (hR.1.ac.ae_eq callPayoff_memLp.coeFn_toLp),
    ← integral_map terminal_measurable.aemeasurable (f := fun y ↦ max (y - 1 / 2) 0)
      hmeas.aestronglyMeasurable, hR.2, integral_call_uniformLaw]

/-- The least cash amount covering the call in the completed lower cone is `1/8`. -/
theorem call_Fatou_hedge (x : ℝ) :
    Lp.FatouClosure {f | ∃ g ∈ gains, f ≤ g} (callPayoff - Lp.const ∞ uniformLaw x) ↔
      1 / 8 ≤ x := by
  unfold gains
  rw [fatouClosure_sub_const_iff_le_calibrated (fun n _ ↦ stock_adapted n)
    (fun n _ ↦ stock_bounded n) terminal_measurable ⟨uniformLaw, uniform_calibrated⟩]
  exact ⟨fun h ↦ (call_value uniform_calibrated).symm.le.trans (h uniformLaw uniform_calibrated),
    fun h R hR ↦ (call_value hR).le.trans h⟩

end MathFinLib.Examples.ContinuousMarginal
