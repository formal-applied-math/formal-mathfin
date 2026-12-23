/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Selling a block under permanent price impact: what the schedule can change

The question: a desk must sell `q` shares by time `T`. Without the order the price would be
`c + ∑ⱼ ∫ γⱼ dBʲ` with integrands of finite mean energy, a price with no drift, and every share sold
lowers it by `κ` for good. Does it pay to split the order, or to react to the price?

The inventory `v` starts at `q` and ends at `0`. It may jump, so blocks are allowed, and it may
depend on everything seen so far. A block is paid the average of the price before and the price
after it. Integration by parts for the price and the inventory gives the cash received as
`(v X)_T - ∫ X dv - κ q² / 2`, where the first two terms are an Itô process with integrands
`v_{s-} γⱼ`. Hence:

* the expected proceeds are `q c - κ q² / 2` for every such schedule (`integral_proceeds`);
* the variance is `∫₀ᵀ E ∑ⱼ (v_s γⱼ)² ds` (`variance_proceeds`). The schedule changes the risk and
  not the mean. One block at time `τ` with constant volatilities `σⱼ` has variance `q² τ ∑ⱼ σⱼ²`
  (`variance_proceeds_block`), so an earlier block has less variance, and the infimum `0` is not
  attained, because trading starts after time `0`.

With 100,000 shares at 50 and an impact of one cent per thousand shares, every schedule expects
4,950,000 (`integral_proceeds_figures`). The figures are illustrative.

The impact is linear and permanent. There is no spread, no fee and no temporary impact; the last is
the reason to trade slowly in the model of Almgren and Chriss. The inventory is bounded by a
constant, and trading starts after time `0`. The library's `noPriceManipulation_const_iff` treats
the same impact for deterministic trades at finitely many dates.

## References

* [Almgren and Chriss (2000)][AlmgrenChriss2000]

## Tags

optimal execution, permanent price impact, block trade, integration by parts, JEL G12, MSC 60H05
-/

@[expose] public section

namespace MathFinLibExamples.BlockTradeExecution

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.FilteredIto
open CommonNoise LocalIto CommonPredictable
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {q : ℝ} {v : ℝ≥0 → Ω → ℝ}

/-- A schedule that sells `q` shares by time `T`: the inventory is adapted and bounded, and its
paths are right-continuous with finite variation. -/
structure IsSchedule (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (q : ℝ) (v : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ s, Measurable[ℱ s] (v s)
  rightContinuous : ∀ ω s, ContinuousWithinAt (fun r ↦ v r ω) (Ici s) s
  variation : ∀ ω, BoundedVariationOn (fun s ↦ v s ω) univ
  bounded : ∃ C, ∀ s ω, |v s ω| ≤ C
  start : ∀ ω, v 0 ω = q
  finish : ∀ ω, v T ω = 0

/-- The price per share of a trade at time `s`. The trades so far have moved the price `X` by
`κ (v - q)`, and the trade itself is paid the average of the levels before and after it. -/
noncomputable def tradePrice (κ q : ℝ) (X v : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  X s + κ * ((v.leftLim s + v s) / 2 - q)

/-- The cash received on `(0, T]`: a decrease `-dv` of the inventory is paid the trade price. -/
noncomputable def proceeds (κ q : ℝ) (X : ℝ≥0 → ℝ) {v : ℝ≥0 → ℝ} (hv : BoundedVariationOn v univ)
    (T : ℝ≥0) : ℝ :=
  -∫ᵛ s in Ioc 0 T, tradePrice κ q X v s ∂•hv.vectorMeasure

/-- **The cost of the impact does not depend on the path.** By the chain rule with jumps the impact
takes `κ q² / 2` from the proceeds of every inventory path from `q` to `0`. -/
theorem proceeds_eq (κ : ℝ) {X v : ℝ≥0 → ℝ} (hX : ContinuousOn X (Icc 0 T))
    (hv : BoundedVariationOn v univ) (hr : ∀ s, ContinuousWithinAt v (Ici s) s) (h0 : v 0 = q)
    (hT : v T = 0) :
    proceeds κ q X hv T
      = v T * X T - (∫ᵛ s in Ioc 0 T, X s ∂•hv.vectorMeasure) - κ * q ^ 2 / 2 := by
  have hD : Continuous fun p : ℝ × ℝ ↦ κ * ((p.1 + p.2) / 2 - q) := by fun_prop
  have hflip : ContinuousLinearMap.lsmul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    ext; simp
  have himpact : ∫ᵛ s in Ioc 0 T, κ * ((v.leftLim s + v s) / 2 - q) ∂•hv.vectorMeasure
      = κ * q ^ 2 / 2 := by
    rw [hflip, setIntegral_differenceQuotient hv hr (f := fun x ↦ κ * (x ^ 2 / 2 - q * x))
      (D := fun y x ↦ κ * ((y + x) / 2 - q)) hD (fun y x ↦ by rw [smul_eq_mul]; ring), h0, hT]
    ring
  have hXi := vectorMeasure_integrableOn_of_continuousOn hv le_rfl hX
  have hIi := (integrable_leftLim_prodMk hv (D := fun y x ↦ κ * ((y + x) / 2 - q)) hD).integrableOn
    (s := Ioc 0 T)
  simp only [proceeds, tradePrice]
  rw [VectorMeasure.integral_fun_add hXi hIi, himpact, hT]
  ring

variable [IsProbabilityMeasure P] (hB : IsBrownianFamily B ℱ P) {γ : J → ℝ≥0 → Ω → ℝ} {c : ℝ}

/-- The proceeds, with the cost of the impact added back, are an Itô process at time `T` that starts
from `q c`, has no drift and has the integrands `v_{s-} γⱼ`. -/
theorem exists_isItoProcess_proceeds (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hE : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hv : IsSchedule ℱ T q v) (κ : ℝ) :
    let X := fun s ω ↦ c + ∑ j, localItoMod (hB.filtered j) (hγ j) s ω
    ∃ w, IsItoProcess hB T (fun _ ↦ q * c) (fun _ _ ↦ 0)
        (fun j s ω ↦ Function.leftLim (fun r ↦ v r ω) s * γ j s ω) w ∧
      (fun ω ↦ proceeds κ q (fun s ↦ X s ω) (hv.variation ω) T)
        =ᵐ[P] fun ω ↦ w T ω - κ * q ^ 2 / 2 := by
  intro X
  obtain ⟨C, hC⟩ := hv.bounded
  have h0 : IsSquareIntegrableDrift ℱ P T fun _ _ ↦ 0 :=
    ⟨measurable_const, fun _ ↦ measurable_const, fun _ _ ↦ integrableOn_zero, by simp⟩
  have h := isItoProcess_mul_sub_integral (hB := hB) hBc (c := fun _ ↦ c) h0 hγ hE hv.variation
    hv.adapted hC hv.rightContinuous
  simp only [integral_zero, add_zero, mul_zero, hv.start] at h
  refine ⟨_, h, ?_⟩
  filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_continuousOn (hB.filtered j) (hBc j) (hγ j)]
    with ω hM
  exact proceeds_eq κ (continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦ hM j))
    (hv.variation ω) (hv.rightContinuous ω) (hv.start ω) (hv.finish ω)

/-- **Every schedule has the same expected proceeds**, `q c - κ q² / 2`. -/
theorem integral_proceeds (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hE : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hv : IsSchedule ℱ T q v) (κ : ℝ) :
    ∫ ω, proceeds κ q (fun s ↦ c + ∑ j, localItoMod (hB.filtered j) (hγ j) s ω)
      (hv.variation ω) T ∂P = q * c - κ * q ^ 2 / 2 := by
  obtain ⟨w, hw, h⟩ := exists_isItoProcess_proceeds hB (c := c) hBc hγ hE hv κ
  have hw2 := memLp_itoProcess hB hBc hw.integrand hw.energy hw.drift.measurable
    hw.drift.lintegral_sq_lt_top le_rfl (hw.eq T le_rfl)
  rw [integral_congr_ae h, integral_sub (hw2.integrable one_le_two) (integrable_const _),
    hw.integral_eq hBc le_rfl]
  simp

/-- **The schedule sets the variance** of the proceeds: the inventory, squared, weights the variance
rate of the price. -/
theorem variance_proceeds (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hE : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hv : IsSchedule ℱ T q v) (κ : ℝ) :
    Var[fun ω ↦ proceeds κ q (fun s ↦ c + ∑ j, localItoMod (hB.filtered j) (hγ j) s ω)
      (hv.variation ω) T; P]
      = ∫ s in Ioc 0 T, ∫ ω, ∑ j, (v s ω * γ j s ω) ^ 2 ∂P ∂timeMeasure := by
  obtain ⟨w, hw, h⟩ := exists_isItoProcess_proceeds hB (c := c) hBc hγ hE hv κ
  have hw2 := memLp_itoProcess hB hBc hw.integrand hw.energy hw.drift.measurable
    hw.drift.lintegral_sq_lt_top le_rfl (hw.eq T le_rfl)
  rw [variance_congr h, variance_sub_const hw2.aestronglyMeasurable, variance_eq_sub hw2]
  simp only [Pi.pow_apply]
  rw [hw.integral_sq hBc le_rfl, hw.integral_eq hBc le_rfl]
  simp only [mul_zero, zero_add, integral_zero, add_zero, add_sub_cancel_left]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_ae_leftLim_eq (P := P) hv.adapted hv.variation hv.rightContinuous] with s hs
  refine integral_congr_ae ?_
  filter_upwards [hs] with ω hω
  simp only [hω]

/-! ### One block, constant volatilities -/

/-- Sell everything in one block at time `τ`. -/
noncomputable def block (q : ℝ) (τ s : ℝ≥0) : ℝ := if s < τ then q else 0

lemma abs_block_le (hq : 0 ≤ q) (τ s : ℝ≥0) : |block q τ s| ≤ q := by
  simp only [block]
  split_ifs
  exacts [(abs_of_nonneg hq).le, by simpa using hq]

/-- One block at a time `τ` in `(0, T]` is a schedule. -/
lemma isSchedule_block (ℱ : Filtration ℝ≥0 mΩ) {τ : ℝ≥0} (hτ : 0 < τ) (hτT : τ ≤ T) (hq : 0 ≤ q) :
    IsSchedule ℱ T q fun s _ ↦ block q τ s where
  adapted _ := measurable_const
  rightContinuous _ s := by
    refine (continuousWithinAt_const (b := block q τ s)).congr_of_eventuallyEq ?_ rfl
    rcases lt_or_ge s τ with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr
      simp [block, h, mem_Iio.1 hr]
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simp [block, h.not_gt, (h.trans hr).not_gt]
  variation _ := by
    have hm : Monotone fun s ↦ -block q τ s := fun r s hrs ↦ by
      simp only [block]
      split_ifs with h₁ h₂
      exacts [le_rfl, by simpa using hq, absurd (hrs.trans_lt ‹_›) h₁, le_rfl]
    have h := (LipschitzWith.id (α := ℝ)).neg.comp_boundedVariationOn
      ((hm.monotoneOn univ).boundedVariationOn (C := q) fun s _ ↦ by
        rw [abs_neg]
        exact abs_block_le hq τ s)
    exact (funext fun s ↦ neg_neg (block q τ s)) ▸ h
  bounded := ⟨q, fun s _ ↦ abs_block_le hq τ s⟩
  start _ := by simp [block, hτ]
  finish _ := by simp [block, hτT.not_gt]

/-- **The risk of a block** grows with the time it waits: with constant volatilities `σⱼ` the
variance of the proceeds of selling `q ≥ 0` shares is `q² τ ∑ⱼ σⱼ²`. -/
theorem variance_proceeds_block (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (σ : J → ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτT : τ ≤ T) (hq : 0 ≤ q) (κ : ℝ) :
    have hσ (j : J) : PathwiseSquareIntegrable ℱ T fun _ _ ↦ σ j :=
      .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
    Var[fun ω ↦ proceeds κ q (fun s ↦ c + ∑ j, localItoMod (hB.filtered j) (hσ j) s ω)
      ((isSchedule_block ℱ hτ hτT hq).variation ω) T; P] = q ^ 2 * τ * ∑ j, σ j ^ 2 := by
  intro hσ
  have hE (j : J) : ∫⁻ _, ∫⁻ _ in Ioc 0 T, ENNReal.ofReal (σ j ^ 2) ∂timeMeasure ∂P < ∞ := by
    simp [ItoIntegralL2.timeMeasure_Ioc, ENNReal.mul_lt_top]
  rw [variance_proceeds hB hBc hσ hE (isSchedule_block ℱ hτ hτT hq) κ]
  have h (s : ℝ≥0) : ∫ _, ∑ j, (block q τ s * σ j) ^ 2 ∂P
      = (Iio τ).indicator (fun _ ↦ q ^ 2 * ∑ j, σ j ^ 2) s := by
    by_cases hs : s < τ <;> simp [block, hs, mul_pow, Finset.mul_sum]
  have : NullSingletonClass timeMeasure := ⟨ItoIntegralL2.timeMeasure_singleton⟩
  have hS : Ioc 0 T ∩ Iio τ = Ioo 0 τ := by
    ext s
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hτT⟩, h.2⟩⟩
  simp only [h]
  rw [setIntegral_indicator measurableSet_Iio, hS, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_const, measureReal_def, ItoIntegralL2.timeMeasure_Ioc,
    NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal τ.coe_nonneg, smul_eq_mul]
  ring

/-- **Figures.** 100,000 shares at 50, with an impact of one cent per thousand shares: every
schedule expects 4,950,000, that is 50,000 less than the value at the first price. -/
theorem integral_proceeds_figures (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hE : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hv : IsSchedule ℱ T 100000 v) :
    ∫ ω, proceeds 0.00001 100000 (fun s ↦ 50 + ∑ j, localItoMod (hB.filtered j) (hγ j) s ω)
      (hv.variation ω) T ∂P = 4950000 := by
  rw [integral_proceeds hB hBc hγ hE hv]
  norm_num

end MathFinLibExamples.BlockTradeExecution
