/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A one-into-four payer swaption in Hull–White

A one-year option on a four-year annual payer swap at 5 %, in the Hull–White model with
mean reversion `κ = 0.1`, volatility `σ = 1 %`, initial short rate `3 %` and constant forcing
`θ ≡ 0.004` (long-run level `4 %`), driven by a Brownian motion on a given probability space read as
the pricing measure. The four bonds are the model's own conditional expectations, so nothing is
assumed about them.

Jamshidian's decomposition turns the swaption into four bond puts with coupons `5, 5, 5, 105 %`,
struck at the bond prices at one critical short rate. It follows that the fourth put is struck
below `20/21`, and, bounding each put, that the swaption is worth at most the one-year zero-coupon
bond and at least the value of the forward swap.

## Main results

* `critical_rate`: exactly one short rate puts the coupon bond at par.
* `swaption_eq_four_puts`: the swaption is the four coupon-weighted bond puts.
* `last_strike_lt`: the strike of the last put is below `20/21`.
* `forward_swap_le_swaption`, `swaption_le_one_year_bond`: the two bounds.

## References

* [Jamshidian, *An exact bond option formula*][Jamshidian1989]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3

## Tags

swaption, Jamshidian decomposition, Hull–White model, bond option, MSC 91G30, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.OneIntoFourSwaption

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The four-year annual coupons at 5 %: `5, 5, 5, 105 %`. -/
noncomputable abbrev coupon (i : ℕ) : ℝ := swaptionCoupon 4 1 (1 / 20) i

/-- The strike of the `i`-th put: the price of the bond maturing at `i + 1` at the short rate
`r`. -/
noncomputable abbrev strike (i : ℕ) (r : ℝ) : ℝ :=
  hullWhiteBondOfRate (fun _ ↦ 1 / 250) (1 / 10) (1 / 100) 1 ((i : ℝ≥0) + 1) r

/-- The stochastic discount factor of the model. -/
noncomputable abbrev discount (hB : IsPreBrownianReal B μ) : ℝ≥0 → Ω → ℝ :=
  shortRateDiscount (HullWhite.integratedRate hB (fun _ ↦ 1 / 250) (1 / 10) (1 / 100) (3 / 100)
    (by norm_num))

/-- The observed bonds: underlying `i` at time `t` is the price at `t` of the bond maturing at
`i + 1`. -/
noncomputable abbrev bonds (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) (i : ℕ)
    (t : ℝ≥0) : Ω → ℝ :=
  bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable) (discount hB) t
    ((i : ℝ≥0) + 1)

/-- The one-into-four payer swaption at 5 %. -/
noncomputable abbrev swaption : Contract ℕ := payerSwaption id 1 4 1 (1 / 20)

/-- The `i`-th bond put of the decomposition. -/
noncomputable abbrev put (i : ℕ) (r : ℝ) : Contract ℕ := bondPut i 1 (strike i r)

/-- **There is exactly one critical short rate**, at which the 5 % coupon bond is at par at the
expiry. -/
theorem critical_rate : ∃! r : ℝ, ∑ i ∈ Finset.Icc 1 4, coupon i * strike i r = 1 :=
  existsUnique_swaption_root_hullWhite _ (by norm_num) _ (by norm_num)
    (fun _ hi ↦ lt_add_of_pos_left 1 (Nat.cast_pos.2 (Finset.mem_Icc.1 hi).1))
    (by norm_num)

/-- **The swaption is four bond puts**, `5 %` of each of the first three and `105 %` of the last. -/
theorem swaption_eq_four_puts (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) {r : ℝ}
    (hr : ∑ i ∈ Finset.Icc 1 4, coupon i * strike i r = 1) :
    swaption.value μ (discount hB) (bonds hB hBm)
      = ∑ i ∈ Finset.Icc 1 4, coupon i * (put i r).value μ (discount hB) (bonds hB hBm) :=
  value_payerSwaption_hullWhite hB hBm continuous_const _ _ _ (by norm_num) (by norm_num)
    (fun _ hi ↦ lt_add_of_pos_left 1 (Nat.cast_pos.2 (Finset.mem_Icc.1 hi).1))
    (fun _ _ ↦ ae_of_all _ fun _ ↦ rfl) (by norm_num) hr

/-- **The last strike is below `20/21`**: the last coupon payment alone cannot exceed par. -/
theorem last_strike_lt {r : ℝ} (hr : ∑ i ∈ Finset.Icc 1 4, coupon i * strike i r = 1) :
    strike 4 r < 20 / 21 := by
  have hpos (i : ℕ) : 0 < strike i r := hullWhiteBondOfRate_pos _ _ _ _ _ _
  simp only [coupon, sum_swaptionCoupon_mul (show 1 ≤ 4 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 3 + 1 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 2 + 1 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num), Finset.Icc_self,
    Finset.sum_singleton] at hr
  norm_num at hr
  linarith [hpos 1, hpos 2, hpos 3]

private lemma hasBondPrice (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) (i : ℕ) :
    HasBondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable) (discount hB)
      (bonds hB hBm) i 1 ((i : ℝ≥0) + 1) :=
  ⟨fun _ ↦ Real.exp_pos _, integrable_shortRateDiscount_hullWhite hB _ _ _ _ _ _,
    ae_of_all _ fun _ ↦ rfl⟩

/-- Each put of the decomposition lies between the forward value `X P(0,1) − P(0,i+1)` and the
discounted strike `X P(0,1)`. -/
private lemma put_bounds (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 4) (r : ℝ) :
    strike i r * zeroCurve μ (discount hB) 1 - zeroCurve μ (discount hB) ((i : ℝ≥0) + 1)
        ≤ (put i r).value μ (discount hB) (bonds hB hBm)
      ∧ (put i r).value μ (discount hB) (bonds hB hBm)
        ≤ strike i r * zeroCurve μ (discount hB) 1 := by
  have h := hasBondPrice hB hBm i
  have hD : Integrable (discount hB 1) μ := integrable_shortRateDiscount_hullWhite hB _ _ _ _ _ _
  have hX : ∀ᵐ ω ∂μ, 0 ≤ bonds hB hBm i 1 ω :=
    (bondPrice_hullWhite hB hBm continuous_const (1 / 10) (1 / 100) (3 / 100) (by norm_num)
      (lt_add_of_pos_left 1 (Nat.cast_pos.2 (Finset.mem_Icc.1 hi).1)).le).mono fun ω hω ↦ by
        rw [bonds, hω]
        exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hk : 0 ≤ strike i r := (hullWhiteBondOfRate_pos _ _ _ _ _ _).le
  have hput : (put i r).value μ (discount hB) (bonds hB hBm)
      = ∫ ω, discount hB 1 ω * max (strike i r - bonds hB hBm i 1 ω) 0 ∂μ := by
    simp [bondPut, Contract.value_pay, Payoff.eval, scenarioAt]
  have hint : Integrable (fun ω ↦ discount hB 1 ω * max (strike i r - bonds hB hBm i 1 ω) 0) μ := by
    have hm : AEStronglyMeasurable (bonds hB hBm i 1) μ :=
      ((stronglyMeasurable_condExp.mono (Filtration.le _ _)).aestronglyMeasurable.aemeasurable.div
        hD.aemeasurable).aestronglyMeasurable
    refine hD.mul_bdd (c := strike i r)
      ((aestronglyMeasurable_const.sub hm).sup aestronglyMeasurable_const)
      (hX.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hω) hk
  have hZ : zeroCurve μ (discount hB) 1 = ∫ ω, discount hB 1 ω ∂μ := rfl
  rw [hput, hZ, ← h.integral_discount, ← integral_const_mul]
  constructor
  · rw [← integral_sub (hD.const_mul _) h.integrable_discount_mul]
    refine integral_mono ((hD.const_mul _).sub h.integrable_discount_mul) hint fun ω ↦ ?_
    calc strike i r * discount hB 1 ω - discount hB 1 ω * bonds hB hBm i 1 ω
        = discount hB 1 ω * (strike i r - bonds hB hBm i 1 ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  · refine integral_mono_ae hint (hD.const_mul _) (hX.mono fun ω hω ↦ ?_)
    calc discount hB 1 ω * max (strike i r - bonds hB hBm i 1 ω) 0
        ≤ discount hB 1 ω * strike i r :=
          mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hω) hk) (Real.exp_pos _).le
      _ = strike i r * discount hB 1 ω := mul_comm _ _

/-- **The swaption is worth at least the forward swap**: the value at `0` of receiving the floating
leg and paying 5 % from year one, `P(0,1) − ∑ cᵢ P(0, i+1)`. -/
theorem forward_swap_le_swaption (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) :
    zeroCurve μ (discount hB) 1
        - ∑ i ∈ Finset.Icc 1 4, coupon i * zeroCurve μ (discount hB) ((i : ℝ≥0) + 1)
      ≤ swaption.value μ (discount hB) (bonds hB hBm) := by
  obtain ⟨r, hr, -⟩ := critical_rate
  have e : zeroCurve μ (discount hB) 1
        - ∑ i ∈ Finset.Icc 1 4, coupon i * zeroCurve μ (discount hB) ((i : ℝ≥0) + 1)
      = ∑ i ∈ Finset.Icc 1 4, coupon i * (strike i r * zeroCurve μ (discount hB) 1
          - zeroCurve μ (discount hB) ((i : ℝ≥0) + 1)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, hr, one_mul]
  rw [e, swaption_eq_four_puts hB hBm hr]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (put_bounds hB hBm hi r).1
    (swaptionCoupon_nonneg (by norm_num) _ _)

/-- **The swaption is worth at most the one-year zero-coupon bond**: the four discounted strikes,
weighted by the coupons, add up to it. -/
theorem swaption_le_one_year_bond (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s)) :
    swaption.value μ (discount hB) (bonds hB hBm) ≤ zeroCurve μ (discount hB) 1 := by
  obtain ⟨r, hr, -⟩ := critical_rate
  have e : zeroCurve μ (discount hB) 1
      = ∑ i ∈ Finset.Icc 1 4, coupon i * (strike i r * zeroCurve μ (discount hB) 1) := by
    simp only [← mul_assoc, ← Finset.sum_mul, hr, one_mul]
  rw [swaption_eq_four_puts hB hBm hr]
  conv_rhs => rw [e]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (put_bounds hB hBm hi r).2
    (swaptionCoupon_nonneg (by norm_num) _ _)

end MathFinLib.Examples.OneIntoFourSwaption
