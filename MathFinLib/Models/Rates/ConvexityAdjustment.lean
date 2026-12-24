/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.CMSContract
public import MathFinLib.Models.Rates.Jamshidian
public import MathFinLib.Models.Rates.MacaulayModified
public import MathFinLib.Probability.Analysis.AffineMinorant

/-!
# The bond yield under the forward measure, and the cash-settled swaption

Two contracts whose payoff is a nonlinear function of the curve at the fixing date `T₀`.

**The bond yield.** Let a zero-coupon bond with `n` periods left have the price `P` at `T₀`. Its
yield per period is `y(P) = P^(-1/n) - 1` (`discYield`), a convex function of the price. Under the
`T₀`-forward measure the mean of the price is the forward price `P(0, T₁)/P(0, T₀)`, so the mean of
the yield is at least the forward yield (`HasBondPrice.discYield_forward_le_integral`), and a
contract that pays the yield at `T₀` is worth at least the discounted forward yield
(`HasBondPrice.discYield_forward_le_value`). The bond price only has to be positive, and the
discounted yield integrable: no model of the short rate is assumed.

**Cash settlement.** A physically settled payer swaption pays `A(T₀) (S - K)⁺`, with the annuity
`A(T₀) = δ ∑ᵢ P(T₀, Tᵢ)`. The cash-settled one replaces the annuity by a function of the swap rate
alone, `annCash n δ S = δ ∑ᵢ (1 + δ S)^(-i)`, the annuity of a flat curve at the rate `S`. Both
annuities turn the swap rate into the discount lost up to the last date,

  `S · A(T₀) = 1 - P(T₀, Tₙ)`,   `S · annCash n δ S = 1 - (1 + δ S)^(-n)`,

so for `S > 0` the cash annuity is at most the bond annuity exactly if `P(T₀, Tₙ) ≤ (1 + δ S)^(-n)`.
In other words, exactly if the yield per period of the last bond is at least the swap rate per
period, `δ S`. Hence for `K ≥ 0`:

* if the yield of the last bond is at least the swap rate whenever the option is exercised, the
  cash-settled swaption is worth at most the physically settled one
  (`SwapModel.value_cashSettledPayerSwaption_le`);
* if it is at most the swap rate whenever the option is exercised, the cash-settled swaption is
  worth at least the physically settled one (`SwapModel.le_value_cashSettledPayerSwaption`).

[BagariaFIDP] asks the reader to show that the cash-settled swaption struck at the forward is worth
less, because `annCash` decreases in the rate. This needs a condition on the curve:
`MathFinLibExamples/Applications/CashOrPhysicalSettlement.lean` has a swaption struck at the forward
for which cash settlement is worth strictly more (`physical_lt_cash_at_forward`).

## Main definitions

* `discYield`: the yield per period of an `n`-period zero-coupon bond.
* `annCash`: the annuity of a flat curve at the swap rate.
* `cashSettledPayerSwaption`: the contract which pays `annCash n δ S · (S - K)⁺` at `T₀`.

## Main results

* `zcbPriceDisc_discYield`: discounting at the yield gives back the price.
* `le_discYield_iff`, `discYield_le_iff`: bounds on the yield as bounds on the price.
* `discYield_convexOn`: the yield is convex in the price.
* `mul_annCash`: `s · annCash n δ s = 1 - (1 + δ s)^(-n)`.
* `HasBondPrice.discYield_forward_le_integral`, `HasBondPrice.discYield_forward_le_value`: the
  forward yield is at most the forward-measure mean of the yield.
* `SwapModel.value_cashSettledPayerSwaption`: the value as an annuity-measure expectation, in which
  the ratio `annCash n δ S / A(T₀)` remains.
* `SwapModel.value_cashSettledPayerSwaption_le`, `SwapModel.le_value_cashSettledPayerSwaption`: the
  comparison with the physically settled swaption, in both directions.

## What is not proved

Any size of the yield adjustment or of the difference between the two swaptions, and the growth of
that difference with the volatility.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*, 11th edition, lecture
  slides][HullOFOD11eSlides], ch. 30, slides 2–4
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §15.4
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

convexity adjustment, forward measure, bond yield, cash-settled swaption, annuity measure,
Jensen's inequality, MSC 91G30, MSC 91G20, JEL G13, JEL E43
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The yield of a zero-coupon bond -/

/-- The **yield per period** of a zero-coupon bond with `n` periods left and price `x`, compounded
once per period: `x^(-1/n) - 1`. It is a yield for `0 < n` and `0 < x`
(`zcbPriceDisc_discYield`). -/
noncomputable def discYield (n : ℕ) (x : ℝ) : ℝ := x ^ (-(n : ℝ)⁻¹) - 1

private lemma one_add_discYield_pow {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    (1 + discYield n x) ^ n = x⁻¹ := by
  rw [discYield, add_sub_cancel, Real.rpow_neg hx.le, inv_pow, Real.rpow_inv_natCast_pow hx.le hn]

private lemma one_add_discYield_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < 1 + discYield n x := by
  rw [discYield, add_sub_cancel]
  exact Real.rpow_pos_of_pos hx _

/-- **The yield reprices the bond**: discounting one unit for `n` periods at the yield gives back
the price. -/
theorem zcbPriceDisc_discYield {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    zcbPriceDisc (discYield n x) n = x := by
  rw [zcbPriceDisc_eq, one_add_discYield_pow hn hx, inv_inv]

/-- The yield is at least `y` exactly if the price is at most the price at the yield `y`. -/
theorem le_discYield_iff {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < 1 + y) :
    y ≤ discYield n x ↔ x ≤ zcbPriceDisc y n := by
  rw [← add_le_add_iff_left 1, ← pow_le_pow_iff_left₀ hy.le (one_add_discYield_pos n hx).le hn,
    one_add_discYield_pow hn hx, le_inv_comm₀ (pow_pos hy n) hx, zcbPriceDisc_eq]

/-- The yield is at most `y` exactly if the price is at least the price at the yield `y`. -/
theorem discYield_le_iff {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < 1 + y) :
    discYield n x ≤ y ↔ zcbPriceDisc y n ≤ x := by
  rw [← add_le_add_iff_left 1, ← pow_le_pow_iff_left₀ (one_add_discYield_pos n hx).le hy.le hn,
    one_add_discYield_pow hn hx, inv_le_comm₀ hx (pow_pos hy n), zcbPriceDisc_eq]

/-- **The yield is convex in the price**: `x^(-1/n)` is the exponential of the convex function
`-(log x)/n`. -/
theorem discYield_convexOn (n : ℕ) : ConvexOn ℝ (Set.Ioi 0) (discYield n) := by
  have h : ConvexOn ℝ (Set.Ioi 0) fun x ↦ (n : ℝ)⁻¹ • (-Real.log x) :=
    strictConcaveOn_log_Ioi.concaveOn.neg.smul (by positivity)
  have e {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
      discYield n x = Real.exp ((n : ℝ)⁻¹ • (-Real.log x)) - 1 := by
    rw [discYield, Real.rpow_def_of_pos hx, smul_eq_mul]
    ring_nf
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := (Real.exp_le_exp.2 (h.2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  rw [e (h.1 hx hy ha hb hab), e hx, e hy]
  simp only [smul_eq_mul] at h1 ⊢
  linarith

/-! ### The mean yield under the forward measure -/

section BondYield

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
  {X : ι → ℝ≥0 → Ω → ℝ} {b c : ι} {T₀ T₁ : ℝ≥0}

omit [IsProbabilityMeasure Q] in
/-- A payoff is integrable under the forward measure if its discounted value is integrable. -/
private lemma integrable_forwardMeasure {D₀ Y : Ω → ℝ} (hD : ∀ ω, 0 < D₀ ω) (hDm : Measurable D₀)
    (hY : Integrable (fun ω ↦ D₀ ω * Y ω) Q) :
    Integrable Y (forwardMeasure Q fun ω ↦ 1 / D₀ ω) := by
  have hZ : 0 ≤ ∫ v, D₀ v ∂Q := integral_nonneg fun ω ↦ (hD ω).le
  simp only [forwardMeasure_eq_withDensity, one_div_one_div]
  rw [integrable_withDensity_iff_integrable_smul' (hDm.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hY.div_const (∫ v, D₀ v ∂Q)).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (hD ω).le hZ), smul_eq_mul]
  ring

/-- **The forward yield is at most the mean yield.** Let `b` carry the price at `T₀` of the bond
with maturity `T₁`, let it be positive, and let the discounted yield be integrable. Then the yield
at the forward price `P(0, T₁)/P(0, T₀)` is at most the mean of the yield under the `T₀`-forward
measure. The forward price is the mean of the price (`HasBondPrice.integral_bond_forward`), and the
yield is convex. The term `discYield n` is a yield for `n ≥ 1`. -/
theorem HasBondPrice.discYield_forward_le_integral (h : HasBondPrice Q 𝓕 D X b T₀ T₁)
    (hDm : Measurable (D T₀)) (hD : Integrable (D T₀) Q) (hpos : ∀ᵐ ω ∂Q, 0 < X b T₀ ω) (n : ℕ)
    (hy : Integrable (fun ω ↦ D T₀ ω * discYield n (X b T₀ ω)) Q) :
    discYield n (zeroCurve Q D T₁ / zeroCurve Q D T₀)
      ≤ ∫ ω, discYield n (X b T₀ ω) ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω) := by
  have := forwardMeasure_isProbabilityMeasure (Q := Q) (fun ω ↦ one_div_pos.2 (h.D_pos ω))
    (by simpa using hD)
  have hX := integrable_forwardMeasure h.D_pos hDm h.integrable_discount_mul
  have hpos' : ∀ᵐ ω ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω), 0 < X b T₀ ω :=
    (withDensity_absolutelyContinuous _ _).ae_le hpos
  have hm := h.integral_bond_forward hDm hD
  have hF : 0 < zeroCurve Q D T₁ / zeroCurve Q D T₀ := by
    rw [← hm]
    refine (integral_nonneg_of_ae (hpos'.mono fun _ ↦ le_of_lt)).lt_of_ne' fun h0 ↦ ?_
    obtain ⟨ω, h1, h2⟩ := (hpos'.and
      ((integral_eq_zero_iff_of_nonneg_ae (hpos'.mono fun _ ↦ le_of_lt) hX).1 h0)).exists
    exact h1.ne' h2
  have hd : HasDerivAt (discYield n) _ (zeroCurve Q D T₁ / zeroCurve Q D T₀) :=
    (Real.hasDerivAt_rpow_const (Or.inl hF.ne')).sub_const 1
  exact le_integral_of_affine_le hX hm (integrable_forwardMeasure h.D_pos hDm hy) <|
    hpos'.mono fun ω hω ↦ (discYield_convexOn n).add_deriv_mul_sub_le hF hω hd

/-- **A contract which pays the bond yield is worth at least the discounted forward yield.** Let
`c` carry the yield of the bond `b` at `T₀`. The contract which pays it at `T₀` is worth at least
`P(0, T₀)` times the yield at the forward price of the bond. -/
theorem HasBondPrice.discYield_forward_le_value (h : HasBondPrice Q 𝓕 D X b T₀ T₁)
    (hDm : Measurable (D T₀)) (hD : Integrable (D T₀) Q) (hpos : ∀ᵐ ω ∂Q, 0 < X b T₀ ω) {n : ℕ}
    (hc : X c T₀ =ᵐ[Q] fun ω ↦ discYield n (X b T₀ ω))
    (hy : Integrable (fun ω ↦ D T₀ ω * discYield n (X b T₀ ω)) Q) :
    zeroCurve Q D T₀ * discYield n (zeroCurve Q D T₁ / zeroCurve Q D T₀)
      ≤ (Contract.pay T₀ (.obs c T₀)).value Q D X := by
  obtain ⟨hZ, key⟩ := integral_discount_mul_eq_forward h.D_pos hDm hD
    fun ω ↦ discYield n (X b T₀ ω)
  have e : (Contract.pay T₀ (.obs c T₀)).value Q D X
      = ∫ ω, D T₀ ω * discYield n (X b T₀ ω) ∂Q := by
    rw [Contract.value_pay]
    exact integral_congr_ae (hc.mono fun ω hω ↦ congrArg (D T₀ ω * ·) hω)
  rw [e, ← key]
  exact mul_le_mul_of_nonneg_left (h.discYield_forward_le_integral hDm hD hpos n hy) hZ.le

end BondYield

/-! ### The cash annuity -/

/-- The **cash annuity** at the swap rate `s`: the annuity `δ ∑ᵢ₌₁ⁿ (1 + δ s)^(-i)` of a flat curve
with the rate `s`. It is a function of the swap rate alone. It is an annuity for `0 < 1 + δ s`. -/
noncomputable def annCash (n : ℕ) (δ s : ℝ) : ℝ :=
  annuity δ (zcbPriceDisc (δ * s)) (Finset.Icc 1 n)

/-- The swap rate times the cash annuity is the discount lost over `n` periods at that rate:
`s` is the par swap rate of the flat curve. -/
theorem mul_annCash (n : ℕ) {δ s : ℝ} (h : 1 + δ * s ≠ 0) :
    s * annCash n δ s = 1 - zcbPriceDisc (δ * s) n := by
  simp only [annCash, annuity, zcbPriceDisc_eq]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, mul_add, ih]
    field_simp
    ring

private lemma annCash_nonneg (n : ℕ) {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) : 0 ≤ annCash n δ s :=
  mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ by rw [zcbPriceDisc_eq]; positivity)

private lemma measurable_annCash (n : ℕ) (δ : ℝ) : Measurable (annCash n δ) := by
  unfold annCash annuity
  simp only [zcbPriceDisc_eq]
  fun_prop

/-! ### Cash settlement against physical settlement -/

/-- A **cash-settled payer swaption**: pays `annCash n δ S · (S - K)⁺` at `T₀`. The underlying `σ`
carries the swap rate `S`. The payoff language has no division, so the cash annuity is observed too,
on the underlying `η`. -/
noncomputable def cashSettledPayerSwaption (σ η : ι) (T₀ : ℝ≥0) (K : ℝ) : Contract ι :=
  .pay T₀ (.mul (.obs η T₀) (.call (.obs σ T₀) K))

namespace SwapModel

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
  {X : ι → ℝ≥0 → Ω → ℝ} {σ η : ι} {b : ℕ → ι} {T : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}

omit [IsProbabilityMeasure Q] in
private lemma value_cash (hη : X η (T 0) =ᵐ[Q] fun ω ↦ annCash n δ (X σ (T 0) ω)) (K : ℝ) :
    (cashSettledPayerSwaption σ η (T 0) K).value Q D X
      = ∫ ω, D (T 0) ω * (annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0) ∂Q := by
  rw [cashSettledPayerSwaption, Contract.value_pay]
  refine integral_congr_ae (hη.mono fun ω hω ↦ ?_)
  simp only [Payoff.eval, scenarioAt, hω]

/-- **The cash-settled swaption under the annuity measure**: it is worth
`A(0) · 𝔼^A[annCash n δ S · (S - K)⁺ / A(T₀)]`. For the physically settled swaption
(`value_payerSwaption`) the annuity cancels. Here the ratio of the two annuities remains. The
identity is between values when `K ≥ 0` or the discounted payoff is integrable. -/
theorem value_cashSettledPayerSwaption (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hη : X η (T 0) =ᵐ[Q] fun ω ↦ annCash n δ (X σ (T 0) ω)) (K : ℝ) :
    (cashSettledPayerSwaption σ η (T 0) K).value Q D X
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
        * ∫ ω, annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
            / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
          ∂(swapAnnuityMeasure Q D X b T n δ) := by
  rw [value_cash hη, h.annuity0_mul_integral fun ω ↦ annCash n δ (X σ (T 0) ω)
    * max (X σ (T 0) ω - K) 0 / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω]
  simp only [div_mul_cancel₀ _ (h.annuity_pos _).ne']

omit [IsProbabilityMeasure Q] in
/-- `S · A(T₀) = 1 - P(T₀, Tₙ)`. -/
private lemma rate_mul_annuity (h : SwapModel Q 𝓕 D X σ b T n δ) :
    ∀ᵐ ω ∂Q, X σ (T 0) ω * CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
      = 1 - X (b n) (T 0) ω := by
  filter_upwards [h.rate_eq] with ω hω
  rw [hω, parSwapRate, div_mul_cancel₀ _ (h.annuity_pos ω).ne']

/-- **Cash settlement is worth at most physical settlement when the last bond yields at least the
swap rate.** Suppose that, whenever the swap rate `S` at `T₀` is above the strike `K ≥ 0`, the
yield per period of the bond with maturity `Tₙ` is at least `δ S`. Then the cash-settled payer
swaption is worth at most the physically settled one. -/
theorem value_cashSettledPayerSwaption_le (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hη : X η (T 0) =ᵐ[Q] fun ω ↦ annCash n δ (X σ (T 0) ω)) {K : ℝ} (hK : 0 ≤ K)
    (hcurve : ∀ᵐ ω ∂Q, K < X σ (T 0) ω → δ * X σ (T 0) ω ≤ discYield n (X (b n) (T 0) ω)) :
    (cashSettledPayerSwaption σ η (T 0) K).value Q D X
      ≤ (payerSwaption b (T 0) n δ K).value Q D X := by
  have hn : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨h.n_pos, le_rfl⟩
  rw [value_cash hη, value_payerSwaption h, h.annuity0_mul_integral]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_) ?_ ?_
  · refine mul_nonneg (h.D_pos ω).le ?_
    rcases le_total (X σ (T 0) ω) K with hS | hS
    · simp [max_eq_right (sub_nonpos.2 hS)]
    · exact mul_nonneg (annCash_nonneg n h.δ_pos.le (hK.trans hS)) (le_max_right _ _)
  · refine (((h.integrable_D0.sub (h.hasBondPrice n hn).integrable_discount_mul).sub
      (h.integrable_annuity_mul.const_mul K)).pos_part).congr ?_
    filter_upwards [h.rate_mul_annuity] with ω hω
    have hD := (h.D_pos ω).le
    have hA := (h.annuity_pos ω).le
    simp only [Pi.sub_apply]
    rw [max_mul_of_nonneg _ _ hA, mul_max_of_nonneg _ _ hD, sub_mul, hω, zero_mul, mul_zero]
    congr 1
    ring
  · filter_upwards [h.rate_mul_annuity, hcurve] with ω hω hc
    refine mul_le_mul_of_nonneg_left ?_ (h.D_pos ω).le
    rcases le_or_gt (X σ (T 0) ω) K with hS | hS
    · simp [max_eq_right (sub_nonpos.2 hS)]
    have hS0 := hK.trans_lt hS
    have h1 : 0 < 1 + δ * X σ (T 0) ω := by have := h.δ_pos; positivity
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ hS0) (le_max_right _ _)
    rw [mul_annCash n h1.ne', hω]
    exact sub_le_sub_left ((le_discYield_iff h.n_pos.ne' (h.bond_pos ω n hn) h1).1 (hc hS)) 1

/-- **Cash settlement is worth at least physical settlement when the last bond yields at most the
swap rate.** Suppose that, whenever the swap rate `S` at `T₀` is above the strike `K ≥ 0`, the
yield per period of the bond with maturity `Tₙ` is at most `δ S`. Then the cash-settled payer
swaption is worth at least the physically settled one. -/
theorem le_value_cashSettledPayerSwaption (h : SwapModel Q 𝓕 D X σ b T n δ)
    (hη : X η (T 0) =ᵐ[Q] fun ω ↦ annCash n δ (X σ (T 0) ω)) {K : ℝ} (hK : 0 ≤ K)
    (hcurve : ∀ᵐ ω ∂Q, K < X σ (T 0) ω → discYield n (X (b n) (T 0) ω) ≤ δ * X σ (T 0) ω) :
    (payerSwaption b (T 0) n δ K).value Q D X
      ≤ (cashSettledPayerSwaption σ η (T 0) K).value Q D X := by
  have hn : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨h.n_pos, le_rfl⟩
  have hSm : AEMeasurable (X σ (T 0)) Q := by
    refine AEMeasurable.congr (Measurable.aemeasurable ?_) h.rate_eq.symm
    exact (measurable_const.sub (h.bond_meas n hn)).div h.annuity_meas
  rw [value_cash hη, value_payerSwaption h, h.annuity0_mul_integral]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ mul_nonneg (h.D_pos ω).le
    (mul_nonneg (le_max_right _ _) (h.annuity_pos ω).le)) ?_ ?_
  · have hm := ((measurable_annCash n δ).comp_aemeasurable hSm).mul
      ((hSm.sub_const K).max (aemeasurable_const (b := (0 : ℝ))))
    refine h.integrable_D0.mono' (h.D_meas.aemeasurable.mul hm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hD := h.D_pos ω
    rcases le_or_gt (X σ (T 0) ω) K with hS | hS
    · simp [max_eq_right (sub_nonpos.2 hS), hD.le]
    have hS0 := hK.trans_lt hS
    have h1 : 0 < 1 + δ * X σ (T 0) ω := by have := h.δ_pos; positivity
    have hA := annCash_nonneg n h.δ_pos.le hS0.le
    rw [max_eq_left (sub_nonneg.2 hS.le), Real.norm_of_nonneg
      (mul_nonneg hD.le (mul_nonneg hA (sub_nonneg.2 hS.le)))]
    refine mul_le_of_le_one_right hD.le ?_
    calc annCash n δ (X σ (T 0) ω) * (X σ (T 0) ω - K)
        ≤ annCash n δ (X σ (T 0) ω) * X σ (T 0) ω :=
          mul_le_mul_of_nonneg_left (sub_le_self _ hK) hA
      _ = 1 - ((1 + δ * X σ (T 0) ω) ^ n)⁻¹ := by
          rw [mul_comm, mul_annCash n h1.ne', zcbPriceDisc_eq]
      _ ≤ 1 := sub_le_self _ (by positivity)
  · filter_upwards [h.rate_mul_annuity, hcurve] with ω hω hc
    refine mul_le_mul_of_nonneg_left ?_ (h.D_pos ω).le
    rcases le_or_gt (X σ (T 0) ω) K with hS | hS
    · simp [max_eq_right (sub_nonpos.2 hS)]
    have hS0 := hK.trans_lt hS
    have h1 : 0 < 1 + δ * X σ (T 0) ω := by have := h.δ_pos; positivity
    rw [mul_comm (annCash n δ _)]
    refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ hS0) (le_max_right _ _)
    rw [mul_annCash n h1.ne', hω]
    exact sub_le_sub_left ((discYield_le_iff h.n_pos.ne' (h.bond_pos ω n hn) h1).1 (hc hS)) 1

end SwapModel

end MathFinLib.Contracts
