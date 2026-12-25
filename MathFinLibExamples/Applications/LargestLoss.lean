/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The largest loss of a position without a credit limit

A trader holds a self-financing portfolio in prices without drift. Two questions about the time up
to a horizon `T`: is the mean gain zero, and how large is the worst loss on the way, in the mean?

A credit limit only makes the mean gain at most zero, and an exposure with a second moment answers
both questions. Here neither is assumed. Let `ξ` be the exposure of the portfolio to the Brownian
motions, in money. Let the cost of the portfolio be integrable. If

`E (∫₀ᵀ |ξ|² ds)^{1/2} < ∞`,

the value of the portfolio at each time is the conditional mean of its value at `T`, so the mean
gain is zero. The mean of the largest loss is at most `16` times this number, by the
Burkholder–Davis–Gundy inequalities at `p = 1`.

**One unit of a price.** For a gain `G` that is a continuous local martingale from zero, with
realised variance `A`, the mean largest move and the mean realised volatility `E √A_T` are within a
factor `16` of each other (`largestMove_le_and_realisedVolatility_le`). So the price of a claim that
pays the one bounds the price of a claim that pays the other, and no model of the volatility is
needed.

**A position without a variance.** The stock is the discounted Black–Scholes stock with volatility
`σ`, and the driver is `W`. At time `1` the trader buys shares worth `exp(W₁² / 4)` on credit, and
keeps this amount in the stock until time `2`. The size has mean `√2` and no second moment. So the
largest move of the position has no second moment, and the Itô isometry does not apply. The mean
gain is still zero, and the mean largest loss is at most `16 √2 σ`, about `4.5` for `σ = 0.2`
(`exists_position`).

Limits: the law is the pricing law, prices are driftless, and trading is continuous and without
costs. The factor `16` is the constant of the library at `p = 1`, not the best one. The bound is one
for the mean and not for a single path.

## Main definitions

* `size`, `shares`: the money in the stock, and the number of shares.

## Main results

* `largestMove_le_and_realisedVolatility_le`: the largest move against the realised volatility.
* `integral_value_eq_and_largestLoss_le`: the mean gain and the largest loss of a portfolio.
* `exists_position`: the position without a variance.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.28
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

self-financing portfolio, largest loss, realised volatility, true martingale, credit limit,
Burkholder-Davis-Gundy inequality, MSC 91G10, MSC 60G44, JEL G11
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.LocalIto MathFinLib.ContinuousMarket MathFinLib.Contracts.BlackScholes
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal

namespace MathFinLib.Examples.LargestLoss

/-! ### One unit of a price -/

/-- **The largest move and the realised volatility**: for the gain `G` on one unit of a price, a
continuous local martingale from zero with realised variance `A`, the mean of the largest move up to
`T` and the mean of `√A_T` are at most `16` times each other. Both may be infinite. -/
theorem largestMove_le_and_realisedVolatility_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {G A : ℝ≥0 → Ω → ℝ}
    (hA : IsLocalBracket 𝓕 Q G A) (hG : IsLocalMartingale G 𝓕 Q) (had : StronglyAdapted 𝓕 G)
    (hc : ∀ ω, Continuous fun t ↦ G t ω) (h0 : ∀ ω, G 0 ω = 0) (T : ℝ≥0) :
    ∫⁻ ω, ⨆ t ≤ T, ‖G t ω‖ₑ ∂Q ≤ 16 * ∫⁻ ω, ENNReal.ofReal √(A T ω) ∂Q ∧
      ∫⁻ ω, ENNReal.ofReal √(A T ω) ∂Q ≤ 16 * ∫⁻ ω, ⨆ t ≤ T, ‖G t ω‖ₑ ∂Q := by
  have h1 := hA.lintegral_runningSup_rpow_le hG had hc h0 one_pos T
  have h2 := hA.lintegral_rpow_le hG had hc h0 one_pos T
  have h3 (ω : Ω) : ENNReal.ofReal (A T ω) ^ (1 / 2 : ℝ) = ENNReal.ofReal √(A T ω) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (hA.nonneg T ω) (by norm_num)]
  simp only [ENNReal.rpow_one, h3, bdgConst_one, ENNReal.coe_ofNat] at h1 h2
  exact ⟨h1, h2⟩

/-! ### A self-financing portfolio -/

section Portfolio

variable {Ω J ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S θ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}

/-- **The mean gain and the largest loss of a portfolio**: prices have no drift, and `θ` is
self-financing with an integrable cost and the exposure `ξⱼ = ∑ᵢ θⁱ σⁱʲ`. If
`E (∫₀ᵀ ∑ⱼ ξⱼ² ds)^{1/2}` is finite, the value at each time up to `T` is the conditional mean of the
value at `T` and has the mean of the cost, and the largest loss up to `T` has a mean of at most `16`
times this number. No credit limit is asked for. -/
theorem integral_value_eq_and_largestLoss_le (hθ : IsSelfFinancingPortfolio hB T S θ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hS : ∀ i, HasItoDifferential hB T (S i) (fun _ _ ↦ 0) (σ i))
    (hV0 : Integrable (fun ω ↦ ∑ i, θ i 0 ω * S i 0 ω) μ)
    (hξ : ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖∑ i, θ i s ω * σ i j s ω‖ₑ ^ 2 ∂timeMeasure)
      ^ (1 / 2 : ℝ) ∂μ ≠ ∞) :
    (∀ t ≤ T, Integrable (fun ω ↦ ∑ i, θ i t ω * S i t ω) μ ∧
      (fun ω ↦ ∑ i, θ i t ω * S i t ω) =ᵐ[μ] μ[fun ω ↦ ∑ i, θ i T ω * S i T ω | ℱ t] ∧
      ∫ ω, ∑ i, θ i t ω * S i t ω ∂μ = ∫ ω, ∑ i, θ i 0 ω * S i 0 ω ∂μ) ∧
    ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (∑ i, θ i 0 ω * S i 0 ω - ∑ i, θ i t ω * S i t ω) ∂μ
      ≤ 16 * ∫⁻ ω, (∫⁻ s in Ioc 0 T, ∑ j, ‖∑ i, θ i s ω * σ i j s ω‖ₑ ^ 2 ∂timeMeasure)
        ^ (1 / 2 : ℝ) ∂μ := by
  have hd : HasItoDifferential hB T (fun t ω ↦ ∑ i, θ i t ω * S i t ω) (fun _ _ ↦ 0)
      fun j s ω ↦ ∑ i, θ i s ω * σ i j s ω := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      ((isSelfFinancingPortfolio_iff hBc hS).1 hθ).2
  have hsup := (hd.lintegral_runningSup_rpow_ne_top_iff hBc one_pos).2
    ⟨by simpa only [ENNReal.rpow_one] using hV0.2.ne, hξ⟩
  simp only [ENNReal.rpow_one] at hsup
  have hce {t : ℝ≥0} (ht : t ≤ T) := hd.ae_eq_condExp_of_lintegral_runningSup_ne_top hBc hsup ht
  have hmean {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, ∑ i, θ i t ω * S i t ω ∂μ = ∫ ω, ∑ i, θ i T ω * S i T ω ∂μ :=
    (integral_congr_ae (hce ht)).trans (integral_condExp (ℱ.le t))
  refine ⟨fun t ht ↦ ⟨(integrable_congr (hce ht)).2 integrable_condExp, hce ht,
    (hmean ht).trans (hmean zero_le).symm⟩, ?_⟩
  have h1 := hd.lintegral_runningSup_sub_rpow_le hBc one_pos
  simp only [ENNReal.rpow_one, bdgConst_one, ENNReal.coe_ofNat] at h1
  refine (lintegral_mono fun ω ↦ iSup₂_mono fun t _ ↦ ?_).trans h1
  rw [← eNorm_neg, neg_sub]
  exact Real.ofReal_le_eNorm _

end Portfolio

/-! ### A position without a variance -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {S₀ σ : ℝ}

/-- The size of the position, in money: `exp(W₁² / 4)`. -/
def size (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ := Real.exp (W 1 ω ^ 2 / 4)

omit mΩ in
theorem size_pos (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : 0 < size W ω := Real.exp_pos _

/-- The shares held at time `t`: none up to time `1`, then as many as are worth `size W`. -/
def shares (S₀ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Ioi 1).indicator (fun r ↦ size W ω * (pathAssets S₀ 0 σ W () r ω)⁻¹) t

/-- The mean size is `√2`. -/
theorem lintegral_size (hW : IsPreBrownianReal W μ) :
    ∫⁻ ω, ENNReal.ofReal (size W ω) ∂μ = ENNReal.ofReal √2 := by
  have h := mgf_sq_gaussianReal 0 1 (t := 1 / 4) (by norm_num)
  have h1 : ∫ x, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 1 = √2 := by
    rw [mgf] at h
    simp only [one_div, inv_mul_eq_div] at h
    rw [h, show (1 : ℝ) - 2 * ((1 : ℝ≥0) : ℝ) * 4⁻¹ = 2⁻¹ by norm_num, Real.sqrt_inv]
    simp
  have h2 : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [h1]; positivity)
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x ^ 2 / 4)) := by fun_prop
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  exact (hW.hasLaw_eval 1).lintegral_comp hm.aemeasurable

/-- The size has no second moment. -/
theorem lintegral_size_sq (hW : IsPreBrownianReal W μ) :
    ∫⁻ ω, ENNReal.ofReal (size W ω) ^ 2 ∂μ = ∞ := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ^ 2 := by fun_prop
  refine ((hW.hasLaw_eval 1).lintegral_comp hm.aemeasurable).trans ?_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  have h (x : ℝ) : gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ^ 2
      = ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
    rw [gaussianPDF, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul
      (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, ← Real.exp_nat_mul, mul_assoc,
      ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero, Nat.cast_ofNat]
    rw [show -x ^ 2 / 2 + 2 * (x ^ 2 / 4) = 0 by ring, Real.exp_zero, mul_one]
  simp only [Pi.mul_apply, h, lintegral_const, Real.volume_univ]
  exact ENNReal.mul_top (by simpa using Real.pi_pos)

omit mΩ in
/-- The energy of the exposure of the position up to time `2`. -/
theorem lintegral_exposure (hσ : 0 ≤ σ) (ω : Ω) :
    ∫⁻ s in Ioc 0 2, ∑ _j : Unit, ‖(Ioi 1).indicator (fun _ ↦ size W ω * σ) s‖ₑ ^ 2 ∂timeMeasure
      = (ENNReal.ofReal σ * ENNReal.ofReal (size W ω)) ^ 2 := by
  have h (s : ℝ≥0) : ∑ _j : Unit, ‖(Ioi 1).indicator (fun _ ↦ size W ω * σ) s‖ₑ ^ 2
      = (Ioi 1).indicator (fun _ ↦ (ENNReal.ofReal σ * ENNReal.ofReal (size W ω)) ^ 2) s := by
    rw [Fintype.sum_unique]
    by_cases hs : s ∈ Ioi 1
    · rw [indicator_of_mem hs, indicator_of_mem hs, ← ENNReal.ofReal_mul hσ, mul_comm,
        Real.eNorm_of_nonneg (mul_nonneg hσ (size_pos W ω).le)]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
      simp
  simp only [h]
  have h12 : Ioi (1 : ℝ≥0) ∩ Ioc 0 2 = Ioc 1 2 := by
    ext s
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, zero_le_one.trans_lt h.1, h.2⟩⟩
  rw [lintegral_indicator_const measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi, h12,
    timeMeasure_Ioc]
  norm_num

/-- **A position without a variance**: a self-financing portfolio that starts from nothing and holds
`shares` in the discounted Black–Scholes stock, on credit. Its value has mean zero at every time up
to `2` and its largest loss has a mean of at most `16 √2 σ`, but the maximum of its absolute value
has no second moment. -/
theorem exists_position [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hS₀ : S₀ ≠ 0)
    (hσ : 0 < σ) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      IsSelfFinancingPortfolio (isBrownianFamily_natFiltration hW hWm).nullAugmentation 2
        (fun k : Option Unit ↦ k.elim (fun _ _ ↦ 1) (pathAssets S₀ 0 σ W))
        (fun k ↦ k.elim (fun t ω ↦ V t ω - shares S₀ σ W t ω * pathAssets S₀ 0 σ W () t ω)
          fun _ ↦ shares S₀ σ W) ∧
      V 0 =ᵐ[μ] 0 ∧ (∀ t ≤ 2, Integrable (V t) μ ∧ ∫ ω, V t ω ∂μ = 0) ∧
      ∫⁻ ω, ⨆ t ≤ (2 : ℝ≥0), ENNReal.ofReal (-V t ω) ∂μ ≤ ENNReal.ofReal (16 * √2 * σ) ∧
      ∫⁻ ω, (⨆ t ≤ (2 : ℝ≥0), ‖V t ω‖ₑ) ^ 2 ∂μ = ∞ := by
  have hB := isBrownianFamily_natFiltration hW hWm
  have hBc (_ : Unit) := hWc
  have hZ : Measurable[natFiltration hWm 1] (size W) := Real.measurable_exp.comp
    ((((hB.filtered ()).stronglyAdapted 1).measurable.pow_const 2).div_const 4)
  have hZm : Measurable (size W) := hZ.mono ((natFiltration hWm).le 1) le_rfl
  have hσt : ENNReal.ofReal σ ≠ ∞ := ENNReal.ofReal_ne_top
  -- the mean of the root of the energy is finite, the mean of the energy is not
  have h1 : ∫⁻ ω, (∫⁻ s in Ioc 0 2, ∑ _j : Unit,
      ‖(Ioi 1).indicator (fun _ ↦ size W ω * σ) s‖ₑ ^ 2 ∂timeMeasure) ^ (1 / 2 : ℝ) ∂μ
      = ENNReal.ofReal (√2 * σ) := by
    simp only [lintegral_exposure hσ.le]
    simp only [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero' ℝ),
      ENNReal.rpow_one]
    rw [lintegral_const_mul' _ _ hσt, lintegral_size hW, ← ENNReal.ofReal_mul hσ.le, mul_comm]
  have h2 : ∫⁻ ω, (∫⁻ s in Ioc 0 2, ∑ _j : Unit,
      ‖(Ioi 1).indicator (fun _ ↦ size W ω * σ) s‖ₑ ^ 2 ∂timeMeasure) ^ (2 / 2 : ℝ) ∂μ = ∞ := by
    simp only [lintegral_exposure hσ.le, div_self (two_ne_zero' ℝ), ENNReal.rpow_one, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hσt), lintegral_size_sq hW]
    exact ENNReal.mul_top (pow_ne_zero 2 (by simpa using hσ))
  -- the value of the position
  obtain ⟨V, hV, hVc, hV0, hVd, -⟩ := HasItoDifferential.exists_martingale_of_lintegral_rpow_ne_top
    (T := 2) hB hBc (φ := fun _ s ω ↦ (Ioi 1).indicator (fun _ ↦ size W ω * σ) s)
    (fun _ ↦ isStronglyPredictable_mul_indicator_Ioi .const hZ) (h1 ▸ ENNReal.ofReal_ne_top)
    (x := fun _ ↦ 0) measurable_const (integrable_zero _ _ _)
  have hWa := (hB.nullAugmentation.filtered ()).stronglyAdapted
  have hSp := isStronglyPredictable_pathAssets hWa hWc S₀ 0 σ
  have hSh : IsStronglyPredictable (ItoLocalMartingale.nullAugmentation (natFiltration hWm) μ)
      (shares S₀ σ W) :=
    isStronglyPredictable_mul_indicator_Ioi (Measurable.stronglyMeasurable hSp.measurable.inv)
      (hZ.mono le_sup_left le_rfl)
  have hN : HasItoDifferential hB.nullAugmentation 2 (fun _ _ ↦ 1) (fun _ _ ↦ 0) fun _ _ _ ↦ 0 :=
    .const _ hBc 2 1
  have hS : HasItoDifferential hB.nullAugmentation 2 (pathAssets S₀ 0 σ W ()) (fun _ _ ↦ 0)
      fun _ s ω ↦ σ * pathAssets S₀ 0 σ W () s ω := by
    simpa only [zero_mul] using
      hasItoDifferential_pathAssets (hB.nullAugmentation.filtered ()) hWc 2 S₀ 0 σ
  have hSne (t : ℝ≥0) (ω : Ω) : pathAssets S₀ 0 σ W () t ω ≠ 0 := by
    simpa [pathAssets] using hS₀
  have hex (s : ℝ≥0) (ω : Ω) : shares S₀ σ W s ω * (σ * pathAssets S₀ 0 σ W () s ω)
      = (Ioi 1).indicator (fun _ ↦ size W ω * σ) s := by
    by_cases hs : s ∈ Ioi 1
    · rw [shares, indicator_of_mem hs, indicator_of_mem hs]
      field_simp [hSne s ω]
    · rw [shares, indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
  have hθ : IsSelfFinancingPortfolio hB.nullAugmentation 2
      (fun k : Option Unit ↦ k.elim (fun _ _ ↦ 1) (pathAssets S₀ 0 σ W))
      (fun k ↦ k.elim (fun t ω ↦ V t ω - shares S₀ σ W t ω * pathAssets S₀ 0 σ W () t ω)
        fun _ ↦ shares S₀ σ W) := by
    refine (isSelfFinancingPortfolio_pair_iff hBc hN hS).2 ⟨⟨?_, hSh⟩, ?_⟩
    · exact (StronglyAdapted.isStronglyPredictable_of_leftContinuous hV.stronglyAdapted
        fun ω _ ↦ (hVc ω).continuousWithinAt).fun_sub (hSh.fun_mul hSp)
    · simpa only [mul_one, mul_zero, add_zero, zero_add, sub_add_cancel, hex] using hVd
  have hS' : ∀ k : Option Unit, HasItoDifferential hB.nullAugmentation 2
      (k.elim (fun _ _ ↦ 1) (pathAssets S₀ 0 σ W)) (fun _ _ ↦ 0)
      (k.elim (fun _ _ _ ↦ 0) fun _ _ s ω ↦ σ * pathAssets S₀ 0 σ W () s ω) :=
    Option.forall.2 ⟨hN, fun _ ↦ hS⟩
  have hV0i : Integrable (V 0) μ := (integrable_congr hV0).2 (integrable_zero _ _ _)
  have h3 := integral_value_eq_and_largestLoss_le hθ hBc hS'
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.univ_unique,
    Finset.sum_singleton, mul_one, mul_zero, zero_add, sub_add_cancel, hex] at h1 h2 h3
  obtain ⟨h4, h5⟩ := h3 hV0i (h1 ▸ ENNReal.ofReal_ne_top)
  refine ⟨V, hθ, hV0, fun t ht ↦ ⟨(h4 t ht).1, (h4 t ht).2.2.trans (integral_eq_zero_of_ae hV0)⟩,
    ?_, by_contra fun h ↦ ?_⟩
  · rw [h1, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc] at h5
    refine (lintegral_congr_ae (hV0.mono fun ω h ↦ ?_)).trans_le h5
    simp only [show V 0 ω = 0 from h, zero_sub]
  · simp only [← ENNReal.rpow_two] at h
    refine ((hVd.lintegral_runningSup_rpow_ne_top_iff hBc two_pos).1 h).2 ?_
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h2

end MathFinLib.Examples.LargestLoss
