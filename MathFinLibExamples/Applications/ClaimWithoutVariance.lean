/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A claim with a price and a hedge, but without a variance

The textbook proof that the Black–Scholes market is complete uses the Itô isometry, and so it covers
the claims with a second moment. Is a claim outside this class still hedged?

Take the discounted stock `S_t = S₀ exp(σ W_t - σ² t / 2)` under the pricing law and the claim
`F = exp((log (S_T / S₀) + σ² T / 2)² / (4 σ² T))`. The payoff grows faster than every power of the
stock price, slowly enough that its mean exists. In terms of the Brownian motion it is
`exp(W_T² / (4 T))`, so its price is `√2` whatever `S₀`, `σ` and `T` are, while `F²` is not
integrable.

The representation of integrable claims still gives a hedge: a self-financing portfolio in cash and
the stock costs `√2` at time zero and is worth `F` at `T`, and at every time before `T` its value is
the conditional mean of `F`, so its value is a martingale. The completeness theorems for
square-integrable claims say nothing about this claim.

Limits: self-financing portfolios are not restricted here, so `√2` is the cost of this hedge, whose
value is a martingale, and not the least cost over all self-financing portfolios. Prices are in
units of the bank account, the coefficients are constant, trading is continuous and free of cost,
and the law is the pricing law. The theorem gives the hedge but no formula for it.

## Main definitions

* `payoff`: the claim as a function of the stock price at `T`.

## Main results

* `integrable_payoff`, `integral_payoff`: the claim has the price `√2`.
* `not_memLp_two_payoff`: it has no second moment.
* `exists_hedge_payoff`: a self-financing portfolio whose value is a martingale costs `√2` and
  delivers it.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.4 and §5.8

## Tags

complete market, integrable claim, infinite variance, martingale representation, Black–Scholes
model, MSC 91G20, MSC 60H05
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ContinuousMarket MathFinLib.Contracts.BlackScholes
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal ENNReal

namespace MathFinLib.Examples.ClaimWithoutVariance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {S₀ σ : ℝ}

/-! ### The claim -/

/-- The payoff `exp((log (x / S₀) + σ² T / 2)² / (4 σ² T))` at the stock price `x`. -/
def payoff (S₀ σ : ℝ) (T : ℝ≥0) (x : ℝ) : ℝ :=
  Real.exp ((Real.log (x / S₀) + σ ^ 2 * T / 2) ^ 2 / (4 * σ ^ 2 * T))

omit mΩ in
/-- On the stock price of the model the payoff is `exp(W_T² / (4 T))`. -/
theorem payoff_pathAssets (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (ω : Ω) :
    payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω) = Real.exp ((4 * T : ℝ)⁻¹ * W T ω ^ 2) := by
  rw [payoff, pathAssets, mul_div_cancel_left₀ _ hS₀, Real.log_exp,
    show (0 - σ ^ 2 / 2) * (T : ℝ) + σ * W T ω + σ ^ 2 * T / 2 = σ * W T ω by ring, mul_pow,
    show 4 * σ ^ 2 * (T : ℝ) = σ ^ 2 * (4 * T) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hσ),
    div_eq_inv_mul]

/-- `exp(c W_T²)` is integrable if and only if `2 T c < 1`. -/
theorem integrable_exp_mul_sq_iff (hW : IsPreBrownianReal W μ) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * W T ω ^ 2)) μ ↔ 2 * T * c < 1 := by
  have hm : Measurable fun x : ℝ ↦ Real.exp (c * x ^ 2) := by fun_prop
  refine (integrable_map_measure hm.aestronglyMeasurable
    (hW.hasLaw_eval T).aemeasurable).symm.trans ?_
  rw [(hW.hasLaw_eval T).map_eq, integrable_exp_mul_sq_gaussianReal_iff]

/-- **The claim has a price.** -/
theorem integrable_payoff (hW : IsPreBrownianReal W μ) (hT : T ≠ 0) (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) :
    Integrable (fun ω ↦ payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω)) μ := by
  have hT' : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hT
  simp only [payoff_pathAssets hS₀ hσ]
  refine (integrable_exp_mul_sq_iff hW _).2 ?_
  field_simp
  norm_num

/-- **The price is `√2`**, for every `S₀`, `σ` and `T`. -/
theorem integral_payoff (hW : IsPreBrownianReal W μ) (hT : T ≠ 0) (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) :
    ∫ ω, payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω) ∂μ = √2 := by
  have hT' : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hT
  have hc : 2 * T * (4 * T : ℝ)⁻¹ = 1 / 2 := by
    field_simp
    norm_num
  have hm : Measurable fun x : ℝ ↦ Real.exp ((4 * T : ℝ)⁻¹ * x ^ 2) := by fun_prop
  simp only [payoff_pathAssets hS₀ hσ]
  refine ((hW.hasLaw_eval T).integral_comp hm.aestronglyMeasurable).trans ?_
  refine (mgf_sq_gaussianReal 0 T (hc.trans_lt one_half_lt_one)).trans ?_
  rw [hc, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.sqrt_inv]
  simp

/-- **The claim has no second moment.** -/
theorem not_memLp_two_payoff (hW : IsPreBrownianReal W μ) (hT : T ≠ 0) (hS₀ : S₀ ≠ 0)
    (hσ : σ ≠ 0) : ¬ MemLp (fun ω ↦ payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω)) 2 μ := by
  intro h
  have h1 : Integrable (fun ω ↦ Real.exp (2 * (4 * T : ℝ)⁻¹ * W T ω ^ 2)) μ := by
    refine h.integrable_sq.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [payoff_pathAssets hS₀ hσ, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
  have h2 := (integrable_exp_mul_sq_iff hW _).1 h1
  rw [show 2 * (T : ℝ) * (2 * (4 * T : ℝ)⁻¹) = 4 * T * (4 * T : ℝ)⁻¹ by ring,
    mul_inv_cancel₀ (mul_ne_zero four_ne_zero (NNReal.coe_ne_zero.2 hT))] at h2
  exact lt_irrefl _ h2

/-! ### The hedge -/

/-- **The claim is hedged.** There are holdings `θ none` in cash and `θ (some ())` in the stock,
self-financing up to `T`, whose value is `√2` at time zero, the conditional mean of the claim at
every `t ≤ T`, and the claim at `T`, almost surely. -/
theorem exists_hedge_payoff [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hT : T ≠ 0)
    (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) :
    ∃ θ : Option Unit → ℝ≥0 → Ω → ℝ,
      IsSelfFinancingPortfolio (isBrownianFamily_natFiltration hW hWm).nullAugmentation T
        (fun i ↦ i.elim (fun _ _ ↦ 1) (pathAssets S₀ 0 σ W)) θ ∧
      ((fun ω ↦ θ none 0 ω + θ (some ()) 0 ω * pathAssets S₀ 0 σ W () 0 ω) =ᵐ[μ] fun _ ↦ √2) ∧
      (∀ t ≤ T, (fun ω ↦ θ none t ω + θ (some ()) t ω * pathAssets S₀ 0 σ W () t ω)
        =ᵐ[μ] μ[fun ω ↦ payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω) | natFiltration hWm t]) ∧
      (fun ω ↦ θ none T ω + θ (some ()) T ω * pathAssets S₀ 0 σ W () T ω)
        =ᵐ[μ] fun ω ↦ payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω) := by
  have hB := isBrownianFamily_natFiltration hW hWm
  have hc (_ : Unit) := hWc
  have hWa : StronglyAdapted (natFiltration hWm) W := (hB.filtered ()).stronglyAdapted
  have hSp : IsStronglyPredictable (natFiltration hWm) (pathAssets S₀ 0 σ W ()) :=
    isStronglyPredictable_pathAssets hWa hWc S₀ 0 σ
  have hS : HasItoDifferential hB.nullAugmentation T (pathAssets S₀ 0 σ W ()) (fun _ _ ↦ 0)
      fun _ s ω ↦ σ * pathAssets S₀ 0 σ W () s ω := by
    simpa only [zero_mul] using
      (hasItoDifferential_pathAssets (hB.filtered ()) hWc T S₀ 0 σ).nullAugmentation hc
  have hF := integrable_payoff hW hT hS₀ hσ
  have hpay : Measurable (payoff S₀ σ T) := by unfold payoff; fun_prop
  obtain ⟨θ, hθ, hθT, hθt⟩ := exists_isSelfFinancingPortfolio_of_integrable
    (hasPredictableRepresentation_natFiltration hW hWm hWc T) hc
    (Λ := fun _ _ s ω ↦ σ * pathAssets S₀ 0 σ W () s ω) (fun _ _ ↦ hSp.const_mul σ)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by
      simpa [pathAssets, hσ] using hS₀)
    (S := pathAssets S₀ 0 σ W) (fun _ ↦ hSp.mono (CommonLift.predictable_le fun _ ↦ le_sup_left))
    (fun _ ↦ hS) hF
    (hpay.comp (measurable_pathAssets_natFiltration hWm S₀ 0 σ () T)).aestronglyMeasurable
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hθT hθt
  refine ⟨θ, hθ, (hθt 0 zero_le).trans ?_, hθt, hθT⟩
  have h0 := condExp_jointNatFiltration_zero (hBm := fun _ : Unit ↦ hWm) hB
    fun ω ↦ payoff S₀ σ T (pathAssets S₀ 0 σ W () T ω)
  rwa [jointNatFiltration_of_unique, integral_payoff hW hT hS₀ hσ] at h0

end MathFinLib.Examples.ClaimWithoutVariance
